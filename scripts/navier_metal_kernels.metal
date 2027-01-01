#include <metal_stdlib>
using namespace metal;

struct DeWittParams {
    uint  n;
    float eps_strain;
    float eps_omega2;
    uint  write_fields;
};

struct CountParams {
    uint n;
};

/* ------------------------------------------------------------------ *
 * 1. Landauer-fused DeWitt-Betchov invariants + hierarchical reduction
 *    Single register-resident pass over 9 SoA inputs -> optional 4
 *    output fields + 8 per-threadgroup summary partials.
 * ------------------------------------------------------------------ */
kernel void metal_dewitt_betchov_f32(
    device const float* wx               [[buffer(0)]],
    device const float* wy               [[buffer(1)]],
    device const float* wz               [[buffer(2)]],
    device const float* s11              [[buffer(3)]],
    device const float* s22              [[buffer(4)]],
    device const float* s33              [[buffer(5)]],
    device const float* s12              [[buffer(6)]],
    device const float* s13              [[buffer(7)]],
    device const float* s23              [[buffer(8)]],
    device float*       stretch_out      [[buffer(9)]],
    device float*       eff_out          [[buffer(10)]],
    device float*       betchov_out      [[buffer(11)]],
    device float*       strain_frob_out  [[buffer(12)]],
    device float*       partials         [[buffer(13)]],
    constant DeWittParams& P             [[buffer(14)]],
    uint gid                             [[thread_position_in_grid]],
    uint tid                             [[thread_position_in_threadgroup]],
    uint tgid                            [[threadgroup_position_in_grid]],
    uint tg_size                         [[threads_per_threadgroup]],
    uint grid_size                       [[threads_per_grid]],
    uint simd_lane                       [[thread_index_in_simdgroup]],
    uint simd_id                         [[simdgroup_index_in_threadgroup]]
) {
    float max_eff = 0.0f;
    float max_betchov = 0.0f;
    float max_sf = 0.0f;
    float max_w2 = 0.0f;
    float sum_stretch = 0.0f;
    float sum_tr_s3 = 0.0f;
    float sum_w2 = 0.0f;
    float sum_sf2 = 0.0f;

    const float inv3 = 1.0f / 3.0f;
    const uint n = P.n;
    const float eps_s = P.eps_strain;
    const float eps_w2 = P.eps_omega2;
    const bool write_out = (P.write_fields != 0u);

    for (uint i = gid; i < n; i += grid_size) {
        const float ox = wx[i], oy = wy[i], oz = wz[i];
        const float a11 = s11[i], a22 = s22[i], a33 = s33[i];
        const float tr3 = (a11 + a22 + a33) * inv3;
        const float d11 = a11 - tr3;
        const float d22 = a22 - tr3;
        const float d33 = a33 - tr3;
        const float d12 = s12[i], d13 = s13[i], d23 = s23[i];

        const float omega2 = ox * ox + oy * oy + oz * oz;
        const float sf2 = d11 * d11 + d22 * d22 + d33 * d33
                        + 2.0f * (d12 * d12 + d13 * d13 + d23 * d23);
        const float sf = sqrt(sf2);
        const float stretch = d11 * ox * ox + d22 * oy * oy + d33 * oz * oz
                            + 2.0f * (d12 * ox * oy + d13 * ox * oz + d23 * oy * oz);
        const float det_d = d11 * d22 * d33
                          + 2.0f * d12 * d13 * d23
                          - d11 * d23 * d23
                          - d22 * d13 * d13
                          - d33 * d12 * d12;
        const float tr_s3 = 3.0f * det_d;

        float eff = 0.0f;
        if (sf > eps_s && omega2 > eps_w2) {
            eff = fabs(stretch) / (omega2 * sf);
        }
        float betchov = 0.0f;
        if (sf > eps_s) {
            betchov = fabs(tr_s3) / (sf2 * sf);
        }

        if (write_out) {
            stretch_out[i] = stretch;
            eff_out[i] = eff;
            betchov_out[i] = betchov;
            strain_frob_out[i] = sf;
        }

        max_eff = max(max_eff, eff);
        max_betchov = max(max_betchov, betchov);
        max_sf = max(max_sf, sf);
        max_w2 = max(max_w2, omega2);
        sum_stretch += stretch;
        sum_tr_s3 += tr_s3;
        sum_w2 += omega2;
        sum_sf2 += sf2;
    }

    // SIMD-group reduction (32-wide on Apple Silicon)
    max_eff     = simd_max(max_eff);
    max_betchov = simd_max(max_betchov);
    max_sf      = simd_max(max_sf);
    max_w2      = simd_max(max_w2);
    sum_stretch = simd_sum(sum_stretch);
    sum_tr_s3   = simd_sum(sum_tr_s3);
    sum_w2      = simd_sum(sum_w2);
    sum_sf2     = simd_sum(sum_sf2);

    // Up to 32 simdgroups per threadgroup (1024 threads max)
    threadgroup float tg_max_eff[32];
    threadgroup float tg_max_betchov[32];
    threadgroup float tg_max_sf[32];
    threadgroup float tg_max_w2[32];
    threadgroup float tg_sum_stretch[32];
    threadgroup float tg_sum_tr_s3[32];
    threadgroup float tg_sum_w2[32];
    threadgroup float tg_sum_sf2[32];

    if (simd_lane == 0u) {
        tg_max_eff[simd_id]     = max_eff;
        tg_max_betchov[simd_id] = max_betchov;
        tg_max_sf[simd_id]      = max_sf;
        tg_max_w2[simd_id]      = max_w2;
        tg_sum_stretch[simd_id] = sum_stretch;
        tg_sum_tr_s3[simd_id]   = sum_tr_s3;
        tg_sum_w2[simd_id]      = sum_w2;
        tg_sum_sf2[simd_id]     = sum_sf2;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    if (tid == 0u) {
        const uint n_sg = (tg_size + 31u) / 32u;
        float r0 = 0.0f, r1 = 0.0f, r2 = 0.0f, r3 = 0.0f;
        float r4 = 0.0f, r5 = 0.0f, r6 = 0.0f, r7 = 0.0f;
        for (uint s = 0u; s < n_sg; ++s) {
            r0 = max(r0, tg_max_eff[s]);
            r1 = max(r1, tg_max_betchov[s]);
            r2 = max(r2, tg_max_sf[s]);
            r3 = max(r3, tg_max_w2[s]);
            r4 += tg_sum_stretch[s];
            r5 += tg_sum_tr_s3[s];
            r6 += tg_sum_w2[s];
            r7 += tg_sum_sf2[s];
        }
        const uint base = tgid * 8u;
        partials[base + 0u] = r0;
        partials[base + 1u] = r1;
        partials[base + 2u] = r2;
        partials[base + 3u] = r3;
        partials[base + 4u] = r4;
        partials[base + 5u] = r5;
        partials[base + 6u] = r6;
        partials[base + 7u] = r7;
    }
}

/* ------------------------------------------------------------------ *
 * 2. Planar SoA Lamb vector L = u x omega (f32)
 * ------------------------------------------------------------------ */
kernel void metal_lamb_vector_f32(
    device const float* ux [[buffer(0)]],
    device const float* uy [[buffer(1)]],
    device const float* uz [[buffer(2)]],
    device const float* wx [[buffer(3)]],
    device const float* wy [[buffer(4)]],
    device const float* wz [[buffer(5)]],
    device float*       lx [[buffer(6)]],
    device float*       ly [[buffer(7)]],
    device float*       lz [[buffer(8)]],
    constant CountParams& P [[buffer(9)]],
    uint gid                [[thread_position_in_grid]],
    uint grid_size          [[threads_per_grid]]
) {
    const uint n = P.n;
    for (uint i = gid; i < n; i += grid_size) {
        const float a0 = ux[i], a1 = uy[i], a2 = uz[i];
        const float b0 = wx[i], b1 = wy[i], b2 = wz[i];
        lx[i] = a1 * b2 - a2 * b1;
        ly[i] = a2 * b0 - a0 * b2;
        lz[i] = a0 * b1 - a1 * b0;
    }
}

/* ------------------------------------------------------------------ *
 * 3. Planar SoA rotational cross C = omega x u (f32)
 * ------------------------------------------------------------------ */
kernel void metal_rotational_cross_f32(
    device const float* ux [[buffer(0)]],
    device const float* uy [[buffer(1)]],
    device const float* uz [[buffer(2)]],
    device const float* wx [[buffer(3)]],
    device const float* wy [[buffer(4)]],
    device const float* wz [[buffer(5)]],
    device float*       cx [[buffer(6)]],
    device float*       cy [[buffer(7)]],
    device float*       cz [[buffer(8)]],
    constant CountParams& P [[buffer(9)]],
    uint gid                [[thread_position_in_grid]],
    uint grid_size          [[threads_per_grid]]
) {
    const uint n = P.n;
    for (uint i = gid; i < n; i += grid_size) {
        const float a0 = ux[i], a1 = uy[i], a2 = uz[i];
        const float b0 = wx[i], b1 = wy[i], b2 = wz[i];
        cx[i] = b1 * a2 - b2 * a1;
        cy[i] = b2 * a0 - b0 * a2;
        cz[i] = b0 * a1 - b1 * a0;
    }
}

/* ------------------------------------------------------------------ *
 * 4. Landauer-fused spectral 2/3 dealias + Leray projection + viscous
 *    dissipation + vorticity curl norm + inline energy/enstrophy/
 *    palinstrophy/max-div reduction (1 DRAM pass vs 5 unfused).
 * ------------------------------------------------------------------ */
kernel void metal_fused_spectral_leray_dissipate_f32(
    device const float* ux_re  [[buffer(0)]],
    device const float* ux_im  [[buffer(1)]],
    device const float* uy_re  [[buffer(2)]],
    device const float* uy_im  [[buffer(3)]],
    device const float* uz_re  [[buffer(4)]],
    device const float* uz_im  [[buffer(5)]],
    device const float* kx     [[buffer(6)]],
    device const float* ky     [[buffer(7)]],
    device const float* kz     [[buffer(8)]],
    device const float* inv_k2 [[buffer(9)]],
    device const float* decay  [[buffer(10)]],
    device const float* mask   [[buffer(11)]],
    device float*       ox_re  [[buffer(12)]],
    device float*       ox_im  [[buffer(13)]],
    device float*       oy_re  [[buffer(14)]],
    device float*       oy_im  [[buffer(15)]],
    device float*       oz_re  [[buffer(16)]],
    device float*       oz_im  [[buffer(17)]],
    device float*       partials [[buffer(18)]],
    constant CountParams& P    [[buffer(19)]],
    uint gid                   [[thread_position_in_grid]],
    uint tid                   [[thread_position_in_threadgroup]],
    uint tgid                  [[threadgroup_position_in_grid]],
    uint tg_size               [[threads_per_threadgroup]],
    uint grid_size             [[threads_per_grid]],
    uint simd_lane             [[thread_index_in_simdgroup]],
    uint simd_id               [[simdgroup_index_in_threadgroup]]
) {
    float sum_e = 0.0f;
    float sum_z = 0.0f;
    float sum_p = 0.0f;
    float max_div2 = 0.0f;
    const uint n = P.n;

    for (uint i = gid; i < n; i += grid_size) {
        const float dc = decay[i] * mask[i];
        const float xk = kx[i], yk = ky[i], zk = kz[i];
        const float ik2 = inv_k2[i];

        const float u0r = ux_re[i], u0i = ux_im[i];
        const float u1r = uy_re[i], u1i = uy_im[i];
        const float u2r = uz_re[i], u2i = uz_im[i];

        const float dr = (xk * u0r + yk * u1r + zk * u2r) * ik2;
        const float di = (xk * u0i + yk * u1i + zk * u2i) * ik2;

        const float v0r = (u0r - xk * dr) * dc;
        const float v0i = (u0i - xk * di) * dc;
        const float v1r = (u1r - yk * dr) * dc;
        const float v1i = (u1i - yk * di) * dc;
        const float v2r = (u2r - zk * dr) * dc;
        const float v2i = (u2i - zk * di) * dc;

        ox_re[i] = v0r; ox_im[i] = v0i;
        oy_re[i] = v1r; oy_im[i] = v1i;
        oz_re[i] = v2r; oz_im[i] = v2i;

        const float e_m = v0r * v0r + v0i * v0i + v1r * v1r + v1i * v1i + v2r * v2r + v2i * v2i;
        const float c0r = yk * v2r - zk * v1r;
        const float c0i = yk * v2i - zk * v1i;
        const float c1r = zk * v0r - xk * v2r;
        const float c1i = zk * v0i - xk * v2i;
        const float c2r = xk * v1r - yk * v0r;
        const float c2i = xk * v1i - yk * v0i;
        const float z_m = c0r * c0r + c0i * c0i + c1r * c1r + c1i * c1i + c2r * c2r + c2i * c2i;
        const float k2 = xk * xk + yk * yk + zk * zk;

        const float res_r = xk * v0r + yk * v1r + zk * v2r;
        const float res_i = xk * v0i + yk * v1i + zk * v2i;
        const float div2 = res_r * res_r + res_i * res_i;

        sum_e += e_m;
        sum_z += z_m;
        sum_p += k2 * z_m;
        max_div2 = max(max_div2, div2);
    }

    sum_e    = simd_sum(sum_e);
    sum_z    = simd_sum(sum_z);
    sum_p    = simd_sum(sum_p);
    max_div2 = simd_max(max_div2);

    threadgroup float tg_e[32], tg_z[32], tg_p[32], tg_d[32];
    if (simd_lane == 0u) {
        tg_e[simd_id] = sum_e;
        tg_z[simd_id] = sum_z;
        tg_p[simd_id] = sum_p;
        tg_d[simd_id] = max_div2;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    if (tid == 0u) {
        const uint n_sg = (tg_size + 31u) / 32u;
        float re = 0.0f, rz = 0.0f, rp = 0.0f, rd = 0.0f;
        for (uint s = 0u; s < n_sg; ++s) {
            re += tg_e[s];
            rz += tg_z[s];
            rp += tg_p[s];
            rd = max(rd, tg_d[s]);
        }
        const uint base = tgid * 4u;
        partials[base + 0u] = re;
        partials[base + 1u] = rz;
        partials[base + 2u] = rp;
        partials[base + 3u] = rd;
    }
}

/* ------------------------------------------------------------------ *
 * 5. Unified Torus full-duplex multispectral weld (f32)
 * ------------------------------------------------------------------ */
kernel void metal_torus_fused_multispectral_weld_f32(
    device const float* amp_re     [[buffer(0)]],
    device const float* amp_im     [[buffer(1)]],
    device const float* decay      [[buffer(2)]],
    device const float* weights    [[buffer(3)]],
    device const float* ghost_mask [[buffer(4)]],
    device float*       out_re     [[buffer(5)]],
    device float*       out_im     [[buffer(6)]],
    device float*       partials   [[buffer(7)]],
    constant CountParams& P        [[buffer(8)]],
    uint gid                       [[thread_position_in_grid]],
    uint tid                       [[thread_position_in_threadgroup]],
    uint tgid                      [[threadgroup_position_in_grid]],
    uint tg_size                   [[threads_per_threadgroup]],
    uint grid_size                 [[threads_per_grid]],
    uint simd_lane                 [[thread_index_in_simdgroup]],
    uint simd_id                   [[simdgroup_index_in_threadgroup]]
) {
    float e_bef = 0.0f, e_aft = 0.0f, w_aft = 0.0f, max_a2 = 0.0f, frey_e = 0.0f, ghost_e = 0.0f;
    const uint n = P.n;

    for (uint i = gid; i < n; i += grid_size) {
        const float re = amp_re[i], im = amp_im[i];
        const float d = decay[i], wt = weights[i], gm = ghost_mask[i];
        const float keep = 1.0f - gm;
        const float a2_bef = re * re + im * im;
        const float dre = re * d * keep;
        const float dim = im * d * keep;
        out_re[i] = dre;
        out_im[i] = dim;
        const float a2_aft = dre * dre + dim * dim;
        const float gre = re * d * gm;
        const float gim = im * d * gm;
        e_bef += a2_bef;
        e_aft += a2_aft;
        w_aft += wt * a2_aft;
        ghost_e += gre * gre + gim * gim;
        max_a2 = max(max_a2, a2_aft);
        if (i >= 12u && i < 16u) {
            frey_e += a2_aft;
        }
    }

    e_bef   = simd_sum(e_bef);
    e_aft   = simd_sum(e_aft);
    w_aft   = simd_sum(w_aft);
    max_a2  = simd_max(max_a2);
    frey_e  = simd_sum(frey_e);
    ghost_e = simd_sum(ghost_e);

    threadgroup float tg0[32], tg1[32], tg2[32], tg3[32], tg4[32], tg5[32];
    if (simd_lane == 0u) {
        tg0[simd_id] = e_bef;
        tg1[simd_id] = e_aft;
        tg2[simd_id] = w_aft;
        tg3[simd_id] = max_a2;
        tg4[simd_id] = frey_e;
        tg5[simd_id] = ghost_e;
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    if (tid == 0u) {
        const uint n_sg = (tg_size + 31u) / 32u;
        float r0 = 0.0f, r1 = 0.0f, r2 = 0.0f, r3 = 0.0f, r4 = 0.0f, r5 = 0.0f;
        for (uint s = 0u; s < n_sg; ++s) {
            r0 += tg0[s];
            r1 += tg1[s];
            r2 += tg2[s];
            r3 = max(r3, tg3[s]);
            r4 += tg4[s];
            r5 += tg5[s];
        }
        const uint base = tgid * 6u;
        partials[base + 0u] = r0;
        partials[base + 1u] = r1;
        partials[base + 2u] = r2;
        partials[base + 3u] = r3;
        partials[base + 4u] = r4;
        partials[base + 5u] = r5;
    }
}
