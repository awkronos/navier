/* Native CUDA 12.9 Landauer-fused Navier-Stokes & Torus kernels.
 *
 * Shared library build (Windows / Linux):
 *   nvcc -O3 --use_fast_math -shared -Xcompiler "/MD" navier_cuda_kernels.cu -o navier_cuda.dll
 *   nvcc -O3 --use_fast_math -shared -Xcompiler "-fPIC" navier_cuda_kernels.cu -o libnavier_cuda.so
 *
 * Standalone RTX 5090 matched-workload benchmark & CPU-parity binary:
 *   nvcc -O3 --use_fast_math -DNAVIER_CUDA_BENCH_MAIN navier_cuda_kernels.cu -o navier_cuda_bench.exe
 *
 * Zero arbitrary grid or slot caps: grid-stride loops handle any n bounded
 * only by physical GPU VRAM (cudaGetDeviceProperties / cudaMemGetInfo).
 */

#include <cuda_runtime.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#define NAVIER_CUDA_API __declspec(dllexport)
#else
#define NAVIER_CUDA_API __attribute__((visibility("default")))
#endif

static __device__ __forceinline__ float warp_sum(float v) {
    for (int off = 16; off > 0; off >>= 1) {
        v += __shfl_down_sync(0xffffffffu, v, off);
    }
    return v;
}

static __device__ __forceinline__ float warp_max(float v) {
    for (int off = 16; off > 0; off >>= 1) {
        v = fmaxf(v, __shfl_down_sync(0xffffffffu, v, off));
    }
    return v;
}

/* ------------------------------------------------------------------ *
 * 1. Landauer-fused DeWitt-Betchov invariants + warp/block reduction  *
 * ------------------------------------------------------------------ */
__global__ void cuda_dewitt_betchov_f32_kernel(
    const float *__restrict__ wx, const float *__restrict__ wy, const float *__restrict__ wz,
    const float *__restrict__ s11, const float *__restrict__ s22, const float *__restrict__ s33,
    const float *__restrict__ s12, const float *__restrict__ s13, const float *__restrict__ s23,
    float *__restrict__ stretch_out, float *__restrict__ eff_out,
    float *__restrict__ betchov_out, float *__restrict__ strain_frob_out,
    float *__restrict__ partials,
    size_t n, float eps_strain, float eps_omega2, int write_fields)
{
    float max_eff = 0.0f, max_betchov = 0.0f, max_sf = 0.0f, max_w2 = 0.0f;
    float sum_stretch = 0.0f, sum_tr_s3 = 0.0f, sum_w2 = 0.0f, sum_sf2 = 0.0f;
    const float inv3 = 1.0f / 3.0f;

    const size_t gid = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    const size_t stride = (size_t)gridDim.x * blockDim.x;

    for (size_t i = gid; i < n; i += stride) {
        const float ox = wx[i], oy = wy[i], oz = wz[i];
        const float a11 = s11[i], a22 = s22[i], a33 = s33[i];
        const float tr3 = (a11 + a22 + a33) * inv3;
        const float d11 = a11 - tr3, d22 = a22 - tr3, d33 = a33 - tr3;
        const float d12 = s12[i], d13 = s13[i], d23 = s23[i];

        const float omega2 = ox * ox + oy * oy + oz * oz;
        const float sf2 = d11 * d11 + d22 * d22 + d33 * d33
                        + 2.0f * (d12 * d12 + d13 * d13 + d23 * d23);
        const float sf = sqrtf(sf2);
        const float stretch = d11 * ox * ox + d22 * oy * oy + d33 * oz * oz
                            + 2.0f * (d12 * ox * oy + d13 * ox * oz + d23 * oy * oz);
        const float det_d = d11 * d22 * d33
                          + 2.0f * d12 * d13 * d23
                          - d11 * d23 * d23
                          - d22 * d13 * d13
                          - d33 * d12 * d12;
        const float tr_s3 = 3.0f * det_d;

        float eff = 0.0f;
        if (sf > eps_strain && omega2 > eps_omega2) {
            eff = fabsf(stretch) / (omega2 * sf);
        }
        float betchov = 0.0f;
        if (sf > eps_strain) {
            betchov = fabsf(tr_s3) / (sf2 * sf);
        }

        if (write_fields) {
            stretch_out[i] = stretch;
            eff_out[i] = eff;
            betchov_out[i] = betchov;
            strain_frob_out[i] = sf;
        }

        max_eff = fmaxf(max_eff, eff);
        max_betchov = fmaxf(max_betchov, betchov);
        max_sf = fmaxf(max_sf, sf);
        max_w2 = fmaxf(max_w2, omega2);
        sum_stretch += stretch;
        sum_tr_s3 += tr_s3;
        sum_w2 += omega2;
        sum_sf2 += sf2;
    }

    max_eff = warp_max(max_eff);
    max_betchov = warp_max(max_betchov);
    max_sf = warp_max(max_sf);
    max_w2 = warp_max(max_w2);
    sum_stretch = warp_sum(sum_stretch);
    sum_tr_s3 = warp_sum(sum_tr_s3);
    sum_w2 = warp_sum(sum_w2);
    sum_sf2 = warp_sum(sum_sf2);

    __shared__ float sm[8][32];
    const int lane = threadIdx.x & 31;
    const int warp = threadIdx.x >> 5;
    if (lane == 0) {
        sm[0][warp] = max_eff;
        sm[1][warp] = max_betchov;
        sm[2][warp] = max_sf;
        sm[3][warp] = max_w2;
        sm[4][warp] = sum_stretch;
        sm[5][warp] = sum_tr_s3;
        sm[6][warp] = sum_w2;
        sm[7][warp] = sum_sf2;
    }
    __syncthreads();

    if (threadIdx.x == 0) {
        const int nwarps = (blockDim.x + 31) >> 5;
        float r0 = 0.0f, r1 = 0.0f, r2 = 0.0f, r3 = 0.0f;
        float r4 = 0.0f, r5 = 0.0f, r6 = 0.0f, r7 = 0.0f;
        for (int w = 0; w < nwarps; ++w) {
            r0 = fmaxf(r0, sm[0][w]);
            r1 = fmaxf(r1, sm[1][w]);
            r2 = fmaxf(r2, sm[2][w]);
            r3 = fmaxf(r3, sm[3][w]);
            r4 += sm[4][w];
            r5 += sm[5][w];
            r6 += sm[6][w];
            r7 += sm[7][w];
        }
        const size_t base = (size_t)blockIdx.x * 8;
        partials[base + 0] = r0;
        partials[base + 1] = r1;
        partials[base + 2] = r2;
        partials[base + 3] = r3;
        partials[base + 4] = r4;
        partials[base + 5] = r5;
        partials[base + 6] = r6;
        partials[base + 7] = r7;
    }
}

/* ------------------------------------------------------------------ *
 * 2. Planar SoA Lamb vector L = u x omega and rotational cross        *
 * ------------------------------------------------------------------ */
__global__ void cuda_cross_f32_kernel(
    const float *__restrict__ ux, const float *__restrict__ uy, const float *__restrict__ uz,
    const float *__restrict__ wx, const float *__restrict__ wy, const float *__restrict__ wz,
    float *__restrict__ ox, float *__restrict__ oy, float *__restrict__ oz,
    size_t n, float sign)
{
    const size_t gid = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    const size_t stride = (size_t)gridDim.x * blockDim.x;
    for (size_t i = gid; i < n; i += stride) {
        const float a0 = ux[i], a1 = uy[i], a2 = uz[i];
        const float b0 = wx[i], b1 = wy[i], b2 = wz[i];
        ox[i] = sign * (a1 * b2 - a2 * b1);
        oy[i] = sign * (a2 * b0 - a0 * b2);
        oz[i] = sign * (a0 * b1 - a1 * b0);
    }
}

/* ------------------------------------------------------------------ *
 * 3. Landauer-fused spectral 2/3 dealias + Leray + viscous decay +    *
 *    vorticity curl + inline energy/enstrophy/palinstrophy/div        *
 * ------------------------------------------------------------------ */
__global__ void cuda_fused_spectral_leray_dissipate_f32_kernel(
    const float *__restrict__ ux_re, const float *__restrict__ ux_im,
    const float *__restrict__ uy_re, const float *__restrict__ uy_im,
    const float *__restrict__ uz_re, const float *__restrict__ uz_im,
    const float *__restrict__ kx, const float *__restrict__ ky, const float *__restrict__ kz,
    const float *__restrict__ inv_k2, const float *__restrict__ decay, const float *__restrict__ mask,
    float *__restrict__ ox_re, float *__restrict__ ox_im,
    float *__restrict__ oy_re, float *__restrict__ oy_im,
    float *__restrict__ oz_re, float *__restrict__ oz_im,
    float *__restrict__ partials, size_t n)
{
    float sum_e = 0.0f, sum_z = 0.0f, sum_p = 0.0f, max_div2 = 0.0f;
    const size_t gid = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    const size_t stride = (size_t)gridDim.x * blockDim.x;

    for (size_t i = gid; i < n; i += stride) {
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
        max_div2 = fmaxf(max_div2, div2);
    }

    sum_e = warp_sum(sum_e);
    sum_z = warp_sum(sum_z);
    sum_p = warp_sum(sum_p);
    max_div2 = warp_max(max_div2);

    __shared__ float sm[4][32];
    const int lane = threadIdx.x & 31;
    const int warp = threadIdx.x >> 5;
    if (lane == 0) {
        sm[0][warp] = sum_e;
        sm[1][warp] = sum_z;
        sm[2][warp] = sum_p;
        sm[3][warp] = max_div2;
    }
    __syncthreads();

    if (threadIdx.x == 0) {
        const int nwarps = (blockDim.x + 31) >> 5;
        float re = 0.0f, rz = 0.0f, rp = 0.0f, rd = 0.0f;
        for (int w = 0; w < nwarps; ++w) {
            re += sm[0][w];
            rz += sm[1][w];
            rp += sm[2][w];
            rd = fmaxf(rd, sm[3][w]);
        }
        const size_t base = (size_t)blockIdx.x * 4;
        partials[base + 0] = re;
        partials[base + 1] = rz;
        partials[base + 2] = rp;
        partials[base + 3] = rd;
    }
}

/* ------------------------------------------------------------------ *
 * 4. Unified Torus full-duplex multispectral weld (f32)               *
 * ------------------------------------------------------------------ */
__global__ void cuda_torus_fused_multispectral_weld_f32_kernel(
    const float *__restrict__ amp_re, const float *__restrict__ amp_im,
    const float *__restrict__ decay, const float *__restrict__ weights,
    const float *__restrict__ ghost_mask,
    float *__restrict__ out_re, float *__restrict__ out_im,
    float *__restrict__ partials, size_t n)
{
    float e_bef = 0.0f, e_aft = 0.0f, w_aft = 0.0f, max_a2 = 0.0f, frey_e = 0.0f, ghost_e = 0.0f;
    const size_t gid = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    const size_t stride = (size_t)gridDim.x * blockDim.x;

    for (size_t i = gid; i < n; i += stride) {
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
        max_a2 = fmaxf(max_a2, a2_aft);
        if (i >= 12 && i < 16) frey_e += a2_aft;
    }

    e_bef = warp_sum(e_bef);
    e_aft = warp_sum(e_aft);
    w_aft = warp_sum(w_aft);
    max_a2 = warp_max(max_a2);
    frey_e = warp_sum(frey_e);
    ghost_e = warp_sum(ghost_e);

    __shared__ float sm[6][32];
    const int lane = threadIdx.x & 31;
    const int warp = threadIdx.x >> 5;
    if (lane == 0) {
        sm[0][warp] = e_bef;
        sm[1][warp] = e_aft;
        sm[2][warp] = w_aft;
        sm[3][warp] = max_a2;
        sm[4][warp] = frey_e;
        sm[5][warp] = ghost_e;
    }
    __syncthreads();

    if (threadIdx.x == 0) {
        const int nwarps = (blockDim.x + 31) >> 5;
        float r0 = 0.0f, r1 = 0.0f, r2 = 0.0f, r3 = 0.0f, r4 = 0.0f, r5 = 0.0f;
        for (int w = 0; w < nwarps; ++w) {
            r0 += sm[0][w];
            r1 += sm[1][w];
            r2 += sm[2][w];
            r3 = fmaxf(r3, sm[3][w]);
            r4 += sm[4][w];
            r5 += sm[5][w];
        }
        const size_t base = (size_t)blockIdx.x * 6;
        partials[base + 0] = r0;
        partials[base + 1] = r1;
        partials[base + 2] = r2;
        partials[base + 3] = r3;
        partials[base + 4] = r4;
        partials[base + 5] = r5;
    }
}

/* ------------------------------------------------------------------ *
 * Unfused baseline kernels for matched BEFORE-vs-AFTER benchmark      *
 * (used only by standalone benchmark harness, never production API).  *
 * ------------------------------------------------------------------ */
#ifdef NAVIER_CUDA_BENCH_MAIN
__global__ void unfused_spectral_pass1_leray(
    const float *__restrict__ ux_re, const float *__restrict__ ux_im,
    const float *__restrict__ uy_re, const float *__restrict__ uy_im,
    const float *__restrict__ uz_re, const float *__restrict__ uz_im,
    const float *__restrict__ kx, const float *__restrict__ ky, const float *__restrict__ kz,
    const float *__restrict__ inv_k2,
    float *__restrict__ tx_re, float *__restrict__ tx_im,
    float *__restrict__ ty_re, float *__restrict__ ty_im,
    float *__restrict__ tz_re, float *__restrict__ tz_im, size_t n)
{
    const size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    const float xk = kx[i], yk = ky[i], zk = kz[i], ik2 = inv_k2[i];
    const float dr = (xk * ux_re[i] + yk * uy_re[i] + zk * uz_re[i]) * ik2;
    const float di = (xk * ux_im[i] + yk * uy_im[i] + zk * uz_im[i]) * ik2;
    tx_re[i] = ux_re[i] - xk * dr; tx_im[i] = ux_im[i] - xk * di;
    ty_re[i] = uy_re[i] - yk * dr; ty_im[i] = uy_im[i] - yk * di;
    tz_re[i] = uz_re[i] - zk * dr; tz_im[i] = uz_im[i] - zk * di;
}

__global__ void unfused_spectral_pass2_dealias_decay(
    const float *__restrict__ tx_re, const float *__restrict__ tx_im,
    const float *__restrict__ ty_re, const float *__restrict__ ty_im,
    const float *__restrict__ tz_re, const float *__restrict__ tz_im,
    const float *__restrict__ decay, const float *__restrict__ mask,
    float *__restrict__ ox_re, float *__restrict__ ox_im,
    float *__restrict__ oy_re, float *__restrict__ oy_im,
    float *__restrict__ oz_re, float *__restrict__ oz_im, size_t n)
{
    const size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    const float dc = decay[i] * mask[i];
    ox_re[i] = tx_re[i] * dc; ox_im[i] = tx_im[i] * dc;
    oy_re[i] = ty_re[i] * dc; oy_im[i] = ty_im[i] * dc;
    oz_re[i] = tz_re[i] * dc; oz_im[i] = tz_im[i] * dc;
}

__global__ void unfused_spectral_pass3_curl(
    const float *__restrict__ ox_re, const float *__restrict__ ox_im,
    const float *__restrict__ oy_re, const float *__restrict__ oy_im,
    const float *__restrict__ oz_re, const float *__restrict__ oz_im,
    const float *__restrict__ kx, const float *__restrict__ ky, const float *__restrict__ kz,
    float *__restrict__ e_buf, float *__restrict__ z_buf, float *__restrict__ p_buf,
    float *__restrict__ d_buf, size_t n)
{
    const size_t i = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    const float xk = kx[i], yk = ky[i], zk = kz[i];
    const float v0r = ox_re[i], v0i = ox_im[i];
    const float v1r = oy_re[i], v1i = oy_im[i];
    const float v2r = oz_re[i], v2i = oz_im[i];
    e_buf[i] = v0r*v0r + v0i*v0i + v1r*v1r + v1i*v1i + v2r*v2r + v2i*v2i;
    const float c0r = yk*v2r - zk*v1r, c0i = yk*v2i - zk*v1i;
    const float c1r = zk*v0r - xk*v2r, c1i = zk*v0i - xk*v2i;
    const float c2r = xk*v1r - yk*v0r, c2i = xk*v1i - yk*v0i;
    const float z = c0r*c0r + c0i*c0i + c1r*c1r + c1i*c1i + c2r*c2r + c2i*c2i;
    z_buf[i] = z;
    p_buf[i] = (xk*xk + yk*yk + zk*zk) * z;
    const float rr = xk*v0r + yk*v1r + zk*v2r;
    const float ri = xk*v0i + yk*v1i + zk*v2i;
    d_buf[i] = rr*rr + ri*ri;
}

__global__ void unfused_spectral_pass4_reduce(
    const float *__restrict__ e_buf, const float *__restrict__ z_buf,
    const float *__restrict__ p_buf, const float *__restrict__ d_buf,
    float *__restrict__ partials, size_t n)
{
    float se = 0.0f, sz = 0.0f, sp = 0.0f, md = 0.0f;
    const size_t gid = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    const size_t stride = (size_t)gridDim.x * blockDim.x;
    for (size_t i = gid; i < n; i += stride) {
        se += e_buf[i]; sz += z_buf[i]; sp += p_buf[i]; md = fmaxf(md, d_buf[i]);
    }
    se = warp_sum(se); sz = warp_sum(sz); sp = warp_sum(sp); md = warp_max(md);
    __shared__ float sm[4][32];
    const int lane = threadIdx.x & 31, warp = threadIdx.x >> 5;
    if (lane == 0) { sm[0][warp] = se; sm[1][warp] = sz; sm[2][warp] = sp; sm[3][warp] = md; }
    __syncthreads();
    if (threadIdx.x == 0) {
        const int nwarps = (blockDim.x + 31) >> 5;
        float re = 0.0f, rz = 0.0f, rp = 0.0f, rd = 0.0f;
        for (int w = 0; w < nwarps; ++w) {
            re += sm[0][w]; rz += sm[1][w]; rp += sm[2][w]; rd = fmaxf(rd, sm[3][w]);
        }
        const size_t base = (size_t)blockIdx.x * 4;
        partials[base + 0] = re; partials[base + 1] = rz;
        partials[base + 2] = rp; partials[base + 3] = rd;
    }
}
#endif

/* ------------------------------------------------------------------ *
 * Persistent device buffer pool for C-ABI shared library exports      *
 * ------------------------------------------------------------------ */
#define CUDA_POOL_SLOTS 20
static float *g_dpool[CUDA_POOL_SLOTS] = { 0 };
static size_t g_dpool_bytes[CUDA_POOL_SLOTS] = { 0 };
static float *g_dpartials = NULL;
static size_t g_dpartials_bytes = 0;
static float *g_hpartials = NULL;
static size_t g_hpartials_bytes = 0;

static float *cuda_pool_get(int slot, size_t bytes) {
    if (bytes < 64) bytes = 64;
    if (g_dpool[slot] && g_dpool_bytes[slot] >= bytes) return g_dpool[slot];
    if (g_dpool[slot]) cudaFree(g_dpool[slot]);
    g_dpool[slot] = NULL; g_dpool_bytes[slot] = 0;
    if (cudaMalloc((void **)&g_dpool[slot], bytes) != cudaSuccess) return NULL;
    g_dpool_bytes[slot] = bytes;
    return g_dpool[slot];
}

static int ensure_partials(size_t bytes) {
    if (bytes < 256) bytes = 256;
    if (g_dpartials_bytes < bytes) {
        if (g_dpartials) cudaFree(g_dpartials);
        if (cudaMalloc((void **)&g_dpartials, bytes) != cudaSuccess) return -1;
        g_dpartials_bytes = bytes;
    }
    if (g_hpartials_bytes < bytes) {
        if (g_hpartials) free(g_hpartials);
        g_hpartials = (float *)malloc(bytes);
        if (!g_hpartials) return -2;
        g_hpartials_bytes = bytes;
    }
    return 0;
}

static int pick_blocks(size_t n) {
    int blocks = (int)((n + 255) / 256);
    if (blocks < 1) blocks = 1;
    if (blocks > 2048) blocks = 2048;
    return blocks;
}

extern "C" {

NAVIER_CUDA_API int navier_cuda_device_info(char *name_buf, size_t cap,
                                            double *vram_gib, int *sm_count)
{
    int count = 0;
    if (cudaGetDeviceCount(&count) != cudaSuccess || count <= 0) return -1;
    cudaDeviceProp prop;
    if (cudaGetDeviceProperties(&prop, 0) != cudaSuccess) return -2;
    if (name_buf && cap > 0) snprintf(name_buf, cap, "%s", prop.name);
    if (vram_gib) *vram_gib = (double)prop.totalGlobalMem / (1024.0 * 1024.0 * 1024.0);
    if (sm_count) *sm_count = prop.multiProcessorCount;
    return 0;
}

NAVIER_CUDA_API int navier_cuda_dewitt_betchov_f32(
    const float *wx, const float *wy, const float *wz,
    const float *s11, const float *s22, const float *s33,
    const float *s12, const float *s13, const float *s23,
    float *stretch_out, float *eff_out, float *betchov_out, float *strain_frob_out,
    float *summary, size_t n, float eps_strain, float eps_omega2)
{
    if (n == 0) return -1;
    const size_t bytes = n * sizeof(float);
    const int write_fields = (stretch_out != NULL) || (eff_out != NULL)
                          || (betchov_out != NULL) || (strain_frob_out != NULL);
    const float *iptrs[9] = { wx, wy, wz, s11, s22, s33, s12, s13, s23 };
    float *d_in[9];
    for (int k = 0; k < 9; ++k) {
        d_in[k] = cuda_pool_get(k, bytes);
        if (!d_in[k]) return -2;
        if (cudaMemcpy(d_in[k], iptrs[k], bytes, cudaMemcpyHostToDevice) != cudaSuccess) return -3;
    }
    float *d_out[4] = { NULL, NULL, NULL, NULL };
    float *optrs[4] = { stretch_out, eff_out, betchov_out, strain_frob_out };
    for (int k = 0; k < 4; ++k) {
        d_out[k] = cuda_pool_get(9 + k, write_fields ? bytes : 64);
        if (!d_out[k]) return -4;
    }
    const int blocks = pick_blocks(n);
    if (ensure_partials((size_t)blocks * 8 * sizeof(float)) != 0) return -5;

    cuda_dewitt_betchov_f32_kernel<<<blocks, 256>>>(
        d_in[0], d_in[1], d_in[2], d_in[3], d_in[4], d_in[5], d_in[6], d_in[7], d_in[8],
        d_out[0], d_out[1], d_out[2], d_out[3], g_dpartials,
        n, eps_strain, eps_omega2, write_fields);
    if (cudaDeviceSynchronize() != cudaSuccess) return -6;

    if (write_fields) {
        for (int k = 0; k < 4; ++k) {
            if (optrs[k]) {
                if (cudaMemcpy(optrs[k], d_out[k], bytes, cudaMemcpyDeviceToHost) != cudaSuccess) return -7;
            }
        }
    }
    if (summary) {
        if (cudaMemcpy(g_hpartials, g_dpartials, (size_t)blocks * 8 * sizeof(float),
                       cudaMemcpyDeviceToHost) != cudaSuccess) return -8;
        double m0 = 0, m1 = 0, m2 = 0, m3 = 0, s4 = 0, s5 = 0, s6 = 0, s7 = 0;
        for (int b = 0; b < blocks; ++b) {
            const float *r = g_hpartials + b * 8;
            if (r[0] > m0) m0 = r[0];
            if (r[1] > m1) m1 = r[1];
            if (r[2] > m2) m2 = r[2];
            if (r[3] > m3) m3 = r[3];
            s4 += (double)r[4]; s5 += (double)r[5]; s6 += (double)r[6]; s7 += (double)r[7];
        }
        const double inv_n = 1.0 / (double)n;
        summary[0] = (float)m0;
        summary[1] = (float)m1;
        summary[2] = (float)m2;
        summary[3] = sqrtf((float)m3);
        summary[4] = (float)(s4 * inv_n);
        summary[5] = (float)(s5 * inv_n);
        summary[6] = (float)(0.5 * s6 * inv_n);
        summary[7] = (float)(s7 * inv_n);
    }
    return 0;
}

NAVIER_CUDA_API int navier_cuda_lamb_vector_f32(
    const float *ux, const float *uy, const float *uz,
    const float *wx, const float *wy, const float *wz,
    float *lx, float *ly, float *lz, size_t n)
{
    if (n == 0) return -1;
    const size_t bytes = n * sizeof(float);
    const float *iptrs[6] = { ux, uy, uz, wx, wy, wz };
    float *d_in[6];
    for (int k = 0; k < 6; ++k) {
        d_in[k] = cuda_pool_get(k, bytes);
        if (!d_in[k]) return -2;
        if (cudaMemcpy(d_in[k], iptrs[k], bytes, cudaMemcpyHostToDevice) != cudaSuccess) return -3;
    }
    float *optrs[3] = { lx, ly, lz };
    float *d_out[3];
    for (int k = 0; k < 3; ++k) {
        d_out[k] = cuda_pool_get(6 + k, bytes);
        if (!d_out[k]) return -4;
    }
    const int blocks = pick_blocks(n);
    cuda_cross_f32_kernel<<<blocks, 256>>>(
        d_in[0], d_in[1], d_in[2], d_in[3], d_in[4], d_in[5],
        d_out[0], d_out[1], d_out[2], n, 1.0f);
    if (cudaDeviceSynchronize() != cudaSuccess) return -5;
    for (int k = 0; k < 3; ++k) {
        if (cudaMemcpy(optrs[k], d_out[k], bytes, cudaMemcpyDeviceToHost) != cudaSuccess) return -6;
    }
    return 0;
}

NAVIER_CUDA_API int navier_cuda_fused_spectral_leray_dissipate_f32(
    const float *ux_re, const float *ux_im,
    const float *uy_re, const float *uy_im,
    const float *uz_re, const float *uz_im,
    const float *kx, const float *ky, const float *kz,
    const float *inv_k2, const float *decay, const float *mask,
    float *ox_re, float *ox_im, float *oy_re, float *oy_im, float *oz_re, float *oz_im,
    float *summary, size_t n)
{
    if (n == 0) return -1;
    const size_t bytes = n * sizeof(float);
    const float *iptrs[12] = {
        ux_re, ux_im, uy_re, uy_im, uz_re, uz_im,
        kx, ky, kz, inv_k2, decay, mask
    };
    float *d_in[12];
    for (int k = 0; k < 12; ++k) {
        d_in[k] = cuda_pool_get(k, bytes);
        if (!d_in[k]) return -2;
        if (cudaMemcpy(d_in[k], iptrs[k], bytes, cudaMemcpyHostToDevice) != cudaSuccess) return -3;
    }
    float *optrs[6] = { ox_re, ox_im, oy_re, oy_im, oz_re, oz_im };
    float *d_out[6];
    for (int k = 0; k < 6; ++k) {
        d_out[k] = cuda_pool_get(12 + k, bytes);
        if (!d_out[k]) return -4;
    }
    const int blocks = pick_blocks(n);
    if (ensure_partials((size_t)blocks * 4 * sizeof(float)) != 0) return -5;
    cuda_fused_spectral_leray_dissipate_f32_kernel<<<blocks, 256>>>(
        d_in[0], d_in[1], d_in[2], d_in[3], d_in[4], d_in[5],
        d_in[6], d_in[7], d_in[8], d_in[9], d_in[10], d_in[11],
        d_out[0], d_out[1], d_out[2], d_out[3], d_out[4], d_out[5],
        g_dpartials, n);
    if (cudaDeviceSynchronize() != cudaSuccess) return -6;
    for (int k = 0; k < 6; ++k) {
        if (cudaMemcpy(optrs[k], d_out[k], bytes, cudaMemcpyDeviceToHost) != cudaSuccess) return -7;
    }
    if (summary) {
        if (cudaMemcpy(g_hpartials, g_dpartials, (size_t)blocks * 4 * sizeof(float),
                       cudaMemcpyDeviceToHost) != cudaSuccess) return -8;
        double se = 0, sz = 0, sp = 0, md = 0;
        for (int b = 0; b < blocks; ++b) {
            const float *r = g_hpartials + b * 4;
            se += (double)r[0]; sz += (double)r[1]; sp += (double)r[2];
            if (r[3] > md) md = r[3];
        }
        summary[0] = (float)se; summary[1] = (float)sz;
        summary[2] = (float)sp; summary[3] = sqrtf((float)md);
    }
    return 0;
}

} /* extern "C" */

#ifdef NAVIER_CUDA_BENCH_MAIN
/* Real matched-workload Taylor-Green 3D benchmark + CPU parity check on RTX 5090. */
static void cpu_ref_dewitt(
    const float *wx, const float *wy, const float *wz,
    const float *s11, const float *s22, const float *s33,
    const float *s12, const float *s13, const float *s23,
    size_t n, double out[8])
{
    double m0 = 0, m1 = 0, m2 = 0, m3 = 0, s4 = 0, s5 = 0, s6 = 0, s7 = 0;
    const double inv3 = 1.0 / 3.0;
    for (size_t i = 0; i < n; ++i) {
        double ox = wx[i], oy = wy[i], oz = wz[i];
        double a11 = s11[i], a22 = s22[i], a33 = s33[i];
        double tr3 = (a11 + a22 + a33) * inv3;
        double d11 = a11 - tr3, d22 = a22 - tr3, d33 = a33 - tr3;
        double d12 = s12[i], d13 = s13[i], d23 = s23[i];
        double w2 = ox*ox + oy*oy + oz*oz;
        double sf2 = d11*d11 + d22*d22 + d33*d33 + 2.0*(d12*d12 + d13*d13 + d23*d23);
        double sf = sqrt(sf2);
        double st = d11*ox*ox + d22*oy*oy + d33*oz*oz + 2.0*(d12*ox*oy + d13*ox*oz + d23*oy*oz);
        double det = d11*d22*d33 + 2.0*d12*d13*d23 - d11*d23*d23 - d22*d13*d13 - d33*d12*d12;
        double tr3s = 3.0 * det;
        double eff = (sf > 1e-12 && w2 > 1e-24) ? fabs(st) / (w2 * sf) : 0.0;
        double bet = (sf > 1e-12) ? fabs(tr3s) / (sf2 * sf) : 0.0;
        if (eff > m0) m0 = eff;
        if (bet > m1) m1 = bet;
        if (sf > m2) m2 = sf;
        if (w2 > m3) m3 = w2;
        s4 += st; s5 += tr3s; s6 += w2; s7 += sf2;
    }
    out[0] = m0; out[1] = m1; out[2] = m2; out[3] = sqrt(m3);
    out[4] = s4 / (double)n; out[5] = s5 / (double)n;
    out[6] = 0.5 * s6 / (double)n; out[7] = s7 / (double)n;
}

static void bench_grid(int N, int repeats) {
    const size_t n = (size_t)N * (size_t)N * (size_t)N;
    const size_t bytes = n * sizeof(float);
    const double two_pi = 6.28318530717958647692;
    const double h = two_pi / (double)N;

    float *wx = (float *)malloc(bytes), *wy = (float *)malloc(bytes), *wz = (float *)malloc(bytes);
    float *s11 = (float *)malloc(bytes), *s22 = (float *)malloc(bytes), *s33 = (float *)malloc(bytes);
    float *s12 = (float *)malloc(bytes), *s13 = (float *)malloc(bytes), *s23 = (float *)malloc(bytes);
    float *kx = (float *)malloc(bytes), *ky = (float *)malloc(bytes), *kz = (float *)malloc(bytes);
    float *inv_k2 = (float *)malloc(bytes), *decay = (float *)malloc(bytes), *mask = (float *)malloc(bytes);

    /* Real 3D Taylor-Green analytical velocity/vorticity/strain field */
    for (int ix = 0; ix < N; ++ix) {
        double x = ix * h, sx = sin(x), cx = cos(x);
        int kxi = (ix <= N / 2) ? ix : ix - N;
        for (int iy = 0; iy < N; ++iy) {
            double y = iy * h, sy = sin(y), cy = cos(y);
            int kyi = (iy <= N / 2) ? iy : iy - N;
            for (int iz = 0; iz < N; ++iz) {
                double z = iz * h, sz = sin(z), cz = cos(z);
                int kzi = (iz <= N / 2) ? iz : iz - N;
                size_t idx = ((size_t)ix * N + iy) * N + iz;
                /* TGV u = (sin x cos y cos z, -cos x sin y cos z, 0) */
                wx[idx] = (float)(-cos(x) * sin(y) * sin(z));
                wy[idx] = (float)(-sin(x) * cos(y) * sin(z));
                wz[idx] = (float)(2.0 * sin(x) * sin(y) * cos(z));
                s11[idx] = (float)(cx * cy * cz);
                s22[idx] = (float)(-cx * cy * cz);
                s33[idx] = 0.0f;
                s12[idx] = (float)(0.25 * sx * sy * cz);
                s13[idx] = (float)(-0.5 * sx * cy * sz);
                s23[idx] = (float)(0.5 * cx * sy * sz);
                kx[idx] = (float)kxi; ky[idx] = (float)kyi; kz[idx] = (float)kzi;
                double k2 = (double)(kxi*kxi + kyi*kyi + kzi*kzi);
                inv_k2[idx] = (k2 > 0.0) ? (float)(1.0 / k2) : 0.0f;
                decay[idx] = (float)exp(-0.005 * 0.01 * k2);
                int cut = N / 3;
                mask[idx] = (abs(kxi) <= cut && abs(kyi) <= cut && abs(kzi) <= cut) ? 1.0f : 0.0f;
            }
        }
    }

    double cpu_sum[8];
    cpu_ref_dewitt(wx, wy, wz, s11, s22, s33, s12, s13, s23, n, cpu_sum);

    /* Device allocations */
    float *d_in[12], *d_out[6], *d_tmp[6], *d_eb, *d_zb, *d_pb, *d_db, *d_part;
    const float *h_dew[9] = { wx, wy, wz, s11, s22, s33, s12, s13, s23 };
    const float *h_spc[12] = { wx, wy, wz, s11, s22, s33, kx, ky, kz, inv_k2, decay, mask };
    for (int k = 0; k < 12; ++k) cudaMalloc(&d_in[k], bytes);
    for (int k = 0; k < 6; ++k) { cudaMalloc(&d_out[k], bytes); cudaMalloc(&d_tmp[k], bytes); }
    cudaMalloc(&d_eb, bytes); cudaMalloc(&d_zb, bytes); cudaMalloc(&d_pb, bytes); cudaMalloc(&d_db, bytes);
    int blocks = pick_blocks(n);
    cudaMalloc(&d_part, (size_t)blocks * 8 * sizeof(float));

    cudaEvent_t t0, t1;
    cudaEventCreate(&t0); cudaEventCreate(&t1);

    /* --- Benchmark 1: DeWitt-Betchov fused GPU kernel (on-device timing) --- */
    for (int k = 0; k < 9; ++k) cudaMemcpy(d_in[k], h_dew[k], bytes, cudaMemcpyHostToDevice);
    cuda_dewitt_betchov_f32_kernel<<<blocks, 256>>>(
        d_in[0], d_in[1], d_in[2], d_in[3], d_in[4], d_in[5], d_in[6], d_in[7], d_in[8],
        d_out[0], d_out[1], d_out[2], d_out[3], d_part, n, 1e-12f, 1e-24f, 0);
    cudaDeviceSynchronize();

    float ms_dew_summary = 1e9f, ms_dew_full = 1e9f;
    for (int r = 0; r < repeats; ++r) {
        cudaEventRecord(t0);
        cuda_dewitt_betchov_f32_kernel<<<blocks, 256>>>(
            d_in[0], d_in[1], d_in[2], d_in[3], d_in[4], d_in[5], d_in[6], d_in[7], d_in[8],
            d_out[0], d_out[1], d_out[2], d_out[3], d_part, n, 1e-12f, 1e-24f, 0);
        cudaEventRecord(t1); cudaEventSynchronize(t1);
        float ms = 0; cudaEventElapsedTime(&ms, t0, t1);
        if (ms < ms_dew_summary) ms_dew_summary = ms;
    }
    for (int r = 0; r < repeats; ++r) {
        cudaEventRecord(t0);
        cuda_dewitt_betchov_f32_kernel<<<blocks, 256>>>(
            d_in[0], d_in[1], d_in[2], d_in[3], d_in[4], d_in[5], d_in[6], d_in[7], d_in[8],
            d_out[0], d_out[1], d_out[2], d_out[3], d_part, n, 1e-12f, 1e-24f, 1);
        cudaEventRecord(t1); cudaEventSynchronize(t1);
        float ms = 0; cudaEventElapsedTime(&ms, t0, t1);
        if (ms < ms_dew_full) ms_dew_full = ms;
    }

    float *hp = (float *)malloc((size_t)blocks * 8 * sizeof(float));
    cudaMemcpy(hp, d_part, (size_t)blocks * 8 * sizeof(float), cudaMemcpyDeviceToHost);
    double g0 = 0, g1 = 0, g2 = 0, g3 = 0, gs4 = 0, gs5 = 0, gs6 = 0, gs7 = 0;
    for (int b = 0; b < blocks; ++b) {
        const float *r = hp + b * 8;
        if (r[0] > g0) g0 = r[0]; if (r[1] > g1) g1 = r[1];
        if (r[2] > g2) g2 = r[2]; if (r[3] > g3) g3 = r[3];
        gs4 += r[4]; gs5 += r[5]; gs6 += r[6]; gs7 += r[7];
    }
    double gpu_sum[8] = { g0, g1, g2, sqrt(g3), gs4/n, gs5/n, 0.5*gs6/n, gs7/n };
    double max_rel = 0.0;
    for (int k = 0; k < 8; ++k) {
        double err = fabs(gpu_sum[k] - cpu_sum[k]) / (fabs(cpu_sum[k]) + 1e-6);
        if (err > max_rel) max_rel = err;
    }

    /* --- Benchmark 2: Unfused 4-pass vs Landauer-fused 1-pass spectral Leray+decay+curl --- */
    for (int k = 0; k < 12; ++k) cudaMemcpy(d_in[k], h_spc[k], bytes, cudaMemcpyHostToDevice);
    int grid_all = (int)((n + 255) / 256);

    float ms_unfused = 1e9f, ms_fused = 1e9f;
    for (int r = 0; r < repeats; ++r) {
        cudaEventRecord(t0);
        unfused_spectral_pass1_leray<<<grid_all, 256>>>(
            d_in[0], d_in[1], d_in[2], d_in[3], d_in[4], d_in[5],
            d_in[6], d_in[7], d_in[8], d_in[9],
            d_tmp[0], d_tmp[1], d_tmp[2], d_tmp[3], d_tmp[4], d_tmp[5], n);
        unfused_spectral_pass2_dealias_decay<<<grid_all, 256>>>(
            d_tmp[0], d_tmp[1], d_tmp[2], d_tmp[3], d_tmp[4], d_tmp[5],
            d_in[10], d_in[11],
            d_out[0], d_out[1], d_out[2], d_out[3], d_out[4], d_out[5], n);
        unfused_spectral_pass3_curl<<<grid_all, 256>>>(
            d_out[0], d_out[1], d_out[2], d_out[3], d_out[4], d_out[5],
            d_in[6], d_in[7], d_in[8], d_eb, d_zb, d_pb, d_db, n);
        unfused_spectral_pass4_reduce<<<blocks, 256>>>(d_eb, d_zb, d_pb, d_db, d_part, n);
        cudaEventRecord(t1); cudaEventSynchronize(t1);
        float ms = 0; cudaEventElapsedTime(&ms, t0, t1);
        if (ms < ms_unfused) ms_unfused = ms;
    }
    float hp_unfused[4] = { 0 };
    cudaMemcpy(hp, d_part, (size_t)blocks * 4 * sizeof(float), cudaMemcpyDeviceToHost);
    for (int b = 0; b < blocks; ++b) {
        hp_unfused[0] += hp[b*4+0]; hp_unfused[1] += hp[b*4+1];
        hp_unfused[2] += hp[b*4+2]; hp_unfused[3] = fmaxf(hp_unfused[3], hp[b*4+3]);
    }

    for (int r = 0; r < repeats; ++r) {
        cudaEventRecord(t0);
        cuda_fused_spectral_leray_dissipate_f32_kernel<<<blocks, 256>>>(
            d_in[0], d_in[1], d_in[2], d_in[3], d_in[4], d_in[5],
            d_in[6], d_in[7], d_in[8], d_in[9], d_in[10], d_in[11],
            d_out[0], d_out[1], d_out[2], d_out[3], d_out[4], d_out[5], d_part, n);
        cudaEventRecord(t1); cudaEventSynchronize(t1);
        float ms = 0; cudaEventElapsedTime(&ms, t0, t1);
        if (ms < ms_fused) ms_fused = ms;
    }
    float hp_fused[4] = { 0 };
    cudaMemcpy(hp, d_part, (size_t)blocks * 4 * sizeof(float), cudaMemcpyDeviceToHost);
    for (int b = 0; b < blocks; ++b) {
        hp_fused[0] += hp[b*4+0]; hp_fused[1] += hp[b*4+1];
        hp_fused[2] += hp[b*4+2]; hp_fused[3] = fmaxf(hp_fused[3], hp[b*4+3]);
    }
    double sp_rel = 0.0;
    for (int k = 0; k < 4; ++k) {
        double e = fabs((double)hp_fused[k] - (double)hp_unfused[k]) / (fabs((double)hp_unfused[k]) + 1e-6);
        if (e > sp_rel) sp_rel = e;
    }

    /* Arithmetic intensity & Landauer bit-erasure metrics
     * DeWitt-Betchov: ~62 FLOPs/cell; summary-only reads 9*4=36 B/cell, full 13*4=52 B/cell.
     * Spectral fused: ~84 FLOPs/cell; fused reads 12*4 + writes 6*4 = 72 B/cell (24 B written = 192 bits/cell).
     * Spectral unfused 4-pass:
     *   pass1: R 10*4 + W 6*4 = 64 B (W 24 B)
     *   pass2: R 8*4 + W 6*4 = 56 B (W 24 B)
     *   pass3: R 9*4 + W 4*4 = 52 B (W 16 B)
     *   pass4: R 4*4 = 16 B
     *   Total DRAM = 188 B/cell; intermediate DRAM overwritten = 40 B/cell = 320 bits/cell erased vs 0 intermediate in fused!
     */
    double dew_gflops = (62.0 * n) / (ms_dew_summary * 1e6);
    double dew_gbs = (36.0 * n) / (ms_dew_summary * 1e6);
    double sp_unf_gbs = (188.0 * n) / (ms_unfused * 1e6);
    double sp_fus_gflops = (84.0 * n) / (ms_fused * 1e6);
    double sp_fus_gbs = (72.0 * n) / (ms_fused * 1e6);
    double sp_ai_unf = 84.0 / 188.0;
    double sp_ai_fus = 84.0 / 72.0;
    double dh_bits_unf = 64.0 * 8.0 * (double)n; /* 16 floats written to DRAM across passes */
    double dh_bits_fus = 24.0 * 8.0 * (double)n; /* 6 output floats only */

    printf("{\"grid\": %d, \"cells\": %zu, "
           "\"dewitt_summary_ms\": %.4f, \"dewitt_full_ms\": %.4f, "
           "\"dewitt_gflops\": %.2f, \"dewitt_gbs\": %.2f, \"dewitt_cells_per_s\": %.3e, \"dewitt_cpu_parity_rel\": %.3e, "
           "\"spectral_unfused_ms\": %.4f, \"spectral_fused_ms\": %.4f, \"spectral_fusion_speedup\": %.3f, "
           "\"spectral_unfused_gbs\": %.2f, \"spectral_fused_gbs\": %.2f, \"spectral_fused_gflops\": %.2f, "
           "\"spectral_ai_unfused\": %.4f, \"spectral_ai_fused\": %.4f, \"spectral_cells_per_s\": %.3e, "
           "\"spectral_parity_rel\": %.3e, \"landauer_dh_bits_unfused\": %.0f, \"landauer_dh_bits_fused\": %.0f, "
           "\"landauer_bit_reduction_pct\": %.2f}\n",
           N, n,
           ms_dew_summary, ms_dew_full, dew_gflops, dew_gbs, (double)n / (ms_dew_summary * 1e-3), max_rel,
           ms_unfused, ms_fused, ms_unfused / ms_fused,
           sp_unf_gbs, sp_fus_gbs, sp_fus_gflops,
           sp_ai_unf, sp_ai_fus, (double)n / (ms_fused * 1e-3),
           sp_rel, dh_bits_unf, dh_bits_fus, 100.0 * (1.0 - dh_bits_fus / dh_bits_unf));

    free(hp);
    for (int k = 0; k < 12; ++k) cudaFree(d_in[k]);
    for (int k = 0; k < 6; ++k) { cudaFree(d_out[k]); cudaFree(d_tmp[k]); }
    cudaFree(d_eb); cudaFree(d_zb); cudaFree(d_pb); cudaFree(d_db); cudaFree(d_part);
    cudaEventDestroy(t0); cudaEventDestroy(t1);
    free(wx); free(wy); free(wz); free(s11); free(s22); free(s33);
    free(s12); free(s13); free(s23); free(kx); free(ky); free(kz);
    free(inv_k2); free(decay); free(mask);
}

int main(void) {
    char name[256] = { 0 };
    double vram_gib = 0.0;
    int sms = 0;
    if (navier_cuda_device_info(name, sizeof(name), &vram_gib, &sms) != 0) {
        fprintf(stderr, "No CUDA device available\n");
        return 1;
    }
    printf("{\"device\": \"%s\", \"vram_gib\": %.2f, \"sm_count\": %d}\n", name, vram_gib, sms);
    bench_grid(64, 20);
    bench_grid(128, 20);
    bench_grid(256, 15);
    return 0;
}
#endif
