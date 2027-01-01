/* Fused pointwise diagnostic and analytic kernels for ``z8_navier_bridge``.
 *
 * The pseudo-spectral IFRK4 step kernels (pre_transform, cross, post_leray,
 * stage2/3/4, combine, axpy) live canonically in
 * ``reality/solvers/navier/navier_kernels.c`` (loaded via
 * ``scripts/navier_accel.py``) and were removed here to eliminate duplication.
 *
 * This file retains only the live IEEE-754 double kernels consumed by
 * ``scripts/z8_navier_bridge.py`` (spectral strain/curl builder, DeWitt
 * Betchov invariants, Lamb vector, and 2D direct Laplace evaluation) as
 * parity/high-precision companions to ``scripts/z8_navier_kernels.e8``.
 *
 * Complex numbers are handled as interleaved (re, im) doubles rather than
 * C99 _Complex so the file compiles identically under any C11 toolchain.
 */

#include <math.h>
#include <stddef.h>

/* ------------------------------------------------------------------ *
 * 5. Fused spectral vorticity + symmetric strain-rate tensor builder  *
 *    (G3-NAVIER-Z8-SOLVER-1208).                                      *
 *                                                                     *
 *    Packs 9 half-spectrum components into ``out`` (9*m complex):     *
 *      0..2: omega_hat = i * (k x u_hat)                              *
 *      3..5: S11, S22, S33 = i*kx*u0, i*ky*u1, i*kz*u2                *
 *      6..8: S12, S13, S23 = 0.5*i*(ky*u0+kx*u1), ...                 *
 *    Enables a single batched irfftn(9, n, n, n) instead of ~25       *
 *    NumPy ufunc dispatches + separate transforms.                    *
 * ------------------------------------------------------------------ */
void navier_spectral_strain_curl_hat(const double *restrict vhat,
                                     const double *restrict kx,
                                     const double *restrict ky,
                                     const double *restrict kz,
                                     double *restrict out,
                                     size_t m)
{
    const double *u0 = vhat;
    const double *u1 = vhat + 2 * m;
    const double *u2 = vhat + 4 * m;

    double *w0  = out;
    double *w1  = out + 2 * m;
    double *w2  = out + 4 * m;
    double *s11 = out + 6 * m;
    double *s22 = out + 8 * m;
    double *s33 = out + 10 * m;
    double *s12 = out + 12 * m;
    double *s13 = out + 14 * m;
    double *s23 = out + 16 * m;

    for (size_t i = 0; i < m; ++i) {
        const size_t j = 2 * i;
        const double a = kx[i], b = ky[i], c = kz[i];
        const double u0r = u0[j], u0i = u0[j + 1];
        const double u1r = u1[j], u1i = u1[j + 1];
        const double u2r = u2[j], u2i = u2[j + 1];

        /* omega = i * (k x u) */
        const double t0r = b * u2r - c * u1r;
        const double t0i = b * u2i - c * u1i;
        const double t1r = c * u0r - a * u2r;
        const double t1i = c * u0i - a * u2i;
        const double t2r = a * u1r - b * u0r;
        const double t2i = a * u1i - b * u0i;
        w0[j] = -t0i; w0[j + 1] = t0r;
        w1[j] = -t1i; w1[j + 1] = t1r;
        w2[j] = -t2i; w2[j + 1] = t2r;

        /* S_ab = 0.5 * i * (k_a u_b + k_b u_a); multiply by i: (r,i) -> (-i, r) */
        s11[j] = -(a * u0i); s11[j + 1] = a * u0r;
        s22[j] = -(b * u1i); s22[j + 1] = b * u1r;
        s33[j] = -(c * u2i); s33[j + 1] = c * u2r;

        s12[j]     = -0.5 * (b * u0i + a * u1i);
        s12[j + 1] =  0.5 * (b * u0r + a * u1r);
        s13[j]     = -0.5 * (c * u0i + a * u2i);
        s13[j + 1] =  0.5 * (c * u0r + a * u2r);
        s23[j]     = -0.5 * (c * u1i + b * u2i);
        s23[j + 1] =  0.5 * (c * u1r + b * u2r);
    }
}

/* ------------------------------------------------------------------ *
 * 6. Fused DeWitt traceless-strain + Betchov cubic diagnostics (f64)  *
 *                                                                     *
 *    For each grid point i in 0..n:                                   *
 *      D = S - (tr(S)/3) I  (exact traceless projection)              *
 *      stretch = omega^T D omega                                      *
 *      eff     = |stretch| / (|omega|^2 |D|_F)  <= sqrt(2/3)          *
 *      betchov = |tr(D^3)| / |D|_F^3 = 3|det(D)| / |D|_F^3 <= 1/sqrt6 *
 *      strain_frob = |D|_F                                            *
 *                                                                     *
 *    Optional output arrays (any of stretch_out, eff_out,             *
 *    betchov_out, strain_frob_out may be NULL for reduction-only).    *
 *    ``summary`` (length 8, if non-NULL) receives:                    *
 *      [0] max_eff          [1] max_betchov                           *
 *      [2] max_strain_frob  [3] max_vorticity                         *
 *      [4] mean_stretch     [5] mean_tr_s3                            *
 *      [6] enstrophy (0.5*mean(|omega|^2))                            *
 *      [7] mean_strain_sq   (mean(|D|_F^2))                           *
 * ------------------------------------------------------------------ */
void navier_dewitt_betchov_f64(const double *restrict wx,
                               const double *restrict wy,
                               const double *restrict wz,
                               const double *restrict s11,
                               const double *restrict s22,
                               const double *restrict s33,
                               const double *restrict s12,
                               const double *restrict s13,
                               const double *restrict s23,
                               double *restrict stretch_out,
                               double *restrict eff_out,
                               double *restrict betchov_out,
                               double *restrict strain_frob_out,
                               double *restrict summary,
                               size_t n,
                               double eps_strain,
                               double eps_omega2)
{
    const double inv3 = 1.0 / 3.0;
    double max_eff = 0.0;
    double max_betchov = 0.0;
    double max_sf = 0.0;
    double max_w2 = 0.0;
    double sum_stretch = 0.0;
    double sum_tr_s3 = 0.0;
    double sum_w2 = 0.0;
    double sum_sf2 = 0.0;

    for (size_t i = 0; i < n; ++i) {
        const double ox = wx[i], oy = wy[i], oz = wz[i];
        const double a11 = s11[i], a22 = s22[i], a33 = s33[i];
        const double tr3 = (a11 + a22 + a33) * inv3;
        const double d11 = a11 - tr3;
        const double d22 = a22 - tr3;
        const double d33 = a33 - tr3;
        const double d12 = s12[i], d13 = s13[i], d23 = s23[i];

        const double omega2 = ox * ox + oy * oy + oz * oz;
        const double sf2 = d11 * d11 + d22 * d22 + d33 * d33
                         + 2.0 * (d12 * d12 + d13 * d13 + d23 * d23);
        const double sf = sqrt(sf2 > 0.0 ? sf2 : 0.0);

        const double stretch = d11 * ox * ox + d22 * oy * oy + d33 * oz * oz
                             + 2.0 * (d12 * ox * oy + d13 * ox * oz + d23 * oy * oz);
        const double eff = (sf > eps_strain && omega2 > eps_omega2)
                         ? fabs(stretch) / (omega2 * sf)
                         : 0.0;

        const double det_d = d11 * d22 * d33
                           + 2.0 * d12 * d13 * d23
                           - d11 * d23 * d23
                           - d22 * d13 * d13
                           - d33 * d12 * d12;
        const double tr_s3 = 3.0 * det_d;
        const double betchov = (sf > eps_strain)
                             ? fabs(tr_s3) / (sf2 * sf)
                             : 0.0;

        if (stretch_out) stretch_out[i] = stretch;
        if (eff_out) eff_out[i] = eff;
        if (betchov_out) betchov_out[i] = betchov;
        if (strain_frob_out) strain_frob_out[i] = sf;

        if (eff > max_eff) max_eff = eff;
        if (betchov > max_betchov) max_betchov = betchov;
        if (sf > max_sf) max_sf = sf;
        if (omega2 > max_w2) max_w2 = omega2;
        sum_stretch += stretch;
        sum_tr_s3 += tr_s3;
        sum_w2 += omega2;
        sum_sf2 += sf2;
    }

    if (summary && n > 0) {
        const double inv_n = 1.0 / (double)n;
        summary[0] = max_eff;
        summary[1] = max_betchov;
        summary[2] = max_sf;
        summary[3] = sqrt(max_w2);
        summary[4] = sum_stretch * inv_n;
        summary[5] = sum_tr_s3 * inv_n;
        summary[6] = 0.5 * sum_w2 * inv_n;
        summary[7] = sum_sf2 * inv_n;
    }
}

/* Single-precision companion matching z8_navier_kernels.e8 */
void navier_dewitt_betchov_f32(const float *restrict wx,
                               const float *restrict wy,
                               const float *restrict wz,
                               const float *restrict s11,
                               const float *restrict s22,
                               const float *restrict s33,
                               const float *restrict s12,
                               const float *restrict s13,
                               const float *restrict s23,
                               float *restrict stretch_out,
                               float *restrict eff_out,
                               float *restrict betchov_out,
                               float *restrict strain_frob_out,
                               float *restrict summary,
                               size_t n,
                               float eps_strain,
                               float eps_omega2)
{
    const float inv3 = 1.0f / 3.0f;
    float max_eff = 0.0f;
    float max_betchov = 0.0f;
    float max_sf = 0.0f;
    float max_w2 = 0.0f;
    double sum_stretch = 0.0;
    double sum_tr_s3 = 0.0;
    double sum_w2 = 0.0;
    double sum_sf2 = 0.0;

    for (size_t i = 0; i < n; ++i) {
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
        const float sf = sqrtf(sf2 > 0.0f ? sf2 : 0.0f);

        const float stretch = d11 * ox * ox + d22 * oy * oy + d33 * oz * oz
                            + 2.0f * (d12 * ox * oy + d13 * ox * oz + d23 * oy * oz);
        const float eff = (sf > eps_strain && omega2 > eps_omega2)
                        ? fabsf(stretch) / (omega2 * sf)
                        : 0.0f;

        const float det_d = d11 * d22 * d33
                          + 2.0f * d12 * d13 * d23
                          - d11 * d23 * d23
                          - d22 * d13 * d13
                          - d33 * d12 * d12;
        const float tr_s3 = 3.0f * det_d;
        const float betchov = (sf > eps_strain)
                            ? fabsf(tr_s3) / (sf2 * sf)
                            : 0.0f;

        if (stretch_out) stretch_out[i] = stretch;
        if (eff_out) eff_out[i] = eff;
        if (betchov_out) betchov_out[i] = betchov;
        if (strain_frob_out) strain_frob_out[i] = sf;

        if (eff > max_eff) max_eff = eff;
        if (betchov > max_betchov) max_betchov = betchov;
        if (sf > max_sf) max_sf = sf;
        if (omega2 > max_w2) max_w2 = omega2;
        sum_stretch += (double)stretch;
        sum_tr_s3 += (double)tr_s3;
        sum_w2 += (double)omega2;
        sum_sf2 += (double)sf2;
    }

    if (summary && n > 0) {
        const double inv_n = 1.0 / (double)n;
        summary[0] = max_eff;
        summary[1] = max_betchov;
        summary[2] = max_sf;
        summary[3] = sqrtf(max_w2);
        summary[4] = (float)(sum_stretch * inv_n);
        summary[5] = (float)(sum_tr_s3 * inv_n);
        summary[6] = (float)(0.5 * sum_w2 * inv_n);
        summary[7] = (float)(sum_sf2 * inv_n);
    }
}

/* ------------------------------------------------------------------ *
 * 7. Planar SoA Lamb vector L = u x omega (f64 and f32)               *
 * ------------------------------------------------------------------ */
void navier_lamb_vector_f64(const double *restrict ux,
                            const double *restrict uy,
                            const double *restrict uz,
                            const double *restrict wx,
                            const double *restrict wy,
                            const double *restrict wz,
                            double *restrict lx,
                            double *restrict ly,
                            double *restrict lz,
                            size_t n)
{
    for (size_t i = 0; i < n; ++i) {
        const double a0 = ux[i], a1 = uy[i], a2 = uz[i];
        const double b0 = wx[i], b1 = wy[i], b2 = wz[i];
        lx[i] = a1 * b2 - a2 * b1;
        ly[i] = a2 * b0 - a0 * b2;
        lz[i] = a0 * b1 - a1 * b0;
    }
}

void navier_lamb_vector_f32(const float *restrict ux,
                            const float *restrict uy,
                            const float *restrict uz,
                            const float *restrict wx,
                            const float *restrict wy,
                            const float *restrict wz,
                            float *restrict lx,
                            float *restrict ly,
                            float *restrict lz,
                            size_t n)
{
    for (size_t i = 0; i < n; ++i) {
        const float a0 = ux[i], a1 = uy[i], a2 = uz[i];
        const float b0 = wx[i], b1 = wy[i], b2 = wz[i];
        lx[i] = a1 * b2 - a2 * b1;
        ly[i] = a2 * b0 - a0 * b2;
        lz[i] = a0 * b1 - a1 * b0;
    }
}

void navier_rotational_cross_f32(const float *restrict ux,
                                 const float *restrict uy,
                                 const float *restrict uz,
                                 const float *restrict wx,
                                 const float *restrict wy,
                                 const float *restrict wz,
                                 float *restrict cx,
                                 float *restrict cy,
                                 float *restrict cz,
                                 size_t n)
{
    for (size_t i = 0; i < n; ++i) {
        const float a0 = ux[i], a1 = uy[i], a2 = uz[i];
        const float b0 = wx[i], b1 = wy[i], b2 = wz[i];
        cx[i] = b1 * a2 - b2 * a1;
        cy[i] = b2 * a0 - b0 * a2;
        cz[i] = b0 * a1 - b1 * a0;
    }
}
