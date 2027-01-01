/* Fused pointwise diagnostic, spectral Leray-dissipation, and unified Torus
 * kernels for ``z8_navier_bridge``.
 *
 * All heavy kernels dispatch across all CPU cores on Apple Silicon via Grand
 * Central Dispatch (dispatch_apply_f) when n >= NAVIER_GCD_MIN_N, with
 * cache-line-aligned per-slice deterministic reduction (no atomics, no false
 * sharing, no arbitrary grid size cap).
 *
 * Complex numbers are handled as interleaved (re, im) pairs or SoA (re, im)
 * planes so the file compiles identically under any C11 toolchain.
 */

#include <math.h>
#include <stddef.h>

#ifdef __APPLE__
#include <dispatch/dispatch.h>
#endif

#define NAVIER_GCD_MIN_N   ((size_t)16384)
#define NAVIER_GCD_SLICES  ((size_t)32)

static size_t navier_slice_count(size_t n)
{
#ifdef __APPLE__
    if (n < NAVIER_GCD_MIN_N) {
        return 1;
    }
    size_t slices = n / ((size_t)4096);
    if (slices < 2) slices = 2;
    if (slices > NAVIER_GCD_SLICES) slices = NAVIER_GCD_SLICES;
    return slices;
#else
    (void)n;
    return 1;
#endif
}

/* ------------------------------------------------------------------ *
 * 1. Fused spectral vorticity + symmetric strain-rate tensor builder  *
 * ------------------------------------------------------------------ */
typedef struct {
    const double *vhat;
    const double *kx;
    const double *ky;
    const double *kz;
    double *out;
    size_t m;
    size_t slices;
} StrainCurlCtx;

static void strain_curl_range(const StrainCurlCtx *ctx, size_t lo, size_t hi)
{
    const size_t m = ctx->m;
    const double *restrict u0 = ctx->vhat;
    const double *restrict u1 = ctx->vhat + 2 * m;
    const double *restrict u2 = ctx->vhat + 4 * m;
    const double *restrict kx = ctx->kx;
    const double *restrict ky = ctx->ky;
    const double *restrict kz = ctx->kz;

    double *restrict w0  = ctx->out;
    double *restrict w1  = ctx->out + 2 * m;
    double *restrict w2  = ctx->out + 4 * m;
    double *restrict s11 = ctx->out + 6 * m;
    double *restrict s22 = ctx->out + 8 * m;
    double *restrict s33 = ctx->out + 10 * m;
    double *restrict s12 = ctx->out + 12 * m;
    double *restrict s13 = ctx->out + 14 * m;
    double *restrict s23 = ctx->out + 16 * m;

    for (size_t i = lo; i < hi; ++i) {
        const size_t j = 2 * i;
        const double a = kx[i], b = ky[i], c = kz[i];
        const double u0r = u0[j], u0i = u0[j + 1];
        const double u1r = u1[j], u1i = u1[j + 1];
        const double u2r = u2[j], u2i = u2[j + 1];

        const double t0r = b * u2r - c * u1r;
        const double t0i = b * u2i - c * u1i;
        const double t1r = c * u0r - a * u2r;
        const double t1i = c * u0i - a * u2i;
        const double t2r = a * u1r - b * u0r;
        const double t2i = a * u1i - b * u0i;
        w0[j] = -t0i; w0[j + 1] = t0r;
        w1[j] = -t1i; w1[j + 1] = t1r;
        w2[j] = -t2i; w2[j + 1] = t2r;

        s11[j] = -a * u0i; s11[j + 1] = a * u0r;
        s22[j] = -b * u1i; s22[j + 1] = b * u1r;
        s33[j] = -c * u2i; s33[j + 1] = c * u2r;

        const double h12r = 0.5 * (b * u0r + a * u1r);
        const double h12i = 0.5 * (b * u0i + a * u1i);
        s12[j] = -h12i; s12[j + 1] = h12r;

        const double h13r = 0.5 * (c * u0r + a * u2r);
        const double h13i = 0.5 * (c * u0i + a * u2i);
        s13[j] = -h13i; s13[j + 1] = h13r;

        const double h23r = 0.5 * (c * u1r + b * u2r);
        const double h23i = 0.5 * (c * u1i + b * u2i);
        s23[j] = -h23i; s23[j + 1] = h23r;
    }
}

#ifdef __APPLE__
static void strain_curl_worker(void *raw, size_t slice)
{
    const StrainCurlCtx *ctx = (const StrainCurlCtx *)raw;
    const size_t lo = (ctx->m * slice) / ctx->slices;
    const size_t hi = (ctx->m * (slice + 1)) / ctx->slices;
    strain_curl_range(ctx, lo, hi);
}
#endif

void navier_spectral_strain_curl_hat(const double *restrict vhat,
                                     const double *restrict kx,
                                     const double *restrict ky,
                                     const double *restrict kz,
                                     double *restrict out,
                                     size_t m)
{
    StrainCurlCtx ctx = { vhat, kx, ky, kz, out, m, navier_slice_count(m) };
#ifdef __APPLE__
    if (ctx.slices > 1) {
        dispatch_apply_f(
            ctx.slices,
            dispatch_get_global_queue(QOS_CLASS_USER_INTERACTIVE, 0),
            &ctx,
            strain_curl_worker
        );
        return;
    }
#endif
    strain_curl_range(&ctx, 0, m);
}

/* ------------------------------------------------------------------ *
 * 2. Fused DeWitt-Betchov invariants (f64 and f32, multi-core GCD)    *
 * ------------------------------------------------------------------ */
typedef struct {
    const double *wx, *wy, *wz;
    const double *s11, *s22, *s33, *s12, *s13, *s23;
    double *stretch_out, *eff_out, *betchov_out, *strain_frob_out;
    double *partials; /* slices * 8 doubles */
    size_t n;
    size_t slices;
    double eps_strain;
    double eps_omega2;
} DeWittF64Ctx;

static void dewitt_f64_range(const DeWittF64Ctx *ctx, size_t lo, size_t hi, double *part)
{
    const double inv3 = 1.0 / 3.0;
    const double *restrict wx = ctx->wx;
    const double *restrict wy = ctx->wy;
    const double *restrict wz = ctx->wz;
    const double *restrict s11 = ctx->s11;
    const double *restrict s22 = ctx->s22;
    const double *restrict s33 = ctx->s33;
    const double *restrict s12 = ctx->s12;
    const double *restrict s13 = ctx->s13;
    const double *restrict s23 = ctx->s23;
    double *restrict stretch_out = ctx->stretch_out;
    double *restrict eff_out = ctx->eff_out;
    double *restrict betchov_out = ctx->betchov_out;
    double *restrict strain_frob_out = ctx->strain_frob_out;
    const double eps_strain = ctx->eps_strain;
    const double eps_omega2 = ctx->eps_omega2;
    const size_t write_fields =
        (stretch_out != NULL) || (eff_out != NULL) || (betchov_out != NULL) || (strain_frob_out != NULL);

    double max_eff = 0.0, max_betchov = 0.0, max_sf = 0.0, max_w2 = 0.0;
    double sum_stretch = 0.0, sum_tr_s3 = 0.0, sum_w2 = 0.0, sum_sf2 = 0.0;

    if (write_fields) {
        for (size_t i = lo; i < hi; ++i) {
            const double ox = wx[i], oy = wy[i], oz = wz[i];
            const double a11 = s11[i], a22 = s22[i], a33 = s33[i];
            const double tr3 = (a11 + a22 + a33) * inv3;
            const double d11 = a11 - tr3, d22 = a22 - tr3, d33 = a33 - tr3;
            const double d12 = s12[i], d13 = s13[i], d23 = s23[i];

            const double omega2 = ox * ox + oy * oy + oz * oz;
            const double sf2 = d11 * d11 + d22 * d22 + d33 * d33
                             + 2.0 * (d12 * d12 + d13 * d13 + d23 * d23);
            const double sf = sqrt(sf2);
            const double stretch = d11 * ox * ox + d22 * oy * oy + d33 * oz * oz
                                 + 2.0 * (d12 * ox * oy + d13 * ox * oz + d23 * oy * oz);
            const double det_d = d11 * d22 * d33
                               + 2.0 * d12 * d13 * d23
                               - d11 * d23 * d23
                               - d22 * d13 * d13
                               - d33 * d12 * d12;
            const double tr_s3 = 3.0 * det_d;

            double eff = 0.0;
            if (sf > eps_strain && omega2 > eps_omega2) {
                eff = fabs(stretch) / (omega2 * sf);
            }
            double betchov = 0.0;
            if (sf > eps_strain) {
                betchov = fabs(tr_s3) / (sf2 * sf);
            }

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
    } else {
        for (size_t i = lo; i < hi; ++i) {
            const double ox = wx[i], oy = wy[i], oz = wz[i];
            const double a11 = s11[i], a22 = s22[i], a33 = s33[i];
            const double tr3 = (a11 + a22 + a33) * inv3;
            const double d11 = a11 - tr3, d22 = a22 - tr3, d33 = a33 - tr3;
            const double d12 = s12[i], d13 = s13[i], d23 = s23[i];

            const double omega2 = ox * ox + oy * oy + oz * oz;
            const double sf2 = d11 * d11 + d22 * d22 + d33 * d33
                             + 2.0 * (d12 * d12 + d13 * d13 + d23 * d23);
            const double sf = sqrt(sf2);
            const double stretch = d11 * ox * ox + d22 * oy * oy + d33 * oz * oz
                                 + 2.0 * (d12 * ox * oy + d13 * ox * oz + d23 * oy * oz);
            const double det_d = d11 * d22 * d33
                               + 2.0 * d12 * d13 * d23
                               - d11 * d23 * d23
                               - d22 * d13 * d13
                               - d33 * d12 * d12;
            const double tr_s3 = 3.0 * det_d;

            double eff = 0.0;
            if (sf > eps_strain && omega2 > eps_omega2) {
                eff = fabs(stretch) / (omega2 * sf);
            }
            double betchov = 0.0;
            if (sf > eps_strain) {
                betchov = fabs(tr_s3) / (sf2 * sf);
            }

            if (eff > max_eff) max_eff = eff;
            if (betchov > max_betchov) max_betchov = betchov;
            if (sf > max_sf) max_sf = sf;
            if (omega2 > max_w2) max_w2 = omega2;
            sum_stretch += stretch;
            sum_tr_s3 += tr_s3;
            sum_w2 += omega2;
            sum_sf2 += sf2;
        }
    }

    part[0] = max_eff;
    part[1] = max_betchov;
    part[2] = max_sf;
    part[3] = max_w2;
    part[4] = sum_stretch;
    part[5] = sum_tr_s3;
    part[6] = sum_w2;
    part[7] = sum_sf2;
}

#ifdef __APPLE__
static void dewitt_f64_worker(void *raw, size_t slice)
{
    const DeWittF64Ctx *ctx = (const DeWittF64Ctx *)raw;
    const size_t lo = (ctx->n * slice) / ctx->slices;
    const size_t hi = (ctx->n * (slice + 1)) / ctx->slices;
    dewitt_f64_range(ctx, lo, hi, ctx->partials + slice * 8);
}
#endif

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
    double partials[NAVIER_GCD_SLICES * 8];
    const size_t slices = navier_slice_count(n);
    DeWittF64Ctx ctx = {
        wx, wy, wz, s11, s22, s33, s12, s13, s23,
        stretch_out, eff_out, betchov_out, strain_frob_out,
        partials, n, slices, eps_strain, eps_omega2
    };

#ifdef __APPLE__
    if (slices > 1) {
        dispatch_apply_f(
            slices,
            dispatch_get_global_queue(QOS_CLASS_USER_INTERACTIVE, 0),
            &ctx,
            dewitt_f64_worker
        );
    } else
#endif
    {
        dewitt_f64_range(&ctx, 0, n, partials);
    }

    if (summary && n > 0) {
        double max_eff = 0.0, max_betchov = 0.0, max_sf = 0.0, max_w2 = 0.0;
        double sum_stretch = 0.0, sum_tr_s3 = 0.0, sum_w2 = 0.0, sum_sf2 = 0.0;
        for (size_t s = 0; s < slices; ++s) {
            const double *p = partials + s * 8;
            if (p[0] > max_eff) max_eff = p[0];
            if (p[1] > max_betchov) max_betchov = p[1];
            if (p[2] > max_sf) max_sf = p[2];
            if (p[3] > max_w2) max_w2 = p[3];
            sum_stretch += p[4];
            sum_tr_s3 += p[5];
            sum_w2 += p[6];
            sum_sf2 += p[7];
        }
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

typedef struct {
    const float *wx, *wy, *wz;
    const float *s11, *s22, *s33, *s12, *s13, *s23;
    float *stretch_out, *eff_out, *betchov_out, *strain_frob_out;
    double *partials;
    size_t n;
    size_t slices;
    float eps_strain;
    float eps_omega2;
} DeWittF32Ctx;

static void dewitt_f32_range(const DeWittF32Ctx *ctx, size_t lo, size_t hi, double *part)
{
    const float inv3 = 1.0f / 3.0f;
    const float *restrict wx = ctx->wx;
    const float *restrict wy = ctx->wy;
    const float *restrict wz = ctx->wz;
    const float *restrict s11 = ctx->s11;
    const float *restrict s22 = ctx->s22;
    const float *restrict s33 = ctx->s33;
    const float *restrict s12 = ctx->s12;
    const float *restrict s13 = ctx->s13;
    const float *restrict s23 = ctx->s23;
    float *restrict stretch_out = ctx->stretch_out;
    float *restrict eff_out = ctx->eff_out;
    float *restrict betchov_out = ctx->betchov_out;
    float *restrict strain_frob_out = ctx->strain_frob_out;
    const float eps_strain = ctx->eps_strain;
    const float eps_omega2 = ctx->eps_omega2;
    const size_t write_fields =
        (stretch_out != NULL) || (eff_out != NULL) || (betchov_out != NULL) || (strain_frob_out != NULL);

    float max_eff = 0.0f, max_betchov = 0.0f, max_sf = 0.0f, max_w2 = 0.0f;
    double sum_stretch = 0.0, sum_tr_s3 = 0.0, sum_w2 = 0.0, sum_sf2 = 0.0;

    if (write_fields) {
        for (size_t i = lo; i < hi; ++i) {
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
    } else {
        for (size_t i = lo; i < hi; ++i) {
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

            if (eff > max_eff) max_eff = eff;
            if (betchov > max_betchov) max_betchov = betchov;
            if (sf > max_sf) max_sf = sf;
            if (omega2 > max_w2) max_w2 = omega2;
            sum_stretch += (double)stretch;
            sum_tr_s3 += (double)tr_s3;
            sum_w2 += (double)omega2;
            sum_sf2 += (double)sf2;
        }
    }

    part[0] = (double)max_eff;
    part[1] = (double)max_betchov;
    part[2] = (double)max_sf;
    part[3] = (double)max_w2;
    part[4] = sum_stretch;
    part[5] = sum_tr_s3;
    part[6] = sum_w2;
    part[7] = sum_sf2;
}

#ifdef __APPLE__
static void dewitt_f32_worker(void *raw, size_t slice)
{
    const DeWittF32Ctx *ctx = (const DeWittF32Ctx *)raw;
    const size_t lo = (ctx->n * slice) / ctx->slices;
    const size_t hi = (ctx->n * (slice + 1)) / ctx->slices;
    dewitt_f32_range(ctx, lo, hi, ctx->partials + slice * 8);
}
#endif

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
    double partials[NAVIER_GCD_SLICES * 8];
    const size_t slices = navier_slice_count(n);
    DeWittF32Ctx ctx = {
        wx, wy, wz, s11, s22, s33, s12, s13, s23,
        stretch_out, eff_out, betchov_out, strain_frob_out,
        partials, n, slices, eps_strain, eps_omega2
    };

#ifdef __APPLE__
    if (slices > 1) {
        dispatch_apply_f(
            slices,
            dispatch_get_global_queue(QOS_CLASS_USER_INTERACTIVE, 0),
            &ctx,
            dewitt_f32_worker
        );
    } else
#endif
    {
        dewitt_f32_range(&ctx, 0, n, partials);
    }

    if (summary && n > 0) {
        double max_eff = 0.0, max_betchov = 0.0, max_sf = 0.0, max_w2 = 0.0;
        double sum_stretch = 0.0, sum_tr_s3 = 0.0, sum_w2 = 0.0, sum_sf2 = 0.0;
        for (size_t s = 0; s < slices; ++s) {
            const double *p = partials + s * 8;
            if (p[0] > max_eff) max_eff = p[0];
            if (p[1] > max_betchov) max_betchov = p[1];
            if (p[2] > max_sf) max_sf = p[2];
            if (p[3] > max_w2) max_w2 = p[3];
            sum_stretch += p[4];
            sum_tr_s3 += p[5];
            sum_w2 += p[6];
            sum_sf2 += p[7];
        }
        const double inv_n = 1.0 / (double)n;
        summary[0] = (float)max_eff;
        summary[1] = (float)max_betchov;
        summary[2] = (float)max_sf;
        summary[3] = sqrtf((float)max_w2);
        summary[4] = (float)(sum_stretch * inv_n);
        summary[5] = (float)(sum_tr_s3 * inv_n);
        summary[6] = (float)(0.5 * sum_w2 * inv_n);
        summary[7] = (float)(sum_sf2 * inv_n);
    }
}

/* ------------------------------------------------------------------ *
 * 3. Planar SoA Lamb vector L = u x omega and rotational cross        *
 * ------------------------------------------------------------------ */
typedef struct {
    const double *ux, *uy, *uz;
    const double *wx, *wy, *wz;
    double *lx, *ly, *lz;
    size_t n;
    size_t slices;
} CrossF64Ctx;

static void lamb_f64_range(const CrossF64Ctx *ctx, size_t lo, size_t hi)
{
    const double *restrict ux = ctx->ux, *restrict uy = ctx->uy, *restrict uz = ctx->uz;
    const double *restrict wx = ctx->wx, *restrict wy = ctx->wy, *restrict wz = ctx->wz;
    double *restrict lx = ctx->lx, *restrict ly = ctx->ly, *restrict lz = ctx->lz;
    for (size_t i = lo; i < hi; ++i) {
        const double a0 = ux[i], a1 = uy[i], a2 = uz[i];
        const double b0 = wx[i], b1 = wy[i], b2 = wz[i];
        lx[i] = a1 * b2 - a2 * b1;
        ly[i] = a2 * b0 - a0 * b2;
        lz[i] = a0 * b1 - a1 * b0;
    }
}

#ifdef __APPLE__
static void lamb_f64_worker(void *raw, size_t slice)
{
    const CrossF64Ctx *ctx = (const CrossF64Ctx *)raw;
    const size_t lo = (ctx->n * slice) / ctx->slices;
    const size_t hi = (ctx->n * (slice + 1)) / ctx->slices;
    lamb_f64_range(ctx, lo, hi);
}
#endif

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
    CrossF64Ctx ctx = { ux, uy, uz, wx, wy, wz, lx, ly, lz, n, navier_slice_count(n) };
#ifdef __APPLE__
    if (ctx.slices > 1) {
        dispatch_apply_f(
            ctx.slices,
            dispatch_get_global_queue(QOS_CLASS_USER_INTERACTIVE, 0),
            &ctx,
            lamb_f64_worker
        );
        return;
    }
#endif
    lamb_f64_range(&ctx, 0, n);
}

typedef struct {
    const float *ux, *uy, *uz;
    const float *wx, *wy, *wz;
    float *ox, *oy, *oz;
    size_t n;
    size_t slices;
    float sign; /* +1.0f for u x w (Lamb), -1.0f for w x u (rotational) */
} CrossF32Ctx;

static void cross_f32_range(const CrossF32Ctx *ctx, size_t lo, size_t hi)
{
    const float *restrict ux = ctx->ux, *restrict uy = ctx->uy, *restrict uz = ctx->uz;
    const float *restrict wx = ctx->wx, *restrict wy = ctx->wy, *restrict wz = ctx->wz;
    float *restrict ox = ctx->ox, *restrict oy = ctx->oy, *restrict oz = ctx->oz;
    if (ctx->sign > 0.0f) {
        for (size_t i = lo; i < hi; ++i) {
            const float a0 = ux[i], a1 = uy[i], a2 = uz[i];
            const float b0 = wx[i], b1 = wy[i], b2 = wz[i];
            ox[i] = a1 * b2 - a2 * b1;
            oy[i] = a2 * b0 - a0 * b2;
            oz[i] = a0 * b1 - a1 * b0;
        }
    } else {
        for (size_t i = lo; i < hi; ++i) {
            const float a0 = ux[i], a1 = uy[i], a2 = uz[i];
            const float b0 = wx[i], b1 = wy[i], b2 = wz[i];
            ox[i] = b1 * a2 - b2 * a1;
            oy[i] = b2 * a0 - b0 * a2;
            oz[i] = b0 * a1 - b1 * a0;
        }
    }
}

#ifdef __APPLE__
static void cross_f32_worker(void *raw, size_t slice)
{
    const CrossF32Ctx *ctx = (const CrossF32Ctx *)raw;
    const size_t lo = (ctx->n * slice) / ctx->slices;
    const size_t hi = (ctx->n * (slice + 1)) / ctx->slices;
    cross_f32_range(ctx, lo, hi);
}
#endif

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
    CrossF32Ctx ctx = { ux, uy, uz, wx, wy, wz, lx, ly, lz, n, navier_slice_count(n), 1.0f };
#ifdef __APPLE__
    if (ctx.slices > 1) {
        dispatch_apply_f(
            ctx.slices,
            dispatch_get_global_queue(QOS_CLASS_USER_INTERACTIVE, 0),
            &ctx,
            cross_f32_worker
        );
        return;
    }
#endif
    cross_f32_range(&ctx, 0, n);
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
    CrossF32Ctx ctx = { ux, uy, uz, wx, wy, wz, cx, cy, cz, n, navier_slice_count(n), -1.0f };
#ifdef __APPLE__
    if (ctx.slices > 1) {
        dispatch_apply_f(
            ctx.slices,
            dispatch_get_global_queue(QOS_CLASS_USER_INTERACTIVE, 0),
            &ctx,
            cross_f32_worker
        );
        return;
    }
#endif
    cross_f32_range(&ctx, 0, n);
}

/* ------------------------------------------------------------------ *
 * 4. Landauer-fused spectral dealias + Leray + viscous decay + curl   *
 *    + energy/enstrophy/palinstrophy/divergence reduction (f64 & f32) *
 *    Single register-resident pass eliminating 4 DRAM passes.         *
 * ------------------------------------------------------------------ */
typedef struct {
    const double *ux_re, *ux_im, *uy_re, *uy_im, *uz_re, *uz_im;
    const double *kx, *ky, *kz, *inv_k2, *decay, *mask;
    double *ox_re, *ox_im, *oy_re, *oy_im, *oz_re, *oz_im;
    double *partials; /* slices * 4 doubles */
    size_t n;
    size_t slices;
} SpectralFusedF64Ctx;

static void spectral_fused_f64_range(const SpectralFusedF64Ctx *ctx, size_t lo, size_t hi, double *part)
{
    const double *restrict ux_re = ctx->ux_re, *restrict ux_im = ctx->ux_im;
    const double *restrict uy_re = ctx->uy_re, *restrict uy_im = ctx->uy_im;
    const double *restrict uz_re = ctx->uz_re, *restrict uz_im = ctx->uz_im;
    const double *restrict kx = ctx->kx, *restrict ky = ctx->ky, *restrict kz = ctx->kz;
    const double *restrict inv_k2 = ctx->inv_k2, *restrict decay = ctx->decay, *restrict mask = ctx->mask;
    double *restrict ox_re = ctx->ox_re, *restrict ox_im = ctx->ox_im;
    double *restrict oy_re = ctx->oy_re, *restrict oy_im = ctx->oy_im;
    double *restrict oz_re = ctx->oz_re, *restrict oz_im = ctx->oz_im;

    double sum_e = 0.0, sum_z = 0.0, sum_p = 0.0, max_div2 = 0.0;
    for (size_t i = lo; i < hi; ++i) {
        const double dc = decay[i] * mask[i];
        const double xk = kx[i], yk = ky[i], zk = kz[i];
        const double ik2 = inv_k2[i];

        const double u0r = ux_re[i], u0i = ux_im[i];
        const double u1r = uy_re[i], u1i = uy_im[i];
        const double u2r = uz_re[i], u2i = uz_im[i];

        const double dr = (xk * u0r + yk * u1r + zk * u2r) * ik2;
        const double di = (xk * u0i + yk * u1i + zk * u2i) * ik2;

        const double v0r = (u0r - xk * dr) * dc;
        const double v0i = (u0i - xk * di) * dc;
        const double v1r = (u1r - yk * dr) * dc;
        const double v1i = (u1i - yk * di) * dc;
        const double v2r = (u2r - zk * dr) * dc;
        const double v2i = (u2i - zk * di) * dc;

        ox_re[i] = v0r; ox_im[i] = v0i;
        oy_re[i] = v1r; oy_im[i] = v1i;
        oz_re[i] = v2r; oz_im[i] = v2i;

        const double e_m = v0r * v0r + v0i * v0i + v1r * v1r + v1i * v1i + v2r * v2r + v2i * v2i;
        const double c0r = yk * v2r - zk * v1r;
        const double c0i = yk * v2i - zk * v1i;
        const double c1r = zk * v0r - xk * v2r;
        const double c1i = zk * v0i - xk * v2i;
        const double c2r = xk * v1r - yk * v0r;
        const double c2i = xk * v1i - yk * v0i;
        const double z_m = c0r * c0r + c0i * c0i + c1r * c1r + c1i * c1i + c2r * c2r + c2i * c2i;
        const double k2 = xk * xk + yk * yk + zk * zk;

        const double res_r = xk * v0r + yk * v1r + zk * v2r;
        const double res_i = xk * v0i + yk * v1i + zk * v2i;
        const double div2 = res_r * res_r + res_i * res_i;

        sum_e += e_m;
        sum_z += z_m;
        sum_p += k2 * z_m;
        if (div2 > max_div2) max_div2 = div2;
    }
    part[0] = sum_e;
    part[1] = sum_z;
    part[2] = sum_p;
    part[3] = max_div2;
}

#ifdef __APPLE__
static void spectral_fused_f64_worker(void *raw, size_t slice)
{
    const SpectralFusedF64Ctx *ctx = (const SpectralFusedF64Ctx *)raw;
    const size_t lo = (ctx->n * slice) / ctx->slices;
    const size_t hi = (ctx->n * (slice + 1)) / ctx->slices;
    spectral_fused_f64_range(ctx, lo, hi, ctx->partials + slice * 4);
}
#endif

void navier_fused_spectral_leray_dissipate_f64(
    const double *restrict ux_re, const double *restrict ux_im,
    const double *restrict uy_re, const double *restrict uy_im,
    const double *restrict uz_re, const double *restrict uz_im,
    const double *restrict kx, const double *restrict ky, const double *restrict kz,
    const double *restrict inv_k2, const double *restrict decay, const double *restrict mask,
    double *restrict ox_re, double *restrict ox_im,
    double *restrict oy_re, double *restrict oy_im,
    double *restrict oz_re, double *restrict oz_im,
    double *restrict summary, size_t n)
{
    double partials[NAVIER_GCD_SLICES * 4];
    const size_t slices = navier_slice_count(n);
    SpectralFusedF64Ctx ctx = {
        ux_re, ux_im, uy_re, uy_im, uz_re, uz_im,
        kx, ky, kz, inv_k2, decay, mask,
        ox_re, ox_im, oy_re, oy_im, oz_re, oz_im,
        partials, n, slices
    };
#ifdef __APPLE__
    if (slices > 1) {
        dispatch_apply_f(
            slices,
            dispatch_get_global_queue(QOS_CLASS_USER_INTERACTIVE, 0),
            &ctx,
            spectral_fused_f64_worker
        );
    } else
#endif
    {
        spectral_fused_f64_range(&ctx, 0, n, partials);
    }
    if (summary) {
        double sum_e = 0.0, sum_z = 0.0, sum_p = 0.0, max_div2 = 0.0;
        for (size_t s = 0; s < slices; ++s) {
            const double *p = partials + s * 4;
            sum_e += p[0];
            sum_z += p[1];
            sum_p += p[2];
            if (p[3] > max_div2) max_div2 = p[3];
        }
        summary[0] = sum_e;
        summary[1] = sum_z;
        summary[2] = sum_p;
        summary[3] = sqrt(max_div2);
    }
}

typedef struct {
    const float *ux_re, *ux_im, *uy_re, *uy_im, *uz_re, *uz_im;
    const float *kx, *ky, *kz, *inv_k2, *decay, *mask;
    float *ox_re, *ox_im, *oy_re, *oy_im, *oz_re, *oz_im;
    double *partials;
    size_t n;
    size_t slices;
} SpectralFusedF32Ctx;

static void spectral_fused_f32_range(const SpectralFusedF32Ctx *ctx, size_t lo, size_t hi, double *part)
{
    const float *restrict ux_re = ctx->ux_re, *restrict ux_im = ctx->ux_im;
    const float *restrict uy_re = ctx->uy_re, *restrict uy_im = ctx->uy_im;
    const float *restrict uz_re = ctx->uz_re, *restrict uz_im = ctx->uz_im;
    const float *restrict kx = ctx->kx, *restrict ky = ctx->ky, *restrict kz = ctx->kz;
    const float *restrict inv_k2 = ctx->inv_k2, *restrict decay = ctx->decay, *restrict mask = ctx->mask;
    float *restrict ox_re = ctx->ox_re, *restrict ox_im = ctx->ox_im;
    float *restrict oy_re = ctx->oy_re, *restrict oy_im = ctx->oy_im;
    float *restrict oz_re = ctx->oz_re, *restrict oz_im = ctx->oz_im;

    double sum_e = 0.0, sum_z = 0.0, sum_p = 0.0, max_div2 = 0.0;
    for (size_t i = lo; i < hi; ++i) {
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

        const double e_m = (double)v0r * v0r + (double)v0i * v0i
                         + (double)v1r * v1r + (double)v1i * v1i
                         + (double)v2r * v2r + (double)v2i * v2i;
        const float c0r = yk * v2r - zk * v1r;
        const float c0i = yk * v2i - zk * v1i;
        const float c1r = zk * v0r - xk * v2r;
        const float c1i = zk * v0i - xk * v2i;
        const float c2r = xk * v1r - yk * v0r;
        const float c2i = xk * v1i - yk * v0i;
        const double z_m = (double)c0r * c0r + (double)c0i * c0i
                         + (double)c1r * c1r + (double)c1i * c1i
                         + (double)c2r * c2r + (double)c2i * c2i;
        const double k2 = (double)xk * xk + (double)yk * yk + (double)zk * zk;

        const double res_r = (double)xk * v0r + (double)yk * v1r + (double)zk * v2r;
        const double res_i = (double)xk * v0i + (double)yk * v1i + (double)zk * v2i;
        const double div2 = res_r * res_r + res_i * res_i;

        sum_e += e_m;
        sum_z += z_m;
        sum_p += k2 * z_m;
        if (div2 > max_div2) max_div2 = div2;
    }
    part[0] = sum_e;
    part[1] = sum_z;
    part[2] = sum_p;
    part[3] = max_div2;
}

#ifdef __APPLE__
static void spectral_fused_f32_worker(void *raw, size_t slice)
{
    const SpectralFusedF32Ctx *ctx = (const SpectralFusedF32Ctx *)raw;
    const size_t lo = (ctx->n * slice) / ctx->slices;
    const size_t hi = (ctx->n * (slice + 1)) / ctx->slices;
    spectral_fused_f32_range(ctx, lo, hi, ctx->partials + slice * 4);
}
#endif

void navier_fused_spectral_leray_dissipate_f32(
    const float *restrict ux_re, const float *restrict ux_im,
    const float *restrict uy_re, const float *restrict uy_im,
    const float *restrict uz_re, const float *restrict uz_im,
    const float *restrict kx, const float *restrict ky, const float *restrict kz,
    const float *restrict inv_k2, const float *restrict decay, const float *restrict mask,
    float *restrict ox_re, float *restrict ox_im,
    float *restrict oy_re, float *restrict oy_im,
    float *restrict oz_re, float *restrict oz_im,
    float *restrict summary, size_t n)
{
    double partials[NAVIER_GCD_SLICES * 4];
    const size_t slices = navier_slice_count(n);
    SpectralFusedF32Ctx ctx = {
        ux_re, ux_im, uy_re, uy_im, uz_re, uz_im,
        kx, ky, kz, inv_k2, decay, mask,
        ox_re, ox_im, oy_re, oy_im, oz_re, oz_im,
        partials, n, slices
    };
#ifdef __APPLE__
    if (slices > 1) {
        dispatch_apply_f(
            slices,
            dispatch_get_global_queue(QOS_CLASS_USER_INTERACTIVE, 0),
            &ctx,
            spectral_fused_f32_worker
        );
    } else
#endif
    {
        spectral_fused_f32_range(&ctx, 0, n, partials);
    }
    if (summary) {
        double sum_e = 0.0, sum_z = 0.0, sum_p = 0.0, max_div2 = 0.0;
        for (size_t s = 0; s < slices; ++s) {
            const double *p = partials + s * 4;
            sum_e += p[0];
            sum_z += p[1];
            sum_p += p[2];
            if (p[3] > max_div2) max_div2 = p[3];
        }
        summary[0] = (float)sum_e;
        summary[1] = (float)sum_z;
        summary[2] = (float)sum_p;
        summary[3] = sqrtf((float)max_div2);
    }
}

/* ------------------------------------------------------------------ *
 * 5. Unified Torus full-duplex multispectral weld (f64, GCD-parallel) *
 * ------------------------------------------------------------------ */
typedef struct {
    const double *amp_re, *amp_im, *decay, *weights, *ghost_mask;
    double *out_re, *out_im;
    double *partials; /* slices * 6 doubles */
    size_t n;
    size_t slices;
} TorusWeldF64Ctx;

static void torus_weld_f64_range(const TorusWeldF64Ctx *ctx, size_t lo, size_t hi, double *part)
{
    const double *restrict amp_re = ctx->amp_re;
    const double *restrict amp_im = ctx->amp_im;
    const double *restrict decay = ctx->decay;
    const double *restrict weights = ctx->weights;
    const double *restrict ghost_mask = ctx->ghost_mask;
    double *restrict out_re = ctx->out_re;
    double *restrict out_im = ctx->out_im;

    double e_bef = 0.0, e_aft = 0.0, w_aft = 0.0, max_a2 = 0.0, frey_e = 0.0, ghost_e = 0.0;
    for (size_t i = lo; i < hi; ++i) {
        const double re = amp_re[i], im = amp_im[i];
        const double d = decay[i], wt = weights[i], gm = ghost_mask[i];
        const double keep = 1.0 - gm;
        const double a2_bef = re * re + im * im;
        const double dre = re * d * keep;
        const double dim = im * d * keep;
        out_re[i] = dre;
        out_im[i] = dim;
        const double a2_aft = dre * dre + dim * dim;
        const double gre = re * d * gm;
        const double gim = im * d * gm;
        e_bef += a2_bef;
        e_aft += a2_aft;
        w_aft += wt * a2_aft;
        ghost_e += gre * gre + gim * gim;
        if (a2_aft > max_a2) max_a2 = a2_aft;
        if (i >= 12 && i < 16) frey_e += a2_aft;
    }
    part[0] = e_bef;
    part[1] = e_aft;
    part[2] = w_aft;
    part[3] = max_a2;
    part[4] = frey_e;
    part[5] = ghost_e;
}

#ifdef __APPLE__
static void torus_weld_f64_worker(void *raw, size_t slice)
{
    const TorusWeldF64Ctx *ctx = (const TorusWeldF64Ctx *)raw;
    const size_t lo = (ctx->n * slice) / ctx->slices;
    const size_t hi = (ctx->n * (slice + 1)) / ctx->slices;
    torus_weld_f64_range(ctx, lo, hi, ctx->partials + slice * 6);
}
#endif

void navier_torus_fused_multispectral_weld_f64(
    const double *restrict amp_re, const double *restrict amp_im,
    const double *restrict decay, const double *restrict weights,
    const double *restrict ghost_mask,
    double *restrict out_re, double *restrict out_im,
    double *restrict summary, size_t n)
{
    double partials[NAVIER_GCD_SLICES * 6];
    const size_t slices = navier_slice_count(n);
    TorusWeldF64Ctx ctx = {
        amp_re, amp_im, decay, weights, ghost_mask,
        out_re, out_im, partials, n, slices
    };
#ifdef __APPLE__
    if (slices > 1) {
        dispatch_apply_f(
            slices,
            dispatch_get_global_queue(QOS_CLASS_USER_INTERACTIVE, 0),
            &ctx,
            torus_weld_f64_worker
        );
    } else
#endif
    {
        torus_weld_f64_range(&ctx, 0, n, partials);
    }
    if (summary) {
        double e_bef = 0.0, e_aft = 0.0, w_aft = 0.0, max_a2 = 0.0, frey_e = 0.0, ghost_e = 0.0;
        for (size_t s = 0; s < slices; ++s) {
            const double *p = partials + s * 6;
            e_bef += p[0];
            e_aft += p[1];
            w_aft += p[2];
            if (p[3] > max_a2) max_a2 = p[3];
            frey_e += p[4];
            ghost_e += p[5];
        }
        const double eb = 0.5 * e_bef;
        const double ea = 0.5 * e_aft;
        const double disp = eb - ea;
        summary[0] = eb;
        summary[1] = ea;
        summary[2] = disp;
        summary[3] = 0.5 * w_aft;
        summary[4] = sqrt(max_a2);
        summary[5] = 0.5 * frey_e;
        summary[6] = 0.5 * ghost_e;
        summary[7] = disp / (eb + 1e-30);
    }
}
