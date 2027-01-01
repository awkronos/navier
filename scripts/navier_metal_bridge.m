/* Objective-C Apple Metal C-ABI bridge for Navier Landauer-fused GPU kernels.
 *
 * Compiles with:
 *   clang -O3 -shared -fPIC -fobjc-arc -framework Metal -framework Foundation \
 *         scripts/navier_metal_bridge.m -o <cache>/libnavier_metal.dylib
 *
 * Loads scripts/navier_metal_kernels.metal at runtime (via newLibraryWithSource
 * so no Xcode metallib tool dependency is required) and caches compiled
 * MTLComputePipelineState objects and reusable MTLResourceStorageModeShared
 * buffers with zero arbitrary grid ceilings (bounded only by real GPU
 * maxBufferLength and recommendedMaxWorkingSetSize).
 */

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

typedef struct {
    uint32_t n;
    float    eps_strain;
    float    eps_omega2;
    uint32_t write_fields;
} MetalDeWittParams;

typedef struct {
    uint32_t n;
} MetalCountParams;

static id<MTLDevice>               g_device = nil;
static id<MTLCommandQueue>         g_queue = nil;
static id<MTLLibrary>              g_library = nil;
static id<MTLComputePipelineState> g_pso_dewitt = nil;
static id<MTLComputePipelineState> g_pso_lamb = nil;
static id<MTLComputePipelineState> g_pso_rot = nil;
static id<MTLComputePipelineState> g_pso_spectral = nil;
static id<MTLComputePipelineState> g_pso_torus = nil;

#define MAX_POOL_SLOTS 20
static id<MTLBuffer> g_pool[MAX_POOL_SLOTS];
static size_t        g_pool_bytes[MAX_POOL_SLOTS];
static id<MTLBuffer> g_dummy_buf = nil;
static id<MTLBuffer> g_partials_buf = nil;
static size_t        g_partials_bytes = 0;

static id<MTLBuffer> pool_buffer(int slot, size_t bytes) {
    if (bytes < 64) bytes = 64;
    if (g_pool[slot] != nil && g_pool_bytes[slot] >= bytes) {
        return g_pool[slot];
    }
    id<MTLBuffer> buf = [g_device newBufferWithLength:bytes
                                              options:MTLResourceStorageModeShared];
    if (buf == nil) return nil;
    g_pool[slot] = buf;
    g_pool_bytes[slot] = bytes;
    return buf;
}

static id<MTLBuffer> partials_buffer(size_t bytes) {
    if (bytes < 256) bytes = 256;
    if (g_partials_buf != nil && g_partials_bytes >= bytes) {
        return g_partials_buf;
    }
    id<MTLBuffer> buf = [g_device newBufferWithLength:bytes
                                              options:MTLResourceStorageModeShared];
    if (buf == nil) return nil;
    g_partials_buf = buf;
    g_partials_bytes = bytes;
    return buf;
}

static id<MTLBuffer> wrap_or_upload(int slot, const void *src, size_t bytes, int *is_nocopy) {
    static size_t page_sz = 0;
    if (page_sz == 0) page_sz = (size_t)getpagesize();
    if (src != NULL && bytes >= page_sz &&
        (((uintptr_t)src & (page_sz - 1)) == 0) &&
        ((bytes & (page_sz - 1)) == 0)) {
        id<MTLBuffer> nb = [g_device newBufferWithBytesNoCopy:(void *)src
                                                       length:bytes
                                                      options:MTLResourceStorageModeShared
                                                  deallocator:nil];
        if (nb != nil) {
            if (is_nocopy) *is_nocopy = 1;
            return nb;
        }
    }
    if (is_nocopy) *is_nocopy = 0;
    id<MTLBuffer> buf = pool_buffer(slot, bytes);
    if (buf != nil && src != NULL) {
        memcpy([buf contents], src, bytes);
    }
    return buf;
}

static id<MTLBuffer> wrap_or_alloc_out(int slot, void *dst, size_t bytes, int *is_nocopy) {
    static size_t page_sz = 0;
    if (page_sz == 0) page_sz = (size_t)getpagesize();
    if (dst != NULL && bytes >= page_sz &&
        (((uintptr_t)dst & (page_sz - 1)) == 0) &&
        ((bytes & (page_sz - 1)) == 0)) {
        id<MTLBuffer> nb = [g_device newBufferWithBytesNoCopy:dst
                                                       length:bytes
                                                      options:MTLResourceStorageModeShared
                                                  deallocator:nil];
        if (nb != nil) {
            if (is_nocopy) *is_nocopy = 1;
            return nb;
        }
    }
    if (is_nocopy) *is_nocopy = 0;
    return pool_buffer(slot, bytes);
}

static id<MTLComputePipelineState> make_pso(NSString *name) {
    id<MTLFunction> fn = [g_library newFunctionWithName:name];
    if (fn == nil) return nil;
    NSError *err = nil;
    id<MTLComputePipelineState> pso = [g_device newComputePipelineStateWithFunction:fn error:&err];
    if (err != nil) return nil;
    return pso;
}

int navier_metal_init(const char *metal_source_path) {
    @autoreleasepool {
        if (g_pso_dewitt != nil) return 0;
        g_device = MTLCreateSystemDefaultDevice();
        if (g_device == nil) return -1;
        g_queue = [g_device newCommandQueue];
        if (g_queue == nil) return -2;

        NSString *path = [NSString stringWithUTF8String:metal_source_path];
        NSError *err = nil;
        NSString *src = [NSString stringWithContentsOfFile:path
                                                  encoding:NSUTF8StringEncoding
                                                     error:&err];
        if (src == nil || err != nil) return -3;

        MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
        opts.fastMathEnabled = YES;
        g_library = [g_device newLibraryWithSource:src options:opts error:&err];
        if (g_library == nil || err != nil) {
            fprintf(stderr, "navier_metal_init compile error: %s\n",
                    err ? [[err localizedDescription] UTF8String] : "unknown");
            return -4;
        }

        g_pso_dewitt   = make_pso(@"metal_dewitt_betchov_f32");
        g_pso_lamb     = make_pso(@"metal_lamb_vector_f32");
        g_pso_rot      = make_pso(@"metal_rotational_cross_f32");
        g_pso_spectral = make_pso(@"metal_fused_spectral_leray_dissipate_f32");
        g_pso_torus    = make_pso(@"metal_torus_fused_multispectral_weld_f32");
        if (!g_pso_dewitt || !g_pso_lamb || !g_pso_rot || !g_pso_spectral || !g_pso_torus) {
            return -5;
        }
        g_dummy_buf = [g_device newBufferWithLength:64 options:MTLResourceStorageModeShared];
        return 0;
    }
}

int navier_metal_device_info(char *name_buf, size_t cap,
                             double *max_working_set_gib,
                             double *max_buffer_gib) {
    @autoreleasepool {
        if (g_device == nil) g_device = MTLCreateSystemDefaultDevice();
        if (g_device == nil) return -1;
        if (name_buf && cap > 0) {
            const char *nm = [[g_device name] UTF8String];
            snprintf(name_buf, cap, "%s", nm ? nm : "unknown");
        }
        if (max_working_set_gib) {
            *max_working_set_gib = (double)[g_device recommendedMaxWorkingSetSize] / (1024.0 * 1024.0 * 1024.0);
        }
        if (max_buffer_gib) {
            *max_buffer_gib = (double)[g_device maxBufferLength] / (1024.0 * 1024.0 * 1024.0);
        }
        return 0;
    }
}

static void pick_dispatch(id<MTLComputePipelineState> pso, size_t n,
                          NSUInteger *tg_size_out, NSUInteger *num_groups_out) {
    NSUInteger tg = 256;
    NSUInteger max_tg = [pso maxTotalThreadsPerThreadgroup];
    if (tg > max_tg) tg = max_tg;
    NSUInteger groups = (NSUInteger)((n + tg - 1) / tg);
    if (groups == 0) groups = 1;
    // Cap threadgroup count at 2048 so reduction partials stay <= 64 KB while
    // every thread grid-stride loops over arbitrarily huge uncapped grids.
    if (groups > 2048) groups = 2048;
    *tg_size_out = tg;
    *num_groups_out = groups;
}

int navier_metal_dewitt_betchov_f32(
    const float *wx, const float *wy, const float *wz,
    const float *s11, const float *s22, const float *s33,
    const float *s12, const float *s13, const float *s23,
    float *stretch_out, float *eff_out, float *betchov_out, float *strain_frob_out,
    float *summary, size_t n, float eps_strain, float eps_omega2)
{
    @autoreleasepool {
        if (!g_pso_dewitt || n == 0 || n > (size_t)UINT32_MAX) return -1;
        const size_t bytes = n * sizeof(float);
        const int write_fields = (stretch_out != NULL) || (eff_out != NULL)
                              || (betchov_out != NULL) || (strain_frob_out != NULL);

        id<MTLBuffer> b_in[9];
        const float *ptrs[9] = { wx, wy, wz, s11, s22, s33, s12, s13, s23 };
        for (int k = 0; k < 9; ++k) {
            b_in[k] = wrap_or_upload(k, ptrs[k], bytes, NULL);
            if (!b_in[k]) return -2;
        }

        int nc_out[4] = { 0, 0, 0, 0 };
        id<MTLBuffer> b_out[4];
        float *optrs[4] = { stretch_out, eff_out, betchov_out, strain_frob_out };
        for (int k = 0; k < 4; ++k) {
            if (write_fields && optrs[k] != NULL) {
                b_out[k] = wrap_or_alloc_out(9 + k, optrs[k], bytes, &nc_out[k]);
                if (!b_out[k]) return -3;
            } else {
                b_out[k] = g_dummy_buf;
                nc_out[k] = 1;
            }
        }

        NSUInteger tg_size = 256, num_groups = 1;
        pick_dispatch(g_pso_dewitt, n, &tg_size, &num_groups);
        id<MTLBuffer> b_part = partials_buffer((size_t)num_groups * 8 * sizeof(float));
        if (!b_part) return -4;

        MetalDeWittParams P = {
            (uint32_t)n, eps_strain, eps_omega2, write_fields ? 1u : 0u
        };

        id<MTLCommandBuffer> cmd = [g_queue commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
        [enc setComputePipelineState:g_pso_dewitt];
        for (int k = 0; k < 9; ++k) [enc setBuffer:b_in[k] offset:0 atIndex:(NSUInteger)k];
        for (int k = 0; k < 4; ++k) [enc setBuffer:b_out[k] offset:0 atIndex:(NSUInteger)(9 + k)];
        [enc setBuffer:b_part offset:0 atIndex:13];
        [enc setBytes:&P length:sizeof(P) atIndex:14];
        [enc dispatchThreadgroups:MTLSizeMake(num_groups, 1, 1)
            threadsPerThreadgroup:MTLSizeMake(tg_size, 1, 1)];
        [enc endEncoding];
        [cmd commit];
        [cmd waitUntilCompleted];
        if ([cmd status] != MTLCommandBufferStatusCompleted) return -5;

        if (write_fields) {
            for (int k = 0; k < 4; ++k) {
                if (optrs[k] != NULL && !nc_out[k]) {
                    memcpy(optrs[k], [b_out[k] contents], bytes);
                }
            }
        }

        if (summary) {
            const float *p = (const float *)[b_part contents];
            double max_eff = 0.0, max_betchov = 0.0, max_sf = 0.0, max_w2 = 0.0;
            double sum_stretch = 0.0, sum_tr_s3 = 0.0, sum_w2 = 0.0, sum_sf2 = 0.0;
            for (NSUInteger g = 0; g < num_groups; ++g) {
                const float *row = p + g * 8;
                if (row[0] > max_eff) max_eff = row[0];
                if (row[1] > max_betchov) max_betchov = row[1];
                if (row[2] > max_sf) max_sf = row[2];
                if (row[3] > max_w2) max_w2 = row[3];
                sum_stretch += (double)row[4];
                sum_tr_s3 += (double)row[5];
                sum_w2 += (double)row[6];
                sum_sf2 += (double)row[7];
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
        return 0;
    }
}

static int run_cross_metal(id<MTLComputePipelineState> pso,
                           const float *ux, const float *uy, const float *uz,
                           const float *wx, const float *wy, const float *wz,
                           float *ox, float *oy, float *oz, size_t n)
{
    @autoreleasepool {
        if (!pso || n == 0 || n > (size_t)UINT32_MAX) return -1;
        const size_t bytes = n * sizeof(float);
        const float *iptrs[6] = { ux, uy, uz, wx, wy, wz };
        id<MTLBuffer> b_in[6];
        for (int k = 0; k < 6; ++k) {
            b_in[k] = wrap_or_upload(k, iptrs[k], bytes, NULL);
            if (!b_in[k]) return -2;
        }
        float *optrs[3] = { ox, oy, oz };
        int nc[3] = { 0, 0, 0 };
        id<MTLBuffer> b_out[3];
        for (int k = 0; k < 3; ++k) {
            b_out[k] = wrap_or_alloc_out(6 + k, optrs[k], bytes, &nc[k]);
            if (!b_out[k]) return -3;
        }

        NSUInteger tg_size = 256, num_groups = 1;
        pick_dispatch(pso, n, &tg_size, &num_groups);
        MetalCountParams P = { (uint32_t)n };

        id<MTLCommandBuffer> cmd = [g_queue commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
        [enc setComputePipelineState:pso];
        for (int k = 0; k < 6; ++k) [enc setBuffer:b_in[k] offset:0 atIndex:(NSUInteger)k];
        for (int k = 0; k < 3; ++k) [enc setBuffer:b_out[k] offset:0 atIndex:(NSUInteger)(6 + k)];
        [enc setBytes:&P length:sizeof(P) atIndex:9];
        [enc dispatchThreadgroups:MTLSizeMake(num_groups, 1, 1)
            threadsPerThreadgroup:MTLSizeMake(tg_size, 1, 1)];
        [enc endEncoding];
        [cmd commit];
        [cmd waitUntilCompleted];
        if ([cmd status] != MTLCommandBufferStatusCompleted) return -5;

        for (int k = 0; k < 3; ++k) {
            if (!nc[k]) memcpy(optrs[k], [b_out[k] contents], bytes);
        }
        return 0;
    }
}

int navier_metal_lamb_vector_f32(
    const float *ux, const float *uy, const float *uz,
    const float *wx, const float *wy, const float *wz,
    float *lx, float *ly, float *lz, size_t n)
{
    return run_cross_metal(g_pso_lamb, ux, uy, uz, wx, wy, wz, lx, ly, lz, n);
}

int navier_metal_rotational_cross_f32(
    const float *ux, const float *uy, const float *uz,
    const float *wx, const float *wy, const float *wz,
    float *cx, float *cy, float *cz, size_t n)
{
    return run_cross_metal(g_pso_rot, ux, uy, uz, wx, wy, wz, cx, cy, cz, n);
}

int navier_metal_fused_spectral_leray_dissipate_f32(
    const float *ux_re, const float *ux_im,
    const float *uy_re, const float *uy_im,
    const float *uz_re, const float *uz_im,
    const float *kx, const float *ky, const float *kz,
    const float *inv_k2, const float *decay, const float *mask,
    float *ox_re, float *ox_im, float *oy_re, float *oy_im, float *oz_re, float *oz_im,
    float *summary, size_t n)
{
    @autoreleasepool {
        if (!g_pso_spectral || n == 0 || n > (size_t)UINT32_MAX) return -1;
        const size_t bytes = n * sizeof(float);
        const float *iptrs[12] = {
            ux_re, ux_im, uy_re, uy_im, uz_re, uz_im,
            kx, ky, kz, inv_k2, decay, mask
        };
        id<MTLBuffer> b_in[12];
        for (int k = 0; k < 12; ++k) {
            b_in[k] = wrap_or_upload(k, iptrs[k], bytes, NULL);
            if (!b_in[k]) return -2;
        }
        float *optrs[6] = { ox_re, ox_im, oy_re, oy_im, oz_re, oz_im };
        int nc[6] = { 0, 0, 0, 0, 0, 0 };
        id<MTLBuffer> b_out[6];
        for (int k = 0; k < 6; ++k) {
            b_out[k] = wrap_or_alloc_out(12 + k, optrs[k], bytes, &nc[k]);
            if (!b_out[k]) return -3;
        }

        NSUInteger tg_size = 256, num_groups = 1;
        pick_dispatch(g_pso_spectral, n, &tg_size, &num_groups);
        id<MTLBuffer> b_part = partials_buffer((size_t)num_groups * 4 * sizeof(float));
        if (!b_part) return -4;

        MetalCountParams P = { (uint32_t)n };
        id<MTLCommandBuffer> cmd = [g_queue commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
        [enc setComputePipelineState:g_pso_spectral];
        for (int k = 0; k < 12; ++k) [enc setBuffer:b_in[k] offset:0 atIndex:(NSUInteger)k];
        for (int k = 0; k < 6; ++k) [enc setBuffer:b_out[k] offset:0 atIndex:(NSUInteger)(12 + k)];
        [enc setBuffer:b_part offset:0 atIndex:18];
        [enc setBytes:&P length:sizeof(P) atIndex:19];
        [enc dispatchThreadgroups:MTLSizeMake(num_groups, 1, 1)
            threadsPerThreadgroup:MTLSizeMake(tg_size, 1, 1)];
        [enc endEncoding];
        [cmd commit];
        [cmd waitUntilCompleted];
        if ([cmd status] != MTLCommandBufferStatusCompleted) return -5;

        for (int k = 0; k < 6; ++k) {
            if (!nc[k]) memcpy(optrs[k], [b_out[k] contents], bytes);
        }
        if (summary) {
            const float *p = (const float *)[b_part contents];
            double sum_e = 0.0, sum_z = 0.0, sum_p = 0.0, max_div2 = 0.0;
            for (NSUInteger g = 0; g < num_groups; ++g) {
                const float *row = p + g * 4;
                sum_e += (double)row[0];
                sum_z += (double)row[1];
                sum_p += (double)row[2];
                if (row[3] > max_div2) max_div2 = row[3];
            }
            summary[0] = (float)sum_e;
            summary[1] = (float)sum_z;
            summary[2] = (float)sum_p;
            summary[3] = sqrtf((float)max_div2);
        }
        return 0;
    }
}

int navier_metal_torus_fused_multispectral_weld_f32(
    const float *amp_re, const float *amp_im,
    const float *decay, const float *weights, const float *ghost_mask,
    float *out_re, float *out_im, float *summary, size_t n)
{
    @autoreleasepool {
        if (!g_pso_torus || n == 0 || n > (size_t)UINT32_MAX) return -1;
        const size_t bytes = n * sizeof(float);
        const float *iptrs[5] = { amp_re, amp_im, decay, weights, ghost_mask };
        id<MTLBuffer> b_in[5];
        for (int k = 0; k < 5; ++k) {
            b_in[k] = wrap_or_upload(k, iptrs[k], bytes, NULL);
            if (!b_in[k]) return -2;
        }
        float *optrs[2] = { out_re, out_im };
        int nc[2] = { 0, 0 };
        id<MTLBuffer> b_out[2];
        for (int k = 0; k < 2; ++k) {
            b_out[k] = wrap_or_alloc_out(5 + k, optrs[k], bytes, &nc[k]);
            if (!b_out[k]) return -3;
        }

        NSUInteger tg_size = 256, num_groups = 1;
        pick_dispatch(g_pso_torus, n, &tg_size, &num_groups);
        id<MTLBuffer> b_part = partials_buffer((size_t)num_groups * 6 * sizeof(float));
        if (!b_part) return -4;

        MetalCountParams P = { (uint32_t)n };
        id<MTLCommandBuffer> cmd = [g_queue commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
        [enc setComputePipelineState:g_pso_torus];
        for (int k = 0; k < 5; ++k) [enc setBuffer:b_in[k] offset:0 atIndex:(NSUInteger)k];
        for (int k = 0; k < 2; ++k) [enc setBuffer:b_out[k] offset:0 atIndex:(NSUInteger)(5 + k)];
        [enc setBuffer:b_part offset:0 atIndex:7];
        [enc setBytes:&P length:sizeof(P) atIndex:8];
        [enc dispatchThreadgroups:MTLSizeMake(num_groups, 1, 1)
            threadsPerThreadgroup:MTLSizeMake(tg_size, 1, 1)];
        [enc endEncoding];
        [cmd commit];
        [cmd waitUntilCompleted];
        if ([cmd status] != MTLCommandBufferStatusCompleted) return -5;

        for (int k = 0; k < 2; ++k) {
            if (!nc[k]) memcpy(optrs[k], [b_out[k] contents], bytes);
        }
        if (summary) {
            const float *p = (const float *)[b_part contents];
            double e_bef = 0.0, e_aft = 0.0, w_aft = 0.0, max_a2 = 0.0, frey_e = 0.0, ghost_e = 0.0;
            for (NSUInteger g = 0; g < num_groups; ++g) {
                const float *row = p + g * 6;
                e_bef += (double)row[0];
                e_aft += (double)row[1];
                w_aft += (double)row[2];
                if (row[3] > max_a2) max_a2 = row[3];
                frey_e += (double)row[4];
                ghost_e += (double)row[5];
            }
            const double eb = 0.5 * e_bef;
            const double ea = 0.5 * e_aft;
            const double disp = eb - ea;
            summary[0] = (float)eb;
            summary[1] = (float)ea;
            summary[2] = (float)disp;
            summary[3] = (float)(0.5 * w_aft);
            summary[4] = sqrtf((float)max_a2);
            summary[5] = (float)(0.5 * frey_e);
            summary[6] = (float)(0.5 * ghost_e);
            summary[7] = (float)(disp / (eb + 1e-30));
        }
        return 0;
    }
}
