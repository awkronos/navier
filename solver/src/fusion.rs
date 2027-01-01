//! Fusion-pipeline ingestion: winner tables for the spectral step.
//!
//! One row per solver grid naming which backend answers one IFRK4 spectral
//! step and which verifier certifies it. The three divergent
//! implementations (CPU f64 `core.rs`, WebGPU f32 `gpu.rs`, WASM exports
//! in `lib.rs`) are united by the single E8 kernel
//! `solver/e8/spectral_step.e8` (`e8_kernel.rs`): one integrating-factor
//! RK4 step (dealiased rotational product + Leray projection) over the
//! stored convention `U(k) = N^3 u-hat(k)`, with the f64 gap closed by
//! automatic double-single tables (`split_f64` in the bridge hands the
//! transcendentals/divisions — viscous factors, Leray inverse, twiddles —
//! to the f32-only e8c as hi+lo pairs).
//!
//! The default verifier is the interval-cert 1-ulp walk
//! (`solver/interval_cert/`): f64 outward-rounded envelopes
//! (`float64_cert.py`, mirrored bit-for-bit by `ns_interval_cert.e8`)
//! certify the energy-balance diagnostic score at the reported operands,
//! and the f32 walk (`float32_cert.py`) does the same at f32 precision for
//! the WebGPU arm. Rows cite the fluid bench
//! (`solver/examples/ns_kernels_bench.rs`, Z8FLUID-1212).

/// One winner-table row: the backend answering one spectral step at grid
/// `n`, and the verifier certifying it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SpectralWinner {
    /// Solver grid (any even integer >= 4; uncapped).
    pub grid: usize,
    /// CPU backend (native + WASM share the f64 kernel).
    pub cpu_f64: &'static str,
    /// WebGPU backend (f32 WGSL kernels).
    pub webgpu_f32: &'static str,
    /// Unified E8 kernel (double-single tables over f32).
    pub e8: &'static str,
    /// Default verifier: interval-cert 1-ulp walk at the backend's precision.
    pub verifier: &'static str,
    /// Measurement citation.
    pub cite: &'static str,
}

/// Winner row for one grid. Uncapped: admits any mathematically valid even
/// grid `n >= 4` (bounded only by physical memory / GPU buffer limits at
/// solver construction time).
pub fn spectral_winner(grid: usize) -> Option<SpectralWinner> {
    if grid >= 4 && grid.is_multiple_of(2) {
        Some(SpectralWinner {
            grid,
            cpu_f64: "cpu-f64-rustfft-ifrk4-landauer-fused",
            webgpu_f32: "webgpu-f32-wgsl-ifrk4-landauer-fused",
            e8: "e8-double-single-spectral_step-landauer-fused",
            verifier: "interval-cert-1ulp-f64 (f32 walk for webgpu arm)",
            cite: "solver/examples/ns_kernels_bench.rs:core_step/e8_step",
        })
    } else {
        None
    }
}

/// Winner table over representative bench grids (any even grid >= 4 is admitted).
pub fn winner_table() -> Vec<SpectralWinner> {
    [8usize, 16, 32, 64, 128, 256]
        .iter()
        .filter_map(|&g| spectral_winner(g))
        .collect()
}

/// JSON rendering of [`winner_table`] for pipeline ingestion.
pub fn winner_table_json() -> String {
    let mut s = String::from("{\"schema\":\"navier.spectral.winners/1\",\"rows\":[");
    for (i, w) in winner_table().iter().enumerate() {
        if i > 0 {
            s.push(',');
        }
        s.push_str(&format!(
            "{{\"grid\":{},\"cpu_f64\":\"{}\",\"webgpu_f32\":\"{}\",\"e8\":\"{}\",\"verifier\":\"{}\",\"cite\":\"{}\"}}",
            w.grid, w.cpu_f64, w.webgpu_f32, w.e8, w.verifier, w.cite
        ));
    }
    s.push_str("]}");
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn winner_table_covers_uncapped_even_grids() {
        let table = winner_table();
        assert_eq!(table.len(), 6);
        for g in [4usize, 8, 12, 16, 32, 64, 128, 256, 512] {
            assert!(spectral_winner(g).is_some(), "grid {g}");
        }
        assert!(spectral_winner(2).is_none());
        assert!(spectral_winner(13).is_none());
    }

    #[test]
    fn winner_table_renders() {
        let json = winner_table_json();
        assert!(json.starts_with("{\"schema\":\"navier.spectral.winners/1\""));
        assert!(json.contains("\"grid\":32"));
        assert!(json.contains("interval-cert-1ulp"));
    }
}
