//! Two-dimensional Laplace FMM for real charges (NEDO-FMM-NAVIER-1212).
//!
//! Rust port of the landed kagami leaf `kagami.core.numerics.fmm`
//! (seat NEDO-FMM-1211S, commit ffee9e20585): potential `Re F(z)` with
//! `F(z)=sum q_j log(z-z_j)`, gradient `(Re F', -Im F')`. Complex
//! multipole/local expansions (P2M/M2L/L2P) over a uniform quadtree;
//! neighboring (Chebyshev <= 2) leaves are direct, well-separated leaves
//! go through M2L. This is the forcing-evaluation consumer for the
//! Navier spectral solver: [`mesh_forcing_spectral`] evaluates the FMM
//! gradient field on the solver's physical mesh and returns its forward
//! FFT, ready for [`crate::SpectralSolver::step_with_forcing`].
//!
//! No universal accuracy/speed bound is asserted; callers measure the
//! residual against [`direct_laplace`] (the independent pair-sum oracle).

use num_complex::Complex64;
use rustfft::{Fft, FftPlanner};
use std::sync::Arc;

#[derive(Clone, Debug)]
pub struct FmmResult {
    pub potentials: Vec<f64>,
    /// Per-target `(dphi/dx, dphi/dy)`.
    pub gradients: Vec<[f64; 2]>,
    pub nearfield_pairs: usize,
    pub farfield_pairs: usize,
}

fn binom_table(max_n: usize) -> Vec<Vec<f64>> {
    let mut table = vec![vec![0.0f64; max_n + 1]; max_n + 1];
    for n in 0..=max_n {
        table[n][0] = 1.0;
        table[n][n] = 1.0;
        for k in 1..n {
            table[n][k] = table[n - 1][k - 1] + table[n - 1][k];
        }
    }
    table
}

fn validate_inputs(
    sources: &[[f64; 2]],
    charges: &[f64],
    targets: &[[f64; 2]],
    self_indices: Option<&[i64]>,
) -> Result<(), String> {
    if charges.len() != sources.len() {
        return Err("charges must match sources".into());
    }
    if !sources.iter().chain(targets.iter()).all(|p| p.iter().all(|v| v.is_finite()))
        || !charges.iter().all(|v| v.is_finite())
    {
        return Err("sources/targets/charges must be finite".into());
    }
    if let Some(si) = self_indices {
        if si.len() != targets.len() {
            return Err("self_indices must match targets".into());
        }
        if si.iter().any(|&s| s < -1 || s >= sources.len() as i64) {
            return Err("self_indices entries must be -1 or valid source indices".into());
        }
    }
    Ok(())
}

fn coincident_check(
    sources: &[[f64; 2]],
    targets: &[[f64; 2]],
    self_indices: Option<&[i64]>,
) -> Result<(), String> {
    // Reject exact coincidences unless that source is the target's self index.
    use std::collections::HashMap;
    let mut by_point: HashMap<(u64, u64), Vec<usize>> = HashMap::new();
    for (j, s) in sources.iter().enumerate() {
        by_point.entry((s[0].to_bits(), s[1].to_bits())).or_default().push(j);
    }
    for (i, t) in targets.iter().enumerate() {
        let excl = self_indices.map(|s| s[i]).unwrap_or(-1);
        if let Some(js) = by_point.get(&(t[0].to_bits(), t[1].to_bits())) {
            if js.iter().any(|&j| j as i64 != excl) {
                return Err("coincident source/target without self-index exclusion".into());
            }
        }
    }
    Ok(())
}

/// Independent serial pair-sum oracle; kernel `q log r`, gradient `q d / r^2`.
pub fn direct_laplace(
    sources: &[[f64; 2]],
    charges: &[f64],
    targets: &[[f64; 2]],
    self_indices: Option<&[i64]>,
) -> Result<FmmResult, String> {
    validate_inputs(sources, charges, targets, self_indices)?;
    coincident_check(sources, targets, self_indices)?;
    let mut potentials = vec![0.0; targets.len()];
    let mut gradients = vec![[0.0; 2]; targets.len()];
    let mut pairs = 0usize;
    for (i, t) in targets.iter().enumerate() {
        let excl = self_indices.map(|s| s[i]).unwrap_or(-1);
        let mut pot = 0.0;
        let mut grad = [0.0; 2];
        for (j, s) in sources.iter().enumerate() {
            if j as i64 == excl {
                continue;
            }
            let d = [t[0] - s[0], t[1] - s[1]];
            let dist = d[0].hypot(d[1]);
            if dist == 0.0 {
                return Err("coincident source/target".into());
            }
            pot += charges[j] * dist.ln();
            grad[0] += charges[j] * d[0] / (dist * dist);
            grad[1] += charges[j] * d[1] / (dist * dist);
            pairs += 1;
        }
        potentials[i] = pot;
        gradients[i] = grad;
    }
    Ok(FmmResult { potentials, gradients, nearfield_pairs: pairs, farfield_pairs: 0 })
}

/// Depth giving ~8 sources per leaf box.
pub fn auto_depth(n: usize) -> usize {
    let leaves = (n / 8).max(1);
    let side = (leaves as f64).sqrt().ceil() as usize;
    let depth = side.next_power_of_two().trailing_zeros() as usize;
    depth.clamp(3, 7)
}

fn p2m(sources_z: &[Complex64], charges: &[f64], center: Complex64, order: usize) -> Vec<Complex64> {
    let mut m = vec![Complex64::new(0.0, 0.0); order + 1];
    m[0] = Complex64::new(charges.iter().sum(), 0.0);
    let mut wq: Vec<Complex64> = sources_z
        .iter()
        .zip(charges)
        .map(|(z, q)| (z - center) * q)
        .collect();
    if !wq.is_empty() {
        m[1] = -wq.iter().sum::<Complex64>();
        for k in 2..=order {
            for (idx, w) in wq.iter_mut().enumerate() {
                *w *= sources_z[idx] - center;
            }
            m[k] = -wq.iter().sum::<Complex64>() / k as f64;
        }
    }
    m
}

// Order is already validated 1..=40 at the public entry point.
const MAX_ORDER: usize = 40;
const TRANSLATION_CACHE_BYTES: usize = 16 * 1024 * 1024;

struct Translation {
    log_disp: Complex64,
    inv_pow: [Complex64; MAX_ORDER],
}

impl Translation {
    fn new(disp: Complex64, order: usize) -> Self {
        let inv_d = 1.0 / disp;
        let mut inv_pow = [Complex64::new(0.0, 0.0); MAX_ORDER];
        let mut p = inv_d;
        for power in &mut inv_pow[..order] {
            *power = p;
            p *= inv_d;
        }
        Self { log_disp: disp.ln(), inv_pow }
    }
}

// Uniform leaves have exactly dyadic centers; integer displacement differences
// therefore identify identical floating-point translations. Cache only when
// the dense table fits the memory budget; uncached work is always supported.
struct TranslationCache {
    side: usize,
    grid: usize,
    entries: Vec<Option<Translation>>,
}

impl TranslationCache {
    fn new(grid: usize, occupied_pairs: usize) -> Self {
        let side = 2 * grid - 1;
        let count = side * side;
        let entries = if count <= occupied_pairs
            && count * std::mem::size_of::<Option<Translation>>() <= TRANSLATION_CACHE_BYTES
        {
            (0..count).map(|_| None).collect()
        } else {
            Vec::new()
        };
        Self { side, grid, entries }
    }

    fn get(
        &mut self,
        target: &(usize, usize),
        source: &(usize, usize),
        disp: Complex64,
        order: usize,
    ) -> Option<&Translation> {
        if self.entries.is_empty() {
            return None;
        }
        let dx = target.0 + self.grid - 1 - source.0;
        let dy = target.1 + self.grid - 1 - source.1;
        Some(self.entries[dx * self.side + dy].get_or_insert_with(|| Translation::new(disp, order)))
    }
}

fn accumulate_m2l(
    local: &mut [Complex64],
    moments: &[Complex64],
    trans: &Translation,
    binom: &[Vec<f64>],
    scaled: &mut [Complex64],
) {
    let order = moments.len() - 1;
    let q = moments[0];
    debug_assert_eq!(scaled.len(), order);
    for k in 0..order {
        scaled[k] = moments[k + 1] * trans.inv_pow[k];
    }
    // Same operations and summation order as the original per-pair conversion,
    // without allocating powers, scaled moments or a temporary local vector.
    local[0] += q * trans.log_disp + scaled[..order].iter().sum::<Complex64>();
    for n in 1..=order {
        let sign = if n % 2 == 1 { -1.0f64 } else { 1.0f64 };
        let mut s = q * (-sign / n as f64);
        for k in 1..=order {
            s += sign * binom[k + n - 1][n] * scaled[k - 1];
        }
        local[n] += trans.inv_pow[n - 1] * s;
    }
}

/// Occupied uniform-quadtree Laplace FMM. `order` in 1..=40, `depth` in 1..=8
/// (use [`auto_depth`] for depth). Geometry is normalized to O(1) internally
/// exactly as the kagami leaf does (log-width correction included).
pub fn laplace_fmm(
    sources: &[[f64; 2]],
    charges: &[f64],
    targets: &[[f64; 2]],
    order: usize,
    depth: usize,
    self_indices: Option<&[i64]>,
) -> Result<FmmResult, String> {
    validate_inputs(sources, charges, targets, self_indices)?;
    if !(1..=MAX_ORDER).contains(&order) {
        return Err("order must be in 1..=40".into());
    }
    if !(1..=8).contains(&depth) {
        return Err("depth must be in 1..=8".into());
    }
    coincident_check(sources, targets, self_indices)?;
    if sources.is_empty() || targets.is_empty() {
        return Ok(FmmResult {
            potentials: vec![0.0; targets.len()],
            gradients: vec![[0.0; 2]; targets.len()],
            nearfield_pairs: 0,
            farfield_pairs: 0,
        });
    }
    let mut lower = [f64::INFINITY; 2];
    let mut upper = [f64::NEG_INFINITY; 2];
    for p in sources.iter().chain(targets.iter()) {
        for a in 0..2 {
            lower[a] = lower[a].min(p[a]);
            upper[a] = upper[a].max(p[a]);
        }
    }
    let span = (upper[0] - lower[0]).max(upper[1] - lower[1]);
    let width = (span * (1.0 + 1e-12)).max(1e-12);
    let scale = |p: &[f64; 2]| [(p[0] - lower[0]) / width, (p[1] - lower[1]) / width];
    let src_xy: Vec<[f64; 2]> = sources.iter().map(scale).collect();
    let tgt_xy: Vec<[f64; 2]> = targets.iter().map(scale).collect();
    let src_z: Vec<Complex64> = src_xy.iter().map(|p| Complex64::new(p[0], p[1])).collect();
    let tgt_z: Vec<Complex64> = tgt_xy.iter().map(|p| Complex64::new(p[0], p[1])).collect();

    let grid = 1usize << depth;
    let leaf_of = |xy: &[f64; 2]| -> (usize, usize) {
        let cx = ((xy[0] * grid as f64) as usize).min(grid - 1);
        let cy = ((xy[1] * grid as f64) as usize).min(grid - 1);
        (cx, cy)
    };
    use std::collections::HashMap;
    let mut src_leaves: HashMap<(usize, usize), Vec<usize>> = HashMap::new();
    for (j, xy) in src_xy.iter().enumerate() {
        src_leaves.entry(leaf_of(xy)).or_default().push(j);
    }
    let mut tgt_leaves: HashMap<(usize, usize), Vec<usize>> = HashMap::new();
    for (i, xy) in tgt_xy.iter().enumerate() {
        tgt_leaves.entry(leaf_of(xy)).or_default().push(i);
    }
    let center = |c: &(usize, usize)| {
        Complex64::new((c.0 as f64 + 0.5) / grid as f64, (c.1 as f64 + 0.5) / grid as f64)
    };
    let moments: HashMap<(usize, usize), (Vec<Complex64>, Complex64, usize)> = src_leaves
        .iter()
        .map(|(c, idxs)| {
            let zs: Vec<Complex64> = idxs.iter().map(|&j| src_z[j]).collect();
            let qs: Vec<f64> = idxs.iter().map(|&j| charges[j]).collect();
            let sc = center(c);
            (*c, (p2m(&zs, &qs, sc, order), sc, idxs.len()))
        })
        .collect();

    let binom = binom_table(2 * order);
    let mut potentials = vec![0.0; targets.len()];
    let mut gradients = vec![[0.0; 2]; targets.len()];
    let mut nearfield_pairs = 0usize;
    let mut farfield_pairs = 0usize;
    let mut translations = TranslationCache::new(grid, moments.len().saturating_mul(tgt_leaves.len()));
    let mut scaled = vec![Complex64::new(0.0, 0.0); order];

    for (tc, tidxs) in &tgt_leaves {
        let target_center = center(tc);
        // Far field: M2L from every non-neighboring source leaf.
        let mut local = vec![Complex64::new(0.0, 0.0); order + 1];
        for (sc, (mom, source_center, n_sources)) in &moments {
            let cheb = tc.0.abs_diff(sc.0).max(tc.1.abs_diff(sc.1));
            if cheb <= 2 {
                continue;
            }
            let disp = target_center - source_center;
            if let Some(trans) = translations.get(tc, sc, disp, order) {
                accumulate_m2l(&mut local, mom, trans, &binom, &mut scaled);
            } else {
                accumulate_m2l(&mut local, mom, &Translation::new(disp, order), &binom, &mut scaled);
            }
            farfield_pairs += tidxs.len() * n_sources;
        }
        // L2P far contribution.
        for &i in tidxs {
            let w = tgt_z[i] - target_center;
            let mut val = local[order];
            let mut der = Complex64::new(0.0, 0.0);
            for n in (0..order).rev() {
                der = der * w + val;
                val = val * w + local[n];
            }
            potentials[i] += val.re;
            gradients[i][0] += der.re / width;
            gradients[i][1] += -der.im / width;
        }
        // Near field: direct pairs from Chebyshev <= 2 leaves.
        let mut sidx: Vec<usize> = Vec::new();
        for dx in 0..=4usize {
            for dy in 0..=4usize {
                let nx = tc.0 as i64 + dx as i64 - 2;
                let ny = tc.1 as i64 + dy as i64 - 2;
                if nx < 0 || ny < 0 || nx >= grid as i64 || ny >= grid as i64 {
                    continue;
                }
                if let Some(v) = src_leaves.get(&(nx as usize, ny as usize)) {
                    sidx.extend_from_slice(v);
                }
            }
        }
        for &i in tidxs {
            let excl = self_indices.map(|s| s[i]).unwrap_or(-1);
            let mut pot = 0.0;
            let mut grad = [0.0; 2];
            for &j in &sidx {
                if j as i64 == excl {
                    continue;
                }
                let d = [tgt_xy[i][0] - src_xy[j][0], tgt_xy[i][1] - src_xy[j][1]];
                let dist = d[0].hypot(d[1]);
                if dist == 0.0 {
                    return Err("coincident source/target".into());
                }
                pot += charges[j] * dist.ln();
                grad[0] += charges[j] * d[0] / (dist * dist);
                grad[1] += charges[j] * d[1] / (dist * dist);
                nearfield_pairs += 1;
            }
            potentials[i] += pot;
            gradients[i][0] += grad[0] / width;
            gradients[i][1] += grad[1] / width;
        }
    }
    // Log-width correction: sum q log(r) = sum q log(r_scaled) + Q log(width),
    // with the excluded self charge removed, as in the kagami leaf.
    let total: f64 = charges.iter().sum();
    let log_w = width.ln();
    for i in 0..targets.len() {
        let excl_q = match self_indices.map(|s| s[i]) {
            Some(s) if s >= 0 => charges[s as usize],
            _ => 0.0,
        };
        potentials[i] += (total - excl_q) * log_w;
    }
    if !potentials.iter().all(|v| v.is_finite()) || !gradients.iter().all(|g| g.iter().all(|v| v.is_finite())) {
        return Err("non-finite FMM arithmetic; rescale coordinates/charges".into());
    }
    Ok(FmmResult { potentials, gradients, nearfield_pairs, farfield_pairs })
}

/// Process-wide forward-plan cache: plan construction cost is hoisted
/// out of the per-call path (same medicine as reality-fft's plan-backed
/// dispatch, `crates/reality-fft/src/plan.rs`, which measured plan
/// rebuild at 30-44% of one transform at these sizes). Plans are
/// content-identical per length, so sharing is byte-safe.
fn fft_forward_plan(n: usize) -> Arc<dyn Fft<f64>> {
    use std::collections::HashMap;
    use std::sync::{Mutex, OnceLock};
    static PLANS: OnceLock<Mutex<HashMap<usize, Arc<dyn Fft<f64>>>>> =
        OnceLock::new();
    let plans = PLANS.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(plan) = plans.lock().unwrap_or_else(|e| e.into_inner()).get(&n) {
        return Arc::clone(plan);
    }
    let mut planner = FftPlanner::<f64>::new();
    let plan = planner.plan_fft_forward(n);
    plans
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(n, Arc::clone(&plan));
    plan
}

/// Forward (unnormalized) 3D FFT of a real field, matching the solver's
/// `transform_scalar` convention (rustfft forward, no scaling on forward).
fn forward_fft_3d(field: &mut [Complex64], n: usize) {
    let fft = fft_forward_plan(n);
    let n2 = n * n;
    // k axis (stride 1)
    for row in field.chunks_exact_mut(n) {
        fft.process(row);
    }
    // j axis (stride n)
    for i in 0..n {
        for k in 0..n {
            let mut line: Vec<Complex64> = (0..n).map(|j| field[(i * n + j) * n + k]).collect();
            fft.process(&mut line);
            for j in 0..n {
                field[(i * n + j) * n + k] = line[j];
            }
        }
    }
    // i axis (stride n^2)
    for j in 0..n {
        for k in 0..n {
            let mut line: Vec<Complex64> = (0..n).map(|i| field[(i * n + j) * n + k]).collect();
            fft.process(&mut line);
            for i in 0..n {
                field[(i * n + j) * n + k] = line[i];
            }
        }
    }
    let _ = n2;
}

/// Evaluate the particle forcing field on the Navier ratchet mesh
/// (`n`^3 grid points in `[0,2pi)^3`, FMM applied to the `n^2` unique
/// `(x,y)` columns, replicated over `z`) and return its spectral hat
/// (`3*n^3` complex values), ready for `step_with_forcing`.
///
/// `use_fmm=false` uses the direct pair-sum oracle (same code path, so the
/// FMM/direct comparison is apples-to-apples).
pub fn mesh_forcing_spectral(
    n: usize,
    sources: &[[f64; 2]],
    charges: &[f64],
    order: usize,
    depth: usize,
    use_fmm: bool,
) -> Result<Vec<Complex64>, String> {
    let len = n.checked_pow(3).ok_or("grid allocation overflow")?;
    // Unique (x,y) targets in solver index order (i,j) with q=(i*n+j)*n+k.
    let tau = std::f64::consts::TAU;
    let mut uniq: Vec<[f64; 2]> = Vec::with_capacity(n * n);
    for i in 0..n {
        for j in 0..n {
            uniq.push([tau * i as f64 / n as f64, tau * j as f64 / n as f64]);
        }
    }
    let eval = if use_fmm {
        laplace_fmm(sources, charges, &uniq, order, depth, None)?
    } else {
        direct_laplace(sources, charges, &uniq, None)?
    };
    let mut hat = vec![Complex64::new(0.0, 0.0); 3 * len];
    for component in 0..2 {
        let mut field = vec![Complex64::new(0.0, 0.0); len];
        for i in 0..n {
            for j in 0..n {
                let g = eval.gradients[i * n + j][component];
                for k in 0..n {
                    field[(i * n + j) * n + k] = Complex64::new(g, 0.0);
                }
            }
        }
        forward_fft_3d(&mut field, n);
        hat[component * len..(component + 1) * len].copy_from_slice(&field);
    }
    Ok(hat)
}

#[cfg(test)]
mod translation_tests {
    use super::*;

    // Original un-cached M2L arithmetic, including its accumulation order.
    fn reference_m2l(moments: &[Complex64], disp: Complex64, binom: &[Vec<f64>]) -> Vec<Complex64> {
        let order = moments.len() - 1;
        let q = moments[0];
        let inv_d = 1.0 / disp;
        let mut inv_pow = Vec::with_capacity(order);
        let mut p = inv_d;
        for _ in 0..order {
            inv_pow.push(p);
            p *= inv_d;
        }
        let scaled: Vec<Complex64> = (0..order).map(|k| moments[k + 1] * inv_pow[k]).collect();
        let mut local = vec![Complex64::new(0.0, 0.0); order + 1];
        local[0] = q * disp.ln() + scaled.iter().sum::<Complex64>();
        for n in 1..=order {
            let sign = if n % 2 == 1 { -1.0f64 } else { 1.0f64 };
            let mut s = q * (-sign / n as f64);
            for k in 1..=order {
                s += sign * binom[k + n - 1][n] * scaled[k - 1];
            }
            local[n] = inv_pow[n - 1] * s;
        }
        local
    }

    #[test]
    fn cached_and_uncached_m2l_match_original_arithmetic() {
        for order in [1, 8, 32, MAX_ORDER] {
            let binom = binom_table(2 * order);
            let moments: Vec<_> = (0..=order).map(|k| {
                Complex64::new((k as f64 - 2.0) * 0.01, (k as f64 + 1.0) * -0.002)
            }).collect();
            let mut cache = TranslationCache::new(16, 1024);
            let mut scaled = vec![Complex64::new(0.0, 0.0); order];
            for (source, target) in [((1, 2), (4, 6)), ((2, 3), (5, 7)),
                                    ((8, 9), (2, 6)), ((6, 6), (6, 1)),
                                    ((7, 6), (2, 6))] {
                let disp = Complex64::new(
                    (target.0 as f64 - source.0 as f64) / 16.0,
                    (target.1 as f64 - source.1 as f64) / 16.0,
                );
                let initial = vec![Complex64::new(0.25, -0.5); order + 1];
                let expected: Vec<_> = initial.iter().zip(reference_m2l(&moments, disp, &binom))
                    .map(|(a, b)| *a + b).collect();
                let mut cached = initial.clone();
                accumulate_m2l(&mut cached, &moments, cache.get(&target, &source, disp, order).unwrap(), &binom, &mut scaled);
                let mut uncached = initial;
                accumulate_m2l(&mut uncached, &moments, &Translation::new(disp, order), &binom, &mut scaled);
                for ((expected, cached), uncached) in expected.iter().zip(cached).zip(uncached) {
                    assert_eq!((expected.re.to_bits(), expected.im.to_bits()), (cached.re.to_bits(), cached.im.to_bits()));
                    assert_eq!((expected.re.to_bits(), expected.im.to_bits()), (uncached.re.to_bits(), uncached.im.to_bits()));
                }
            }
        }
        let mut uncached = TranslationCache::new(256, usize::MAX);
        assert!(uncached.get(&(3, 0), &(0, 0), Complex64::new(3.0 / 256.0, 0.0), 8).is_none());
        let mut sparse = TranslationCache::new(16, 1);
        assert!(sparse.get(&(3, 0), &(0, 0), Complex64::new(3.0 / 16.0, 0.0), 8).is_none());
    }
}
