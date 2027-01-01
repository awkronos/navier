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
        let tx = t[0];
        let ty = t[1];
        let mut pot = 0.0;
        let mut gx = 0.0;
        let mut gy = 0.0;
        for (j, s) in sources.iter().enumerate() {
            if j as i64 == excl {
                continue;
            }
            let dx = tx - s[0];
            let dy = ty - s[1];
            let r2 = dx * dx + dy * dy;
            if r2 == 0.0 {
                return Err("coincident source/target".into());
            }
            let q = charges[j];
            let q_inv_r2 = q / r2;
            pot += 0.5 * q * r2.ln();
            gx += q_inv_r2 * dx;
            gy += q_inv_r2 * dy;
            pairs += 1;
        }
        potentials[i] = pot;
        gradients[i] = [gx, gy];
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

const MAX_ORDER: usize = 40;

fn p2m_into(
    src_z: &[Complex64],
    charges: &[f64],
    indices: &[usize],
    center: Complex64,
    order: usize,
    out: &mut [Complex64],
) {
    let mut qsum = 0.0f64;
    for &j in indices {
        qsum += charges[j];
    }
    out[0] = Complex64::new(qsum, 0.0);
    for m in &mut out[1..=order] {
        *m = Complex64::new(0.0, 0.0);
    }
    for &j in indices {
        let dz = src_z[j] - center;
        let mut p = dz * charges[j];
        out[1] -= p;
        for k in 2..=order {
            p *= dz;
            out[k] -= p / (k as f64);
        }
    }
}

/// Exact Greengard-Rokhlin M2M shift: child multipole at `child_c` into parent at `parent_c`.
/// `z0 = child_c - parent_c`.
fn m2m_add(
    child: &[Complex64],
    z0: Complex64,
    order: usize,
    binom: &[Vec<f64>],
    parent: &mut [Complex64],
) {
    let q = child[0];
    parent[0] += q;
    let mut zpow = [Complex64::new(1.0, 0.0); MAX_ORDER + 1];
    for k in 1..=order {
        zpow[k] = zpow[k - 1] * z0;
    }
    for k in 1..=order {
        let mut acc = -q * zpow[k] / (k as f64);
        let brow = &binom[k - 1];
        for j in 1..=k {
            acc += child[j] * (brow[j - 1] * zpow[k - j]);
        }
        parent[k] += acc;
    }
}

/// Zero-alloc stack-array M2L accumulation: adds converted `moments` into `local[0..=order]`.
/// `disp = target_center - source_center`.
#[inline]
fn m2l_add(
    moments: &[Complex64],
    disp: Complex64,
    order: usize,
    sign_binom: &[f64],
    neg_sign_over_n: &[f64],
    local: &mut [Complex64],
) {
    let q = moments[0];
    let norm2 = disp.re * disp.re + disp.im * disp.im;
    let inv_d = Complex64::new(disp.re / norm2, -disp.im / norm2);
    let mut inv_pow = [Complex64::new(0.0, 0.0); MAX_ORDER];
    let mut scaled = [Complex64::new(0.0, 0.0); MAX_ORDER];
    let mut p = inv_d;
    let mut sum_scaled = Complex64::new(0.0, 0.0);
    for k in 0..order {
        inv_pow[k] = p;
        let sc = moments[k + 1] * p;
        scaled[k] = sc;
        sum_scaled += sc;
        p *= inv_d;
    }
    // Only local[0].re contributes to potentials (gradients do not read local[0]),
    // so 0.5 * norm2.ln() avoids atan2/hypot completely with identical real part.
    local[0].re += q.re * 0.5 * norm2.ln() + sum_scaled.re;
    local[0].im += sum_scaled.im;
    for n in 1..=order {
        let mut s = Complex64::new(q.re * neg_sign_over_n[n], 0.0);
        let row = &sign_binom[n * order..(n + 1) * order];
        for k in 0..order {
            let c = row[k];
            s.re += c * scaled[k].re;
            s.im += c * scaled[k].im;
        }
        local[n] += inv_pow[n - 1] * s;
    }
}

/// Exact Greengard-Rokhlin L2L shift: parent local at `parent_c` into child at `child_c`.
/// `z0 = child_c - parent_c`.
fn l2l_add(
    parent: &[Complex64],
    z0: Complex64,
    order: usize,
    binom: &[Vec<f64>],
    child: &mut [Complex64],
) {
    let mut zpow = [Complex64::new(1.0, 0.0); MAX_ORDER + 1];
    for k in 1..=order {
        zpow[k] = zpow[k - 1] * z0;
    }
    for n in 0..=order {
        let mut acc = Complex64::new(0.0, 0.0);
        for m in n..=order {
            acc += parent[m] * (binom[m][n] * zpow[m - n]);
        }
        child[n] += acc;
    }
}

/// Multilevel uniform-quadtree Laplace FMM (P2M -> M2M -> M2L -> L2L -> L2P).
/// `order` in 1..=40, `depth` in 1..=8 (use [`auto_depth`] for depth).
/// Geometry is normalized to O(1) internally with log-width correction.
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
    let inv_width = 1.0 / width;
    let src_xy: Vec<[f64; 2]> = sources
        .iter()
        .map(|p| [(p[0] - lower[0]) * inv_width, (p[1] - lower[1]) * inv_width])
        .collect();
    let tgt_xy: Vec<[f64; 2]> = targets
        .iter()
        .map(|p| [(p[0] - lower[0]) * inv_width, (p[1] - lower[1]) * inv_width])
        .collect();
    let src_z: Vec<Complex64> = src_xy.iter().map(|p| Complex64::new(p[0], p[1])).collect();
    let tgt_z: Vec<Complex64> = tgt_xy.iter().map(|p| Complex64::new(p[0], p[1])).collect();

    let stride = order + 1;
    let leaf_grid = 1usize << depth;
    let leaf_cells = leaf_grid * leaf_grid;

    // Bin sources and targets into flat dense leaf lists (zero HashMap in hot loops).
    let mut src_buckets: Vec<Vec<usize>> = vec![Vec::new(); leaf_cells];
    for (j, xy) in src_xy.iter().enumerate() {
        let cx = ((xy[0] * leaf_grid as f64) as usize).min(leaf_grid - 1);
        let cy = ((xy[1] * leaf_grid as f64) as usize).min(leaf_grid - 1);
        src_buckets[cx * leaf_grid + cy].push(j);
    }
    let mut tgt_buckets: Vec<Vec<usize>> = vec![Vec::new(); leaf_cells];
    for (i, xy) in tgt_xy.iter().enumerate() {
        let cx = ((xy[0] * leaf_grid as f64) as usize).min(leaf_grid - 1);
        let cy = ((xy[1] * leaf_grid as f64) as usize).min(leaf_grid - 1);
        tgt_buckets[cx * leaf_grid + cy].push(i);
    }

    let binom = binom_table(2 * order);
    // Pre-flattened signed binomial table for M2L.
    let mut sign_binom = vec![0.0f64; (order + 1) * order];
    let mut neg_sign_over_n = vec![0.0f64; order + 1];
    for n in 1..=order {
        let sign = if n % 2 == 1 { -1.0f64 } else { 1.0f64 };
        neg_sign_over_n[n] = -sign / (n as f64);
        for k in 1..=order {
            sign_binom[n * order + (k - 1)] = sign * binom[k + n - 1][n];
        }
    }

    let min_level = depth.min(2);
    // Per-level dense grids (levels 0..=depth; only min_level..=depth populated).
    let mut lvl_src_cnt: Vec<Vec<usize>> = vec![Vec::new(); depth + 1];
    let mut lvl_tgt_cnt: Vec<Vec<usize>> = vec![Vec::new(); depth + 1];
    let mut lvl_moments: Vec<Vec<Complex64>> = vec![Vec::new(); depth + 1];
    let mut lvl_locals: Vec<Vec<Complex64>> = vec![Vec::new(); depth + 1];

    // Leaf P2M.
    let mut leaf_sc = vec![0usize; leaf_cells];
    let mut leaf_tc = vec![0usize; leaf_cells];
    let mut leaf_mom = vec![Complex64::new(0.0, 0.0); leaf_cells * stride];
    let inv_leaf_g = 1.0 / (leaf_grid as f64);
    for cx in 0..leaf_grid {
        for cy in 0..leaf_grid {
            let idx = cx * leaf_grid + cy;
            leaf_tc[idx] = tgt_buckets[idx].len();
            let s = &src_buckets[idx];
            if !s.is_empty() {
                leaf_sc[idx] = s.len();
                let ctr = Complex64::new((cx as f64 + 0.5) * inv_leaf_g, (cy as f64 + 0.5) * inv_leaf_g);
                p2m_into(
                    &src_z,
                    charges,
                    s,
                    ctr,
                    order,
                    &mut leaf_mom[idx * stride..(idx + 1) * stride],
                );
            }
        }
    }
    lvl_src_cnt[depth] = leaf_sc;
    lvl_tgt_cnt[depth] = leaf_tc;
    lvl_moments[depth] = leaf_mom;
    lvl_locals[depth] = vec![Complex64::new(0.0, 0.0); leaf_cells * stride];

    // Upward pass: M2M from depth-1 down to min_level.
    for l in (min_level..depth).rev() {
        let g = 1usize << l;
        let cg = g << 1;
        let cells = g * g;
        let inv_g = 1.0 / (g as f64);
        let inv_cg = 1.0 / (cg as f64);
        let mut sc = vec![0usize; cells];
        let mut tc = vec![0usize; cells];
        let mut mom = vec![Complex64::new(0.0, 0.0); cells * stride];
        let child_sc = &lvl_src_cnt[l + 1];
        let child_tc = &lvl_tgt_cnt[l + 1];
        let child_mom = &lvl_moments[l + 1];
        for px in 0..g {
            let pcx = (px as f64 + 0.5) * inv_g;
            for py in 0..g {
                let pcy = (py as f64 + 0.5) * inv_g;
                let pidx = px * g + py;
                let pslice = &mut mom[pidx * stride..(pidx + 1) * stride];
                let mut p_sc = 0usize;
                let mut p_tc = 0usize;
                for ox in 0..2usize {
                    let cx = (px << 1) + ox;
                    let ccx = (cx as f64 + 0.5) * inv_cg;
                    for oy in 0..2usize {
                        let cy = (py << 1) + oy;
                        let cidx = cx * cg + cy;
                        p_tc += child_tc[cidx];
                        let csc = child_sc[cidx];
                        if csc > 0 {
                            p_sc += csc;
                            let ccy = (cy as f64 + 0.5) * inv_cg;
                            let z0 = Complex64::new(ccx - pcx, ccy - pcy);
                            m2m_add(
                                &child_mom[cidx * stride..(cidx + 1) * stride],
                                z0,
                                order,
                                &binom,
                                pslice,
                            );
                        }
                    }
                }
                sc[pidx] = p_sc;
                tc[pidx] = p_tc;
            }
        }
        lvl_src_cnt[l] = sc;
        lvl_tgt_cnt[l] = tc;
        lvl_moments[l] = mom;
        lvl_locals[l] = vec![Complex64::new(0.0, 0.0); cells * stride];
    }

    // Downward pass: M2L on the Chebyshev > 2 interaction list at each level, then L2L.
    let mut farfield_pairs = 0usize;
    for l in min_level..=depth {
        let g = 1usize << l;
        let inv_g = 1.0 / (g as f64);
        let sc = &lvl_src_cnt[l];
        let tc = &lvl_tgt_cnt[l];
        let mom = &lvl_moments[l];
        let loc = &mut lvl_locals[l];
        for tx in 0..g {
            for ty in 0..g {
                let tidx = tx * g + ty;
                let tcnt = tc[tidx];
                if tcnt == 0 {
                    continue;
                }
                let tloc = &mut loc[tidx * stride..(tidx + 1) * stride];
                // Interaction-list bounding box: parents within Chebyshev <= 2.
                let (sx_lo, sx_hi, sy_lo, sy_hi) = if l == min_level {
                    (0usize, g - 1, 0usize, g - 1)
                } else {
                    let ptx = tx >> 1;
                    let pty = ty >> 1;
                    let pg = g >> 1;
                    let px_lo = ptx.saturating_sub(2);
                    let px_hi = (ptx + 2).min(pg - 1);
                    let py_lo = pty.saturating_sub(2);
                    let py_hi = (pty + 2).min(pg - 1);
                    (px_lo << 1, (px_hi << 1) + 1, py_lo << 1, (py_hi << 1) + 1)
                };
                for sx in sx_lo..=sx_hi {
                    let dx_abs = tx.abs_diff(sx);
                    let dx = (tx as f64 - sx as f64) * inv_g;
                    let srow = sx * g;
                    for sy in sy_lo..=sy_hi {
                        if dx_abs <= 2 && ty.abs_diff(sy) <= 2 {
                            continue;
                        }
                        let sidx = srow + sy;
                        let scnt = sc[sidx];
                        if scnt == 0 {
                            continue;
                        }
                        let disp = Complex64::new(dx, (ty as f64 - sy as f64) * inv_g);
                        m2l_add(
                            &mom[sidx * stride..(sidx + 1) * stride],
                            disp,
                            order,
                            &sign_binom,
                            &neg_sign_over_n,
                            tloc,
                        );
                        farfield_pairs += tcnt * scnt;
                    }
                }
            }
        }
        // L2L shift down to level l + 1.
        if l < depth {
            let cg = g << 1;
            let inv_cg = 1.0 / (cg as f64);
            let (left, right) = lvl_locals.split_at_mut(l + 1);
            let parent_loc = &left[l];
            let child_loc = &mut right[0];
            let child_tc = &lvl_tgt_cnt[l + 1];
            let parent_tc = &lvl_tgt_cnt[l];
            for px in 0..g {
                let pcx = (px as f64 + 0.5) * inv_g;
                for py in 0..g {
                    let pidx = px * g + py;
                    if parent_tc[pidx] == 0 {
                        continue;
                    }
                    let pcy = (py as f64 + 0.5) * inv_g;
                    let pslice = &parent_loc[pidx * stride..(pidx + 1) * stride];
                    for ox in 0..2usize {
                        let cx = (px << 1) + ox;
                        let ccx = (cx as f64 + 0.5) * inv_cg;
                        for oy in 0..2usize {
                            let cy = (py << 1) + oy;
                            let cidx = cx * cg + cy;
                            if child_tc[cidx] == 0 {
                                continue;
                            }
                            let ccy = (cy as f64 + 0.5) * inv_cg;
                            let z0 = Complex64::new(ccx - pcx, ccy - pcy);
                            l2l_add(
                                pslice,
                                z0,
                                order,
                                &binom,
                                &mut child_loc[cidx * stride..(cidx + 1) * stride],
                            );
                        }
                    }
                }
            }
        }
    }

    // Leaf evaluation: L2P far field + direct Chebyshev <= 2 near field.
    let mut potentials = vec![0.0; targets.len()];
    let mut gradients = vec![[0.0; 2]; targets.len()];
    let mut nearfield_pairs = 0usize;
    let leaf_locals = &lvl_locals[depth];
    let mut sidx_buf: Vec<usize> = Vec::with_capacity(256);

    for tx in 0..leaf_grid {
        let nx_lo = tx.saturating_sub(2);
        let nx_hi = (tx + 2).min(leaf_grid - 1);
        for ty in 0..leaf_grid {
            let tidx = tx * leaf_grid + ty;
            let tidxs = &tgt_buckets[tidx];
            if tidxs.is_empty() {
                continue;
            }
            let ctr = Complex64::new((tx as f64 + 0.5) * inv_leaf_g, (ty as f64 + 0.5) * inv_leaf_g);
            let local = &leaf_locals[tidx * stride..(tidx + 1) * stride];
            // L2P far contribution.
            for &i in tidxs {
                let w = tgt_z[i] - ctr;
                let mut val = local[order];
                let mut der = Complex64::new(0.0, 0.0);
                for n in (0..order).rev() {
                    der = der * w + val;
                    val = val * w + local[n];
                }
                potentials[i] += val.re;
                gradients[i][0] += der.re * inv_width;
                gradients[i][1] += -der.im * inv_width;
            }
            // Near field: direct pairs from Chebyshev <= 2 leaves.
            sidx_buf.clear();
            let ny_lo = ty.saturating_sub(2);
            let ny_hi = (ty + 2).min(leaf_grid - 1);
            for nx in nx_lo..=nx_hi {
                let row = nx * leaf_grid;
                for ny in ny_lo..=ny_hi {
                    sidx_buf.extend_from_slice(&src_buckets[row + ny]);
                }
            }
            for &i in tidxs {
                let excl = self_indices.map(|s| s[i]).unwrap_or(-1);
                let x = tgt_xy[i][0];
                let y = tgt_xy[i][1];
                let mut pot = 0.0;
                let mut gx = 0.0;
                let mut gy = 0.0;
                for &j in &sidx_buf {
                    if j as i64 == excl {
                        continue;
                    }
                    let dx = x - src_xy[j][0];
                    let dy = y - src_xy[j][1];
                    let r2 = dx * dx + dy * dy;
                    if r2 == 0.0 {
                        return Err("coincident source/target".into());
                    }
                    let q = charges[j];
                    let q_inv_r2 = q / r2;
                    pot += 0.5 * q * r2.ln();
                    gx += q_inv_r2 * dx;
                    gy += q_inv_r2 * dy;
                    nearfield_pairs += 1;
                }
                potentials[i] += pot;
                gradients[i][0] += gx * inv_width;
                gradients[i][1] += gy * inv_width;
            }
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

/// Forward (unnormalized) 2D FFT of an `n x n` plane using reusable scratch.
fn forward_fft_2d(plane: &mut [Complex64], n: usize, line: &mut [Complex64]) {
    let fft = fft_forward_plan(n);
    for row in plane.chunks_exact_mut(n) {
        fft.process(row);
    }
    for j in 0..n {
        for i in 0..n {
            line[i] = plane[i * n + j];
        }
        fft.process(line);
        for i in 0..n {
            plane[i * n + j] = line[i];
        }
    }
}

/// Evaluate the particle forcing field on the Navier ratchet mesh
/// (`n`^3 grid points in `[0,2pi)^3`, FMM applied to the `n^2` unique
/// `(x,y)` columns, replicated over `z`) and return its spectral hat
/// (`3*n^3` complex values), ready for `step_with_forcing`.
///
/// Since the forcing field is independent of `z`, its unnormalized 3D
/// forward DFT is nonzero ONLY on the `k_z = 0` plane, where it equals
/// `n * FFT_2D(g)`. Computing the 2D FFT directly eliminates `(n-1)`
/// redundant planes of 3D FFT work while staying mathematically identical.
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
        let x = tau * i as f64 / n as f64;
        for j in 0..n {
            uniq.push([x, tau * j as f64 / n as f64]);
        }
    }
    let eval = if use_fmm {
        laplace_fmm(sources, charges, &uniq, order, depth, None)?
    } else {
        direct_laplace(sources, charges, &uniq, None)?
    };
    let mut hat = vec![Complex64::new(0.0, 0.0); 3 * len];
    let mut plane = vec![Complex64::new(0.0, 0.0); n * n];
    let mut line = vec![Complex64::new(0.0, 0.0); n];
    let scale_z = n as f64;
    for component in 0..2 {
        for idx in 0..n * n {
            plane[idx] = Complex64::new(eval.gradients[idx][component], 0.0);
        }
        forward_fft_2d(&mut plane, n, &mut line);
        let base = component * len;
        for ij in 0..n * n {
            hat[base + ij * n] = plane[ij] * scale_z;
        }
    }
    Ok(hat)
}
