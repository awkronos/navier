//! Unified spectral kernel, E8 twin: compiled twin + identity gate + reference.
//!
//! NEDO-NAVIER-E8. The E8 source `../e8/spectral_step.e8` is the ONE
//! integrating-factor RK4 spectral step (dealiased rotational product +
//! Leray projection over the stored convention `U(k) = N^3 u-hat(k)`) that
//! unites the CPU/WASM f64 kernel (`crate::core`, rustfft), the WebGPU f32
//! kernel (`crate::gpu`) and their WASM exports. This module binds that
//! source to Rust through the same content-addressed-cache pattern as
//! kagami's `reactor_jit` (`e8c compile -> clang -shared -> content-
//! addressed cache -> dlopen`), with an identity gate at admission: the
//! compiled kernel is run once against the pure-Rust f64 reference in
//! [`reference_spectral_step`] on a fixed canary field, and one disagreement
//! beyond tolerance refuses the compiled path for the whole process
//! (state `identity_mismatch`, permanent in-process revocation, reference
//! fallback) — never silent, never partially trusted. A compiled twin that
//! drifts *after* admission is re-canaried every `REVALID_EVERY` admitted
//! dispatches (the bounded window is deliberate, as in `reactor_jit`).
//!
//! Absence is typed: `absent:e8c:<path>` when the compiler is missing,
//! `compile_failed:<stage>:<detail>` when the build fails,
//! `abi_mismatch:<detail>` when the `spectral_step` symbol is absent,
//! `identity_mismatch:<detail>` when the canary disagrees. Any of these
//! states serves the f64 reference and says why.
//!
//! PRECISION (documented, not hidden): e8c has no `f64` (scalar types are
//! u64/i64/u32/i32/f32/bool/void; compile probe `fn probe_f64(x: f64)`
//! refuses `unknown type 'f64'`). The E8 kernel therefore computes in
//! double-single (hi+lo f32 pairs, ~48-bit mantissa) and the bridge hands it
//! the transcendentals/divisions as double-single tables (viscous factors,
//! Leray inverse, twiddles) precomputed from f64 — the same split Rust
//! already uses for `e_full`/`e_half`/`inv_k2`. Parity against the f64
//! reference is measured in `solver/tests/e8_parity.rs`, never assumed.
//!
//! WASM: all dlopen/build code is `#[cfg(not(target_arch = "wasm32"))]`; the
//! browser keeps the CPU f64 kernel (same algorithm, same convention).

#[cfg(not(target_arch = "wasm32"))]
pub mod bridge {
    use num_complex::Complex64;

    /// The pinned ABI of `spectral_step` in `../e8/spectral_step.e8`
    /// (kept in sync with the emitted `e8c` ABI; drift refuses below).
    pub const EXPECTED_ABI: &str =
        "spectral_step(inout,write,inout*7,read*4,inout,u64,u64,f32*6)->u64";
    pub const EXPECTED_ABI_PARAMS: usize = 14;
    /// One disagreement beyond `CANARY_TOL` refuses the compiled path.
    pub const CANARY_TOL: f64 = 1e-9;
    /// Re-canary window (deliberate bound, as in `reactor_jit`).
    pub const REVALID_EVERY: u64 = 1024;
    /// Source revision folded into the cache key.
    pub const SOURCE_SCHEMA: &str = "navier.e8spectral/1";

    // ---------------------------------------------------- manifest fields --
    /// Extract a `"key":<u64>` value from the flat manifest we wrote.
    fn manifest_field_u64(manifest: &str, key: &str) -> Option<u64> {
        let pat = format!("\"{}\":", key);
        let i = manifest.find(&pat)? + pat.len();
        let rest = &manifest[i..];
        let end = rest.find(|c: char| !c.is_ascii_digit())?;
        rest[..end].parse::<u64>().ok()
    }

    /// Extract a `"key":"<str>"` value from the flat manifest we wrote.
    fn manifest_field_str(manifest: &str, key: &str) -> Option<String> {
        let pat = format!("\"{}\":\"", key);
        let i = manifest.find(&pat)? + pat.len();
        let rest = &manifest[i..];
        let end = rest.find('"')?;
        Some(rest[..end].to_string())
    }

    // ------------------------------------------------------------ sha256 ---
    /// Minimal SHA-256 over bytes (cache keys + source identity; no deps).
    pub fn sha256_hex(data: &[u8]) -> String {
        const K: [u32; 64] = [
            0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
            0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
            0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
            0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
            0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
            0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
            0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
            0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
            0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
            0xc67178f2,
        ];
        let mut h: [u32; 8] = [
            0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
            0x5be0cd19,
        ];
        let bitlen = (data.len() as u64).wrapping_mul(8);
        let mut msg = data.to_vec();
        msg.push(0x80);
        while msg.len() % 64 != 56 {
            msg.push(0);
        }
        msg.extend_from_slice(&bitlen.to_be_bytes());
        for chunk in msg.chunks_exact(64) {
            let mut w = [0u32; 64];
            for i in 0..16 {
                w[i] = u32::from_be_bytes([
                    chunk[4 * i],
                    chunk[4 * i + 1],
                    chunk[4 * i + 2],
                    chunk[4 * i + 3],
                ]);
            }
            for i in 16..64 {
                let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
                let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
                w[i] = w[i - 16]
                    .wrapping_add(s0)
                    .wrapping_add(w[i - 7])
                    .wrapping_add(s1);
            }
            let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
                (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
            for i in 0..64 {
                let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
                let ch = (e & f) ^ ((!e) & g);
                let t1 = hh
                    .wrapping_add(s1)
                    .wrapping_add(ch)
                    .wrapping_add(K[i])
                    .wrapping_add(w[i]);
                let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
                let maj = (a & b) ^ (a & c) ^ (b & c);
                let t2 = s0.wrapping_add(maj);
                hh = g;
                g = f;
                f = e;
                e = d.wrapping_add(t1);
                d = c;
                c = b;
                b = a;
                a = t1.wrapping_add(t2);
            }
            h[0] = h[0].wrapping_add(a);
            h[1] = h[1].wrapping_add(b);
            h[2] = h[2].wrapping_add(c);
            h[3] = h[3].wrapping_add(d);
            h[4] = h[4].wrapping_add(e);
            h[5] = h[5].wrapping_add(f);
            h[6] = h[6].wrapping_add(g);
            h[7] = h[7].wrapping_add(hh);
        }
        h.iter().map(|v| format!("{v:08x}")).collect()
    }

    /// Split an f64 into a double-single (hi, lo) pair.
    pub fn split_f64(x: f64) -> (f32, f32) {
        let hi = x as f32;
        let lo = (x - hi as f64) as f32;
        (hi, lo)
    }

    fn e8c_path() -> std::path::PathBuf {
        let home = std::path::PathBuf::from(std::env::var("HOME").unwrap_or_default());
        let root = std::env::var("ZKE8_ROOT")
            .map(std::path::PathBuf::from)
            .unwrap_or_else(|_| home.join("zke8"));
        let candidate = root.join(".lake/build/bin/e8c");
        if candidate.is_file() {
            return candidate;
        }
        let local_bin = home.join(".local/bin/e8c");
        if local_bin.is_file() {
            return local_bin;
        }
        candidate
    }

    fn cache_base() -> std::path::PathBuf {
        if let Ok(dir) = std::env::var("E8_NAVIER_JIT_CACHE") {
            if !dir.is_empty() {
                let p = std::path::PathBuf::from(&dir);
                // Empty-ish override still yields a deterministic location.
                if dir == "off" {
                    return p;
                }
                return p.join("navier-e8");
            }
        }
        std::path::PathBuf::from(std::env::var("HOME").unwrap_or_default())
            .join(".cache/zke8/jit-images/navier-e8")
    }

    /// Content-addressed cache key: source identity + toolchain identity.
    pub fn cache_key(e8c: &std::path::Path, source: &[u8]) -> Result<String, String> {
        let meta = std::fs::metadata(e8c)
            .map_err(|e| format!("absent:e8c:{}: {e}", e8c.display()))?;
        let mtime_nanos: i128 = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
            .map(|d| d.as_nanos() as i128)
            .unwrap_or(0);
        let mut key = Vec::new();
        key.extend_from_slice(SOURCE_SCHEMA.as_bytes());
        key.push(b'\0');
        key.extend_from_slice(source);
        key.push(b'\0');
        key.extend_from_slice(e8c.to_string_lossy().as_bytes());
        key.push(b'\0');
        key.extend_from_slice(&meta.len().to_le_bytes());
        key.extend_from_slice(&mtime_nanos.to_le_bytes());
        Ok(sha256_hex(&key))
    }

    pub fn e8_source() -> &'static [u8] {
        include_bytes!("../e8/spectral_step.e8")
    }

    fn dylib_name() -> &'static str {
        if cfg!(target_os = "macos") {
            "libspectral_step.dylib"
        } else {
            "libspectral_step.so"
        }
    }

    fn build_library(
        e8c: &std::path::Path,
        entry: &std::path::Path,
        source: &[u8],
    ) -> Result<std::path::PathBuf, String> {
        std::fs::create_dir_all(entry).map_err(|e| format!("compile_failed:mkdir:{e}"))?;
        let src_path = entry.join("spectral_step.e8");
        std::fs::write(&src_path, source).map_err(|e| format!("compile_failed:src:{e}"))?;
        let ll_path = entry.join("spectral_step.ll");
        let out = std::process::Command::new(e8c)
            .arg("compile")
            .arg(&src_path)
            .arg(&ll_path)
            .output()
            .map_err(|e| format!("compile_failed:e8c_spawn:{e}"))?;
        if !out.status.success() {
            return Err(format!(
                "compile_failed:e8c:{}:{}",
                out.status,
                format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
            ));
        }
        let lib_path = entry.join(dylib_name());
        let clang = if cfg!(target_os = "macos") {
            "/usr/bin/clang"
        } else {
            "clang"
        };
        let out = std::process::Command::new(clang)
            .args(["-shared", "-O3", "-fno-fast-math"])
            .arg(&ll_path)
            .arg("-o")
            .arg(&lib_path)
            .output()
            .map_err(|e| format!("compile_failed:clang_spawn:{e}"))?;
        if !out.status.success() {
            return Err(format!(
                "compile_failed:clang:{}:{}",
                out.status,
                format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
            ));
        }
        let lib_bytes = std::fs::read(&lib_path)
            .map_err(|e| format!("compile_failed:lib_read:{e}"))?;
        let bytes = lib_bytes.len() as u64;
        if bytes == 0 {
            return Err("compile_failed:empty_library".to_string());
        }
        let lib_sha = sha256_hex(&lib_bytes);
        let meta = std::fs::metadata(e8c).map_err(|e| format!("compile_failed:e8c_stat:{e}"))?;
        let mtime_nanos: i128 = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
            .map(|d| d.as_nanos() as i128)
            .unwrap_or(0);
        let manifest = format!(
            "{{\"schema\":\"navier.e8jit/1\",\"abi\":\"{}\",\"source_sha256\":\"{}\",\"e8c\":\"{}\",\"e8c_size\":{},\"e8c_mtime_nanos\":{},\"library\":\"{}\",\"library_bytes\":{},\"library_sha256\":\"{}\"}}\n",
            EXPECTED_ABI,
            sha256_hex(source),
            e8c.to_string_lossy(),
            meta.len(),
            mtime_nanos,
            dylib_name(),
            bytes,
            lib_sha
        );
        let stage_manifest = entry.join("manifest.json.tmp");
        std::fs::write(&stage_manifest, manifest.as_bytes())
            .map_err(|e| format!("compile_failed:manifest:{e}"))?;
        std::fs::rename(&stage_manifest, entry.join("manifest.json"))
            .map_err(|e| format!("compile_failed:manifest_rename:{e}"))?;
        Ok(lib_path)
    }

    // ------------------------------------------------------------- dlopen --
    #[cfg_attr(target_os = "linux", link(name = "dl"))]
    unsafe extern "C" {
        fn dlopen(filename: *const std::ffi::c_char, flags: std::os::raw::c_int)
            -> *mut std::ffi::c_void;
        fn dlsym(
            handle: *mut std::ffi::c_void,
            symbol: *const std::ffi::c_char,
        ) -> *mut std::ffi::c_void;
    }

    type SpectralStepFn = unsafe extern "C" fn(
        *mut f32,
        *mut f32,
        *mut f32,
        *mut f32,
        *mut f32,
        *mut f32,
        *mut f32,
        *mut f32,
        *mut f32,
        *const f32,
        *const f32,
        *const f32,
        *const f32,
        *mut f32,
        u64,
        u64,
        f32,
        f32,
        f32,
        f32,
        f32,
        f32,
    ) -> u64;

    fn load_symbol(lib: &std::path::Path) -> Result<(SpectralStepFn, *mut std::ffi::c_void), String> {
        let cpath = std::ffi::CString::new(lib.to_string_lossy().as_bytes())
            .map_err(|_| "abi_mismatch:library_path_not_cstring".to_string())?;
        // RTLD_NOW = 2 on macOS and Linux; RTLD_LOCAL adds 0.
        let handle = unsafe { dlopen(cpath.as_ptr(), 2) };
        if handle.is_null() {
            return Err(format!(
                "compile_failed:dlopen:{}",
                lib.to_string_lossy()
            ));
        }
        let csym = std::ffi::CString::new("spectral_step")
            .map_err(|_| "abi_mismatch:symbol_not_cstring".to_string())?;
        let sym = unsafe { dlsym(handle, csym.as_ptr()) };
        if sym.is_null() {
            return Err(format!(
                "abi_mismatch:symbol_spectral_step_absent_in:{}",
                lib.to_string_lossy()
            ));
        }
        let f: SpectralStepFn = unsafe { std::mem::transmute(sym) };
        Ok((f, handle))
    }

    // ------------------------------------------------------- E8 invocation --
    /// Reusable precomputed tables + scratch buffers for zero-alloc E8 steps.
    struct E8Workspace {
        n: usize,
        viscosity_bits: u64,
        dt_bits: u64,
        twid: Vec<f32>,
        invk2: Vec<f32>,
        efull: Vec<f32>,
        ehalf: Vec<f32>,
        u: Vec<f32>,
        out: Vec<f32>,
        stage: Vec<f32>,
        ra: Vec<f32>,
        rbc: Vec<f32>,
        rcd: Vec<f32>,
        vel: Vec<f32>,
        curl: Vec<f32>,
        prod: Vec<f32>,
        scr: Vec<f32>,
    }

    impl E8Workspace {
        fn new() -> Self {
            Self {
                n: 0,
                viscosity_bits: u64::MAX,
                dt_bits: u64::MAX,
                twid: Vec::new(),
                invk2: Vec::new(),
                efull: Vec::new(),
                ehalf: Vec::new(),
                u: Vec::new(),
                out: Vec::new(),
                stage: Vec::new(),
                ra: Vec::new(),
                rbc: Vec::new(),
                rcd: Vec::new(),
                vel: Vec::new(),
                curl: Vec::new(),
                prod: Vec::new(),
                scr: Vec::new(),
            }
        }

        fn prepare(&mut self, n: usize, viscosity: f64, dt: f64) {
            let len = n.pow(3);
            let m = 12 * len;
            let v_bits = viscosity.to_bits();
            let d_bits = dt.to_bits();
            let grid_changed = self.n != n;
            if grid_changed {
                self.n = n;
                self.twid.resize(m, 0.0);
                self.twid.fill(0.0);
                for p in 0..n {
                    let a = -2.0 * std::f64::consts::PI * p as f64 / n as f64;
                    let (rh, rl) = split_f64(a.cos());
                    let (ih, il) = split_f64(a.sin());
                    self.twid[p * 4] = rh;
                    self.twid[p * 4 + 1] = rl;
                    self.twid[p * 4 + 2] = ih;
                    self.twid[p * 4 + 3] = il;
                }
                self.invk2.resize(m, 0.0);
                self.efull.resize(m, 0.0);
                self.ehalf.resize(m, 0.0);
                self.u.resize(m, 0.0);
                self.out.resize(m, 0.0);
                self.stage.resize(m, 0.0);
                self.ra.resize(m, 0.0);
                self.rbc.resize(m, 0.0);
                self.rcd.resize(m, 0.0);
                self.vel.resize(m, 0.0);
                self.curl.resize(m, 0.0);
                self.prod.resize(m, 0.0);
                self.scr.resize(m, 0.0);
            }
            if grid_changed || self.viscosity_bits != v_bits || self.dt_bits != d_bits {
                self.viscosity_bits = v_bits;
                self.dt_bits = d_bits;
                let half = n / 2;
                let freq = |i: usize| -> f64 {
                    if i < half {
                        i as f64
                    } else {
                        i as f64 - n as f64
                    }
                };
                for i in 0..n {
                    let kx = freq(i);
                    let kx2 = kx * kx;
                    for j in 0..n {
                        let ky = freq(j);
                        let kxy2 = kx2 + ky * ky;
                        let row = (i * n + j) * n;
                        for k in 0..n {
                            let q = row + k;
                            let kz = freq(k);
                            let k2 = kxy2 + kz * kz;
                            if grid_changed {
                                let (ih, il) = if k2 == 0.0 {
                                    (0f32, 0f32)
                                } else {
                                    split_f64(1.0 / k2)
                                };
                                self.invk2[q * 2] = ih;
                                self.invk2[q * 2 + 1] = il;
                            }
                            let (fh, fl) = split_f64((-viscosity * k2 * dt).exp());
                            self.efull[q * 2] = fh;
                            self.efull[q * 2 + 1] = fl;
                            let (hh, hl) = split_f64((-0.5 * viscosity * k2 * dt).exp());
                            self.ehalf[q * 2] = hh;
                            self.ehalf[q * 2 + 1] = hl;
                        }
                    }
                }
            }
        }
    }

    fn run_e8_with_workspace(
        f: SpectralStepFn,
        ws: &mut E8Workspace,
        state: &[Complex64],
        n: usize,
        viscosity: f64,
        dt: f64,
    ) -> Result<Vec<Complex64>, String> {
        let len = n.pow(3);
        if state.len() != 3 * len {
            return Err("state length must be 3*n^3".to_string());
        }
        let m = 12 * len;
        ws.prepare(n, viscosity, dt);
        for (e, z) in state.iter().enumerate() {
            let (rh, rl) = split_f64(z.re);
            let (ih, il) = split_f64(z.im);
            ws.u[e * 4] = rh;
            ws.u[e * 4 + 1] = rl;
            ws.u[e * 4 + 2] = ih;
            ws.u[e * 4 + 3] = il;
        }
        let (ndh, ndl) = split_f64(-dt);
        let (o6h, o6l) = split_f64(1.0 / 6.0);
        let (ilh, ill) = split_f64(1.0 / len as f64);
        let rc = unsafe {
            f(
                ws.u.as_mut_ptr(),
                ws.out.as_mut_ptr(),
                ws.stage.as_mut_ptr(),
                ws.ra.as_mut_ptr(),
                ws.rbc.as_mut_ptr(),
                ws.rcd.as_mut_ptr(),
                ws.vel.as_mut_ptr(),
                ws.curl.as_mut_ptr(),
                ws.prod.as_mut_ptr(),
                ws.twid.as_ptr(),
                ws.invk2.as_ptr(),
                ws.efull.as_ptr(),
                ws.ehalf.as_ptr(),
                ws.scr.as_mut_ptr(),
                m as u64,
                n as u64,
                ndh,
                ndl,
                o6h,
                o6l,
                ilh,
                ill,
            )
        };
        if rc != 0 {
            return Err(format!("e8_step_returned_status:{rc}"));
        }
        let mut result = Vec::with_capacity(3 * len);
        for e in 0..3 * len {
            let re = ws.out[e * 4] as f64 + ws.out[e * 4 + 1] as f64;
            let im = ws.out[e * 4 + 2] as f64 + ws.out[e * 4 + 3] as f64;
            if !re.is_finite() || !im.is_finite() {
                return Err("e8_step_produced_non_finite".to_string());
            }
            result.push(Complex64::new(re, im));
        }
        Ok(result)
    }

    fn run_e8(
        f: SpectralStepFn,
        state: &[Complex64],
        n: usize,
        viscosity: f64,
        dt: f64,
    ) -> Result<Vec<Complex64>, String> {
        let mut ws = E8Workspace::new();
        run_e8_with_workspace(f, &mut ws, state, n, viscosity, dt)
    }

    // ------------------------------------------------- reference (f64) -----
    fn waves(n: usize) -> (Vec<[f64; 3]>, Vec<f64>, Vec<f64>, Vec<bool>) {
        let half = n / 2;
        let freq: Vec<f64> = (0..n)
            .map(|i| {
                if i < half {
                    i as f64
                } else {
                    i as f64 - n as f64
                }
            })
            .collect();
        let mut wave = Vec::new();
        let mut k2 = Vec::new();
        let mut invk2 = Vec::new();
        let mut dealias = Vec::new();
        let cutoff = n as f64 / 3.0;
        for i in 0..n {
            for j in 0..n {
                for k in 0..n {
                    let w = [freq[i], freq[j], freq[k]];
                    let norm2 = w[0] * w[0] + w[1] * w[1] + w[2] * w[2];
                    wave.push(w);
                    k2.push(norm2);
                    invk2.push(if norm2 == 0.0 { 0.0 } else { 1.0 / norm2 });
                    dealias.push(w.into_iter().all(|v| v.abs() < cutoff));
                }
            }
        }
        (wave, k2, invk2, dealias)
    }

    /// Naive separable DFT mirroring the E8 line order (comp, axis k/j/i).
    /// core.rs `transform_scalar` applies the inverse 1/n^3 ONCE after all
    /// axes; axes 0/1 are unscaled and the scale lands on the last axis.
    fn dft3_ref(data: &mut [Complex64], n: usize, inverse: bool) {
        let len = n.pow(3);
        let sign = if inverse { 1.0 } else { -1.0 };
        let scale = if inverse { 1.0 / len as f64 } else { 1.0 };
        for comp in 0..3 {
            let coff = comp * len;
            for i in 0..n {
                for j in 0..n {
                    dft_line_ref(data, coff + (i * n + j) * n, 1, n, sign, 1.0);
                }
            }
            for i in 0..n {
                for k in 0..n {
                    dft_line_ref(data, coff + (i * n) * n + k, n, n, sign, 1.0);
                }
            }
            for j in 0..n {
                for k in 0..n {
                    dft_line_ref(data, coff + j * n + k, n * n, n, sign, scale);
                }
            }
        }
    }

    fn dft_line_ref(
        data: &mut [Complex64],
        start: usize,
        stride: usize,
        n: usize,
        sign: f64,
        scale: f64,
    ) {
        let mut line = vec![Complex64::default(); n];
        for j in 0..n {
            line[j] = data[start + j * stride];
        }
        for k in 0..n {
            let mut acc = Complex64::default();
            for j in 0..n {
                let p = (k * j) % n;
                let a = sign * 2.0 * std::f64::consts::PI * p as f64 / n as f64;
                acc += line[j] * Complex64::from_polar(1.0, a);
            }
            data[start + k * stride] = scale * acc;
        }
    }

    fn project_ref(vector: &mut [Complex64], n: usize, invk2: &[f64], wave: &[[f64; 3]]) {
        let len = n.pow(3);
        for q in 0..len {
            let inv = invk2[q];
            if inv == 0.0 {
                continue;
            }
            let [kx, ky, kz] = wave[q];
            let dot = kx * vector[q] + ky * vector[len + q] + kz * vector[2 * len + q];
            let scaled = dot * inv;
            vector[q] -= kx * scaled;
            vector[len + q] -= ky * scaled;
            vector[2 * len + q] -= kz * scaled;
        }
    }

    fn rhs_eval_ref(
        state: &[Complex64],
        n: usize,
        dt: f64,
        wave: &[[f64; 3]],
        invk2: &[f64],
        dealias: &[bool],
    ) -> Vec<Complex64> {
        let len = n.pow(3);
        let mut out = vec![Complex64::default(); 3 * len];
        let mut vel = vec![Complex64::default(); 3 * len];
        let mut curl = vec![Complex64::default(); 3 * len];
        for q in 0..len {
            if dealias[q] {
                for c in 0..3 {
                    vel[c * len + q] = state[c * len + q];
                }
                let [kx, ky, kz] = wave[q];
                let (ux, uy, uz) = (state[q], state[len + q], state[2 * len + q]);
                let t0 = ky * uz - kz * uy;
                let t1 = kz * ux - kx * uz;
                let t2 = kx * uy - ky * ux;
                curl[q] = Complex64::new(-t0.im, t0.re);
                curl[len + q] = Complex64::new(-t1.im, t1.re);
                curl[2 * len + q] = Complex64::new(-t2.im, t2.re);
            }
        }
        dft3_ref(&mut vel, n, true);
        dft3_ref(&mut curl, n, true);
        for q in 0..len {
            let (ux, uy, uz) = (vel[q].re, vel[len + q].re, vel[2 * len + q].re);
            let (wx, wy, wz) = (curl[q].re, curl[len + q].re, curl[2 * len + q].re);
            out[q] = Complex64::new(wy * uz - wz * uy, 0.0);
            out[len + q] = Complex64::new(wz * ux - wx * uz, 0.0);
            out[2 * len + q] = Complex64::new(wx * uy - wy * ux, 0.0);
        }
        dft3_ref(&mut out, n, false);
        for q in 0..len {
            if !dealias[q] {
                for c in 0..3 {
                    out[c * len + q] = Complex64::default();
                }
            }
        }
        project_ref(&mut out, n, invk2, wave);
        for v in out.iter_mut() {
            *v *= -dt;
        }
        out
    }

    /// Pure-Rust f64 reference: one IFRK4 step mirroring `core.rs`
    /// `step_internal` operation for operation (no forcing).
    pub fn reference_step(
        state: &[Complex64],
        n: usize,
        viscosity: f64,
        dt: f64,
    ) -> Vec<Complex64> {
        let (wave, k2, invk2, dealias) = waves(n);
        let len = n.pow(3);
        let e_full: Vec<f64> = k2.iter().map(|v| (-viscosity * v * dt).exp()).collect();
        let e_half: Vec<f64> = k2
            .iter()
            .map(|v| (-0.5 * viscosity * v * dt).exp())
            .collect();
        // a = rhs(u)
        let a = rhs_eval_ref(state, n, dt, &wave, &invk2, &dealias);
        let mut stage: Vec<Complex64> = (0..3 * len)
            .map(|e| {
                let q = e % len;
                e_half[q] * (state[e] + 0.5 * a[e])
            })
            .collect();
        // b = rhs(stage)
        let b = rhs_eval_ref(&stage, n, dt, &wave, &invk2, &dealias);
        // stage = e_half*u + 0.5*b
        for e in 0..3 * len {
            let q = e % len;
            stage[e] = e_half[q] * state[e] + 0.5 * b[e];
        }
        // c = rhs(stage)
        let c = rhs_eval_ref(&stage, n, dt, &wave, &invk2, &dealias);
        // stage = e_full*u + e_half*c ; bc = b + c
        let mut bc: Vec<Complex64> = vec![Complex64::default(); 3 * len];
        for e in 0..3 * len {
            let q = e % len;
            stage[e] = e_full[q] * state[e] + e_half[q] * c[e];
            bc[e] = b[e] + c[e];
        }
        // d = rhs(stage)
        let d = rhs_eval_ref(&stage, n, dt, &wave, &invk2, &dealias);
        let mut next: Vec<Complex64> = (0..3 * len)
            .map(|e| {
                let q = e % len;
                e_full[q] * state[e]
                    + (e_full[q] * a[e] + 2.0 * e_half[q] * bc[e] + d[e]) / 6.0
            })
            .collect();
        project_ref(&mut next, n, &invk2, &wave);
        next
    }

    /// Leray projection of a state (exposed for idempotency tests).
    pub fn reference_project(state: &[Complex64], n: usize) -> Vec<Complex64> {
        let (wave, _k2, invk2, _dealias) = waves(n);
        let mut out = state.to_vec();
        project_ref(&mut out, n, &invk2, &wave);
        out
    }

    // ------------------------------------------------------------ bridge ---
    /// Fixed canary field (deterministic, independent of caller data).
    fn canary_state(n: usize) -> Vec<Complex64> {
        let len = n.pow(3);
        let mut s = vec![Complex64::default(); 3 * len];
        for q in 0..len {
            let t = q as f64 / len as f64;
            s[q] = Complex64::new(0.05 * (3.0 * t).sin(), 0.02 * (5.0 * t).cos());
            s[len + q] = Complex64::new(0.04 * (2.0 * t + 1.0).sin(), 0.01);
            s[2 * len + q] = Complex64::new(0.03 * (7.0 * t).cos(), 0.0);
        }
        s
    }

    fn max_abs_diff(a: &[Complex64], b: &[Complex64]) -> f64 {
        a.iter()
            .zip(b.iter())
            .map(|(x, y)| (x - y).norm())
            .fold(0.0f64, f64::max)
    }

    /// Admission report: the identity gate's verdict, machine-visible.
    #[derive(Clone, Debug)]
    pub struct GateReport {
        pub admitted: bool,
        pub max_abs_diff: f64,
        pub canary_cases: usize,
        pub detail: String,
    }

    /// Backend that answered a step.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Backend {
        E8,
        Reference,
    }
    impl Backend {
        pub fn name(&self) -> &'static str {
            match self {
                Backend::E8 => "e8",
                Backend::Reference => "reference",
            }
        }
    }

    pub struct StepOutcome {
        pub state: Vec<Complex64>,
        pub backend: Backend,
    }

    /// The E8 twin bridge. Holds the dlopen handle for the process lifetime
    /// (deliberately never closed: one mapped library per process).
    ///
    /// SAFETY: the raw handle is only dereferenced through the `f` function
    /// pointer while the bridge is exclusively borrowed (the process-wide
    /// cache lock in `crate::core` serializes all dispatches), so moving a
    /// bridge between threads never races the mapped image.
    pub struct E8Bridge {
        f: SpectralStepFn,
        #[allow(dead_code)]
        handle: *mut std::ffi::c_void,
        workspace: E8Workspace,
        pub gate: GateReport,
        revoked: bool,
        pub fallback_count: u64,
        pub admitted_dispatches: u64,
        pub revalidations: u64,
    }

    // SAFETY: see the E8Bridge doc note — exclusive borrow under the
    // process-wide cache lock is the only use.
    unsafe impl Send for E8Bridge {}

    impl E8Bridge {
        /// Load + identity-gate the compiled twin. `Ok` means admitted;
        /// `Err` carries the typed state string and the gate report attempt.
        pub fn load() -> Result<Self, BridgeFailure> {
            let e8c = e8c_path();
            if !e8c.is_file() {
                return Err(BridgeFailure {
                    state: format!("absent:e8c:{}", e8c.display()),
                });
            }
            let source = e8_source();
            let key = cache_key(&e8c, source)?;
            let entry = cache_base().join(&key);
            let lib = entry.join(dylib_name());
            if !(entry.join("manifest.json").is_file() && lib.is_file()) {
                build_library(&e8c, &entry, source)?;
            }
            // Re-verify the manifest on a cache hit (never trust a partial
            // or replaced entry: content-addressED + manifest-rechecked).
            let manifest = std::fs::read_to_string(entry.join("manifest.json"))
                .map_err(|e| format!("compile_failed:manifest_read:{e}"))?;
            if !manifest.contains(EXPECTED_ABI) || !manifest.contains("\"schema\":\"navier.e8jit/1\"") {
                return Err(BridgeFailure {
                    state: "abi_mismatch:manifest_abi_drift".to_string(),
                });
            }
            // Verify the library bytes against the manifest BEFORE dlopen:
            // dyld caches loaded images by path, so a replaced/corrupt
            // library at an already-loaded path would otherwise be served
            // the still-mapped original. Size always; sha256 when recorded.
            let actual = std::fs::read(&lib)
                .map_err(|e| BridgeFailure { state: format!("compile_failed:lib_read:{e}") })?;
            if let Some(expected) = manifest_field_u64(&manifest, "library_bytes") {
                if actual.len() as u64 != expected {
                    return Err(BridgeFailure {
                        state: format!(
                            "abi_mismatch:library_bytes_{}_vs_manifest_{expected}",
                            actual.len()
                        ),
                    });
                }
            }
            if let Some(expected_sha) = manifest_field_str(&manifest, "library_sha256") {
                if sha256_hex(&actual) != expected_sha {
                    return Err(BridgeFailure {
                        state: "abi_mismatch:library_sha256_mismatch".to_string(),
                    });
                }
            }
            let (f, handle) = load_symbol(&lib)?;
            // Identity gate: fixed canary vs f64 reference, before admission.
            let n = 8usize;
            let canary = canary_state(n);
            let got = run_e8(f, &canary, n, 0.1, 0.001)
                .map_err(|e| BridgeFailure { state: e })?;
            let want = reference_step(&canary, n, 0.1, 0.001);
            let diff = max_abs_diff(&got, &want);
            let admitted = diff.is_finite() && diff <= CANARY_TOL;
            let gate = GateReport {
                admitted,
                max_abs_diff: diff,
                canary_cases: 1,
                detail: if admitted {
                    "canary_within_tolerance".to_string()
                } else {
                    format!("canary_diff_{diff:e}_exceeds_{CANARY_TOL:e}")
                },
            };
            if !admitted {
                return Err(BridgeFailure {
                    state: format!(
                        "identity_mismatch:canary_diff_{diff:e}"
                    ),
                });
            }
            Ok(E8Bridge {
                f,
                handle,
                workspace: E8Workspace::new(),
                gate,
                revoked: false,
                fallback_count: 0,
                admitted_dispatches: 0,
                revalidations: 0,
            })
        }

        fn revalidate(&mut self) {
            self.revalidations += 1;
            if self.revoked {
                return;
            }
            let n = 8usize;
            let canary = canary_state(n);
            let want = reference_step(&canary, n, 0.1, 0.001);
            let ok = run_e8(self.f, &canary, n, 0.1, 0.001)
                .map(|got| max_abs_diff(&got, &want) <= CANARY_TOL)
                .unwrap_or(false);
            if !ok {
                self.revoked = true;
            }
        }

        /// One IFRK4 step. Admitted E8 answers; any refusal serves the
        /// reference (and counts the fallback).
        pub fn try_step(
            &mut self,
            state: &[Complex64],
            n: usize,
            viscosity: f64,
            dt: f64,
        ) -> StepOutcome {
            if !self.revoked {
                if self.admitted_dispatches > 0
                    && self.admitted_dispatches % REVALID_EVERY == 0
                {
                    self.revalidate();
                }
                if !self.revoked {
                    if let Ok(got) =
                        run_e8_with_workspace(self.f, &mut self.workspace, state, n, viscosity, dt)
                    {
                        self.admitted_dispatches += 1;
                        return StepOutcome {
                            state: got,
                            backend: Backend::E8,
                        };
                    }
                }
            }
            self.fallback_count += 1;
            StepOutcome {
                state: reference_step(state, n, viscosity, dt),
                backend: Backend::Reference,
            }
        }

        pub fn state_str(&self) -> String {
            if self.revoked {
                "identity_mismatch:revoked".to_string()
            } else {
                "admitted".to_string()
            }
        }
    }

    /// Typed load failure (state string is the machine-visible verdict).
    #[derive(Debug)]
    pub struct BridgeFailure {
        pub state: String,
    }

    impl From<String> for BridgeFailure {
        fn from(state: String) -> Self {
            BridgeFailure { state }
        }
    }

    /// One-shot outcome for callers that only need the numbers.
    pub struct LoadOutcome {
        pub bridge: Option<E8Bridge>,
        pub state: String,
    }

    /// Load the bridge, or report the typed state (absent/compile/abi/
    /// identity) with `bridge: None` (caller serves the reference).
    pub fn load_bridge() -> LoadOutcome {
        match E8Bridge::load() {
            Ok(b) => {
                let s = b.state_str();
                LoadOutcome {
                    bridge: Some(b),
                    state: s,
                }
            }
            Err(e) => LoadOutcome {
                bridge: None,
                state: e.state,
            },
        }
    }
}

/// Re-exported host-side API (the `bridge` submodule is the implementation).
#[cfg(not(target_arch = "wasm32"))]
pub use bridge::{Backend, E8Bridge, GateReport, LoadOutcome, load_bridge};
#[cfg(not(target_arch = "wasm32"))]
pub use bridge::{reference_project, reference_step};

#[cfg(test)]
mod tests {
    use super::bridge::sha256_hex;

    #[test]
    fn sha256_known_vectors() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }
}
