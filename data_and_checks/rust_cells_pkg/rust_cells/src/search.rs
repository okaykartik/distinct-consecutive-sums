//! Multi-day AMD EPYC multicore search engine (`e34cells search`).
//!
//! Modes:
//! - `chain-exhaustive`: exact parallel enumeration over `r`-window open chains (resumable cursor).
//! - `chain-sa`: parallel multi-temperature SA over large `r`-window chains (fast bitset + exact lattice cells).
//! - `lane-sa`: parallel multi-temperature SA over general lane files (bijection + `sum(c)=0` preserving moves,
//!   fast bitset Stage-1 funnel + exact Stage A-G lattice-cell verification on records).
//! - `perm-sa`: raw finite-`n` permutation SA (`f34_max`, `g34_min`, `fodd_max`, `godd_min`).
//! - `file-batch`: parallel exact constant evaluation over a file/stdin list of lane files, `--lanes`, or `--digit`.

use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use crate::base_fmt::{format_constant, level_str, BaseSpec};
use crate::bigint::BigRat;
use crate::designs::{
    builtin_blocks, chain_blocks, chain_constant, chain_perm, class_design_mod3, digit_constant,
    format_lane_text, format_lanes, ilanes_partition, load_lane_file, parse_lane_text, parse_lanes,
    window_walk,
};
use crate::fast_count::{is_valid_perm_1_to_n, BitsetScratch};
use crate::lattice::{build_perm, evaluate_design, Block};

/// Fast high-quality `Xoshiro256++` PRNG (`std`-only, deterministic per thread).
#[derive(Clone)]
pub struct Rng {
    s: [u64; 4],
}

impl Rng {
    pub fn seed_from_u64(mut x: u64) -> Self {
        let mut next_sm = || {
            x = x.wrapping_add(0x9e3779b97f4a7c15);
            let mut z = x;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z ^ (z >> 31)
        };
        Self {
            s: [next_sm(), next_sm(), next_sm(), next_sm()],
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        let res = (self.s[0].wrapping_add(self.s[3]))
            .rotate_left(23)
            .wrapping_add(self.s[0]);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        res
    }

    #[inline]
    pub fn gen_range(&mut self, bound: usize) -> usize {
        debug_assert!(bound > 0);
        (self.next_u64() % bound as u64) as usize
    }

    #[inline]
    pub fn next_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Goal {
    Max,
    Min,
}

impl Goal {
    #[inline]
    fn is_better_f64(self, cand: f64, best: f64) -> bool {
        match self {
            Goal::Max => cand > best,
            Goal::Min => cand < best,
        }
    }

    #[inline]
    fn is_better_rat(self, cand: &BigRat, best: &BigRat) -> bool {
        match self {
            Goal::Max => cand > best,
            Goal::Min => cand < best,
        }
    }

    #[inline]
    fn delta_for_sa(self, new_val: f64, cur_val: f64) -> f64 {
        match self {
            Goal::Max => new_val - cur_val,
            Goal::Min => cur_val - new_val,
        }
    }

    fn init_f64(self) -> f64 {
        match self {
            Goal::Max => f64::NEG_INFINITY,
            Goal::Min => f64::INFINITY,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Goal::Max => "max",
            Goal::Min => "min",
        }
    }
}

#[derive(Clone, Debug)]
pub struct SearchConfig {
    pub mode: String,
    pub odd: bool,
    pub goal: Goal,
    pub threads: usize,
    pub seed: u64,
    pub time_limit_secs: u64,
    pub max_iters: u64,
    pub report_every_secs: u64,
    pub save_every_secs: u64,
    pub checkpoint: Option<PathBuf>,
    pub resume: bool,
    pub out_best: Option<PathBuf>,
    pub bases: Option<Vec<BaseSpec>>,
    pub max_digits: usize,
    // Chain params
    pub r_windows: usize,
    pub all_up: bool,
    pub delay_min: i64,
    pub delay_max: i64,
    pub exact_all: bool,
    // Lane SA params
    pub seed_design: Option<String>,
    pub seed_file: Option<PathBuf>,
    pub fast_m: i64,
    pub fast_m2: i64,
    pub keep_parity: bool,
    /// Lane SA: reject every move that breaks the flat pair-sum shape (each block's consecutive lanes (2t, 2t+1) have
    /// a1 + a2 = N and c1 + c2 = 0, so every adjacent pair sums to n + O(1)). Added 2026-12-17 (flat_cuts.py).
    pub keep_flat: bool,
    pub m_mod_3: i128,
    pub temp_min: f64,
    pub temp_max: f64,
    pub exact_threshold: Option<f64>,
    // Perm SA params
    pub perm_n: usize,
    // File batch params
    pub batch_input: Option<PathBuf>,
}

impl Default for SearchConfig {
    fn default() -> Self {
        Self {
            mode: "chain-exhaustive".into(),
            odd: false,
            goal: Goal::Min,
            threads: std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(4),
            seed: 20261216,
            time_limit_secs: 0,
            max_iters: 0,
            report_every_secs: 10,
            save_every_secs: 300,
            checkpoint: None,
            resume: false,
            out_best: None,
            bases: None,
            max_digits: 32,
            r_windows: 5,
            all_up: true,
            delay_min: 1,
            delay_max: 1,
            exact_all: true,
            seed_design: None,
            seed_file: None,
            fast_m: 0,
            fast_m2: 0,
            keep_parity: false,
            keep_flat: false,
            m_mod_3: 1,
            temp_min: 1e-5,
            temp_max: 5e-3,
            exact_threshold: None,
            perm_n: 120,
            batch_input: None,
        }
    }
}

fn atomic_write_file(path: &Path, content: &str) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create dir {}: {e}", parent.display()))?;
        }
    }
    let tmp = path.with_extension("tmp");
    {
        let mut f = File::create(&tmp)
            .map_err(|e| format!("failed to create {}: {e}", tmp.display()))?;
        f.write_all(content.as_bytes())
            .map_err(|e| format!("failed to write {}: {e}", tmp.display()))?;
        f.sync_all()
            .map_err(|e| format!("failed to sync {}: {e}", tmp.display()))?;
    }
    fs::rename(&tmp, path)
        .map_err(|e| format!("failed to rename {} -> {}: {e}", tmp.display(), path.display()))?;
    Ok(())
}

#[derive(Default, Clone)]
struct CheckpointData {
    elapsed_prev_secs: u64,
    total_evals: u64,
    exact_evals: u64,
    cursor: u64,
    best_fast: Option<f64>,
    best_exact: Option<BigRat>,
    best_spec: String,
    best_lane_text: String,
}

fn load_checkpoint(path: &Path) -> Result<CheckpointData, String> {
    let text = fs::read_to_string(path)
        .map_err(|e| format!("failed to read checkpoint {}: {e}", path.display()))?;
    let mut cp = CheckpointData::default();
    let mut in_lane = false;
    for line in text.lines() {
        if in_lane {
            if line == "END_LANES" {
                in_lane = false;
            } else {
                cp.best_lane_text.push_str(line);
                cp.best_lane_text.push('\n');
            }
            continue;
        }
        if line == "BEGIN_LANES" {
            in_lane = true;
            continue;
        }
        if let Some((k, v)) = line.split_once('=') {
            match k.trim() {
                "elapsed_prev_secs" => cp.elapsed_prev_secs = v.trim().parse().unwrap_or(0),
                "total_evals" => cp.total_evals = v.trim().parse().unwrap_or(0),
                "exact_evals" => cp.exact_evals = v.trim().parse().unwrap_or(0),
                "cursor" => cp.cursor = v.trim().parse().unwrap_or(0),
                "best_fast" => cp.best_fast = v.trim().parse().ok(),
                "best_exact" => cp.best_exact = BigRat::parse_str(v.trim()).ok(),
                "best_spec" => cp.best_spec = v.trim().to_string(),
                _ => {}
            }
        }
    }
    Ok(cp)
}

fn save_checkpoint(path: &Path, cfg: &SearchConfig, cp: &CheckpointData) -> Result<(), String> {
    let mut s = String::new();
    s.push_str(&format!("mode={}\n", cfg.mode));
    s.push_str(&format!("problem={}\n", if cfg.odd { "odd" } else { "34" }));
    s.push_str(&format!("goal={}\n", cfg.goal.as_str()));
    s.push_str(&format!("seed={}\n", cfg.seed));
    s.push_str(&format!("elapsed_prev_secs={}\n", cp.elapsed_prev_secs));
    s.push_str(&format!("total_evals={}\n", cp.total_evals));
    s.push_str(&format!("exact_evals={}\n", cp.exact_evals));
    s.push_str(&format!("cursor={}\n", cp.cursor));
    if let Some(bf) = cp.best_fast {
        if bf.is_finite() {
            s.push_str(&format!("best_fast={bf:.12}\n"));
        }
    }
    if let Some(ref be) = cp.best_exact {
        s.push_str(&format!("best_exact={be}\n"));
    }
    if !cp.best_spec.is_empty() {
        s.push_str(&format!("best_spec={}\n", cp.best_spec));
    }
    if !cp.best_lane_text.is_empty() {
        s.push_str("BEGIN_LANES\n");
        s.push_str(&cp.best_lane_text);
        if !cp.best_lane_text.ends_with('\n') {
            s.push('\n');
        }
        s.push_str("END_LANES\n");
    }
    atomic_write_file(path, &s)
}

fn factorial_u64(n: usize) -> Option<u64> {
    let mut acc = 1u64;
    for k in 2..=(n as u64) {
        acc = acc.checked_mul(k)?;
    }
    Some(acc)
}

fn decode_cyclic_perm(r: usize, mut idx: u64, out: &mut Vec<usize>) {
    out.clear();
    out.push(0);
    let m = r - 1;
    let mut avail: Vec<usize> = (1..r).collect();
    let mut fact = 1u64;
    for k in 2..=m {
        fact *= k as u64;
    }
    for step in (1..=m).rev() {
        fact /= step as u64;
        let pick = (idx / fact) as usize;
        idx %= fact;
        out.push(avail.remove(pick));
    }
}

fn fmt_rat(r: &BigRat, cfg: &SearchConfig) -> String {
    format_constant(r, cfg.bases.as_deref(), cfg.max_digits)
}

fn replica_temp(tid: usize, nthreads: usize, tmin: f64, tmax: f64) -> f64 {
    if nthreads <= 1 {
        return (tmin * tmax).sqrt();
    }
    let frac = tid as f64 / (nthreads - 1) as f64;
    tmin * (tmax / tmin).powf(frac)
}

pub fn run_search(cfg: &SearchConfig) -> Result<(), String> {
    match cfg.mode.as_str() {
        "chain-exhaustive" => run_chain_exhaustive(cfg),
        "chain-sa" => run_chain_sa(cfg),
        "lane-sa" => run_lane_sa(cfg),
        "perm-sa" => run_perm_sa(cfg),
        "file-batch" => run_file_batch(cfg),
        other => Err(format!(
            "unknown search --mode {other:?} (expected chain-exhaustive, chain-sa, lane-sa, perm-sa, file-batch)"
        )),
    }
}

// =========================================================================
// Mode 1: Exact parallel exhaustive open-chain search (`chain-exhaustive`)
// =========================================================================

fn run_chain_exhaustive(cfg: &SearchConfig) -> Result<(), String> {
    let r = cfg.r_windows;
    if r < 2 || r > 18 {
        return Err(format!("--r must be in 2..=18 for chain-exhaustive, got {r}"));
    }
    if cfg.delay_max < cfg.delay_min {
        return Err("delay_max < delay_min".into());
    }
    let n_perms =
        factorial_u64(r - 1).ok_or_else(|| format!("(r-1)! overflows u64 for r={r}"))?;
    let n_dirs: u64 = if cfg.all_up {
        1
    } else {
        1u64.checked_shl(r as u32).ok_or("2^r overflow")?
    };
    let n_delays = (cfg.delay_max - cfg.delay_min + 1) as u64;
    let total_space = n_perms
        .checked_mul(n_dirs)
        .and_then(|v| v.checked_mul(n_delays))
        .ok_or("search space overflows u64; use --mode chain-sa instead")?;

    let mut init_cp = CheckpointData::default();
    if cfg.resume {
        if let Some(ref p) = cfg.checkpoint {
            if p.exists() {
                init_cp = load_checkpoint(p)?;
                eprintln!(
                    "[resume] loaded {} (cursor={}/{total_space}, best={:?})",
                    p.display(),
                    init_cp.cursor,
                    init_cp.best_exact
                );
            }
        }
    }

    let start_cursor = init_cp.cursor.min(total_space);
    let cursor = AtomicU64::new(start_cursor);
    let total_evals = AtomicU64::new(init_cp.total_evals);
    let exact_evals = AtomicU64::new(init_cp.exact_evals);
    let stop_flag = AtomicBool::new(false);
    let nthreads = cfg.threads.max(1);
    let active_workers = AtomicUsize::new(nthreads);

    struct BestState {
        best_exact: Option<BigRat>,
        best_fast: f64,
        best_spec: String,
        best_lane_text: String,
    }
    let best_mtx = Mutex::new(BestState {
        best_exact: init_cp.best_exact.clone(),
        best_fast: init_cp.best_fast.unwrap_or_else(|| cfg.goal.init_f64()),
        best_spec: init_cp.best_spec.clone(),
        best_lane_text: init_cp.best_lane_text.clone(),
    });

    let t0 = Instant::now();
    let prev_secs = init_cp.elapsed_prev_secs;
    let init_evals = init_cp.total_evals;
    let prob_str = if cfg.odd { "odd" } else { "#34" };
    println!(
        "[chain-exhaustive] r={r} dirs={} delays={}..={} space={total_space} prob={prob_str} goal={} threads={} exact_all={}",
        if cfg.all_up { "all-up" } else { "free(+-1)" },
        cfg.delay_min,
        cfg.delay_max,
        cfg.goal.as_str(),
        nthreads,
        cfg.exact_all
    );

    let fast_m = if cfg.fast_m > 0 { cfg.fast_m } else { 20 };

    std::thread::scope(|sc| {
        let stop_mon = &stop_flag;
        let cur_mon = &cursor;
        let eval_mon = &total_evals;
        let ex_mon = &exact_evals;
        let best_mon = &best_mtx;
        let act_mon = &active_workers;
        sc.spawn(move || {
            let mut last_rep = Instant::now();
            let mut last_save = Instant::now();
            while act_mon.load(Ordering::Relaxed) > 0 {
                std::thread::sleep(Duration::from_millis(100));
                let elapsed = t0.elapsed().as_secs();
                if cfg.time_limit_secs > 0 && elapsed >= cfg.time_limit_secs {
                    stop_mon.store(true, Ordering::Relaxed);
                }
                if cfg.report_every_secs > 0
                    && last_rep.elapsed().as_secs() >= cfg.report_every_secs
                {
                    last_rep = Instant::now();
                    let ev = eval_mon.load(Ordering::Relaxed);
                    let ex = ex_mon.load(Ordering::Relaxed);
                    let cur = cur_mon.load(Ordering::Relaxed).min(total_space);
                    let rate = (ev.saturating_sub(init_evals)) as f64
                        / t0.elapsed().as_secs_f64().max(1e-6);
                    let guard = best_mon.lock().unwrap();
                    let bstr = match &guard.best_exact {
                        Some(br) => fmt_rat(br, cfg),
                        None => format!("fast={:.6}", guard.best_fast),
                    };
                    println!(
                        "[{:>6}s] progress={cur}/{total_space} ({:.2}%) evals={ev} exact={ex} rate={rate:.1}/s best={bstr}",
                        prev_secs + elapsed,
                        100.0 * cur as f64 / total_space.max(1) as f64
                    );
                }
                if cfg.save_every_secs > 0
                    && last_save.elapsed().as_secs() >= cfg.save_every_secs
                {
                    last_save = Instant::now();
                    if let Some(ref cp_path) = cfg.checkpoint {
                        let guard = best_mon.lock().unwrap();
                        let snap = CheckpointData {
                            elapsed_prev_secs: prev_secs + elapsed,
                            total_evals: eval_mon.load(Ordering::Relaxed),
                            exact_evals: ex_mon.load(Ordering::Relaxed),
                            cursor: cur_mon.load(Ordering::Relaxed).min(total_space),
                            best_fast: Some(guard.best_fast),
                            best_exact: guard.best_exact.clone(),
                            best_spec: guard.best_spec.clone(),
                            best_lane_text: guard.best_lane_text.clone(),
                        };
                        drop(guard);
                        if let Err(e) = save_checkpoint(cp_path, cfg, &snap) {
                            eprintln!("[warn] checkpoint save failed: {e}");
                        }
                    }
                }
            }
        });

        for _ in 0..nthreads {
            let stop_ref = &stop_flag;
            let cur_ref = &cursor;
            let eval_ref = &total_evals;
            let ex_ref = &exact_evals;
            let best_ref = &best_mtx;
            let act_ref = &active_workers;
            sc.spawn(move || {
                let mut order = Vec::with_capacity(r);
                let mut dirs = vec![1i64; r];
                let mut bit = BitsetScratch::default();
                let mut local_evals = 0u64;
                let mut local_exact = 0u64;
                let batch = 4u64;

                while !stop_ref.load(Ordering::Relaxed) {
                    let base = cur_ref.fetch_add(batch, Ordering::Relaxed);
                    if base >= total_space {
                        break;
                    }
                    let end = (base + batch).min(total_space);
                    for mut id in base..end {
                        if stop_ref.load(Ordering::Relaxed) {
                            break;
                        }
                        if cfg.max_iters > 0
                            && eval_ref.load(Ordering::Relaxed) + local_evals >= cfg.max_iters
                        {
                            stop_ref.store(true, Ordering::Relaxed);
                            break;
                        }
                        let d_off = (id % n_delays) as i64;
                        id /= n_delays;
                        let dir_mask = id % n_dirs;
                        id /= n_dirs;
                        let perm_idx = id;

                        let delay = cfg.delay_min + d_off;
                        decode_cyclic_perm(r, perm_idx, &mut order);
                        if cfg.all_up {
                            dirs.fill(1);
                        } else {
                            for j in 0..r {
                                dirs[j] = if ((dir_mask >> j) & 1) == 0 { 1 } else { -1 };
                            }
                        }
                        let il = window_walk(&order, &dirs);
                        local_evals += 1;

                        let do_exact = if cfg.exact_all {
                            true
                        } else {
                            let p = chain_perm(&il, delay, fast_m);
                            let n = p.len();
                            let s = bit.count_sums(&p, cfg.odd);
                            let ratio = s as f64 / (n * n) as f64;
                            let guard = best_ref.lock().unwrap();
                            let margin = 0.008;
                            if !guard.best_fast.is_finite() {
                                true
                            } else {
                                match cfg.goal {
                                    Goal::Min => ratio <= guard.best_fast + margin,
                                    Goal::Max => ratio >= guard.best_fast - margin,
                                }
                            }
                        };

                        if do_exact {
                            if let Ok(c) = chain_constant(&il, delay, cfg.odd, 1) {
                                local_exact += 1;
                                let mut guard = best_ref.lock().unwrap();
                                let improved = match &guard.best_exact {
                                    None => true,
                                    Some(prev) => cfg.goal.is_better_rat(&c, prev),
                                };
                                if improved {
                                    let fval = c.to_f64();
                                    let lspec = format_lanes(&il);
                                    let btxt = format_lane_text(&chain_blocks(&il, delay));
                                    guard.best_exact = Some(c.clone());
                                    guard.best_fast = fval;
                                    guard.best_spec = format!(
                                        "order={order:?} dirs={dirs:?} delay={delay} lanes={lspec}"
                                    );
                                    guard.best_lane_text = btxt.clone();
                                    println!(
                                        "[NEW BEST {:>5}s] {} | {} | --lanes \"{lspec}\" --delay {delay}",
                                        prev_secs + t0.elapsed().as_secs(),
                                        fmt_rat(&c, cfg),
                                        guard.best_spec
                                    );
                                    if let Some(ref dir) = cfg.out_best {
                                        let _ = atomic_write_file(
                                            &dir.join("best_latest.txt"),
                                            &btxt,
                                        );
                                    }
                                }
                            }
                        }
                        if local_evals >= 32 {
                            eval_ref.fetch_add(local_evals, Ordering::Relaxed);
                            ex_ref.fetch_add(local_exact, Ordering::Relaxed);
                            local_evals = 0;
                            local_exact = 0;
                        }
                    }
                }
                if local_evals > 0 {
                    eval_ref.fetch_add(local_evals, Ordering::Relaxed);
                    ex_ref.fetch_add(local_exact, Ordering::Relaxed);
                }
                act_ref.fetch_sub(1, Ordering::Relaxed);
            });
        }
    });

    let elapsed = t0.elapsed();
    let ev = total_evals.load(Ordering::Relaxed);
    let ex = exact_evals.load(Ordering::Relaxed);
    let cur = cursor.load(Ordering::Relaxed).min(total_space);
    let guard = best_mtx.lock().unwrap();
    if let Some(ref cp_path) = cfg.checkpoint {
        let snap = CheckpointData {
            elapsed_prev_secs: prev_secs + elapsed.as_secs(),
            total_evals: ev,
            exact_evals: ex,
            cursor: cur,
            best_fast: Some(guard.best_fast),
            best_exact: guard.best_exact.clone(),
            best_spec: guard.best_spec.clone(),
            best_lane_text: guard.best_lane_text.clone(),
        };
        save_checkpoint(cp_path, cfg, &snap)?;
    }
    let bstr = match &guard.best_exact {
        Some(br) => fmt_rat(br, cfg),
        None => "none".into(),
    };
    println!(
        "[DONE {:.2}s] cursor={cur}/{total_space} evals={ev} exact={ex} ({:.1}/s) BEST={bstr} ({})",
        elapsed.as_secs_f64(),
        (ev.saturating_sub(init_evals)) as f64 / elapsed.as_secs_f64().max(1e-6),
        guard.best_spec
    );
    Ok(())
}

// =========================================================================
// Mode 2: Parallel multi-temperature Open-Chain SA (`chain-sa`)
// =========================================================================

fn run_chain_sa(cfg: &SearchConfig) -> Result<(), String> {
    let r = cfg.r_windows;
    if r < 3 {
        return Err(format!("--r must be >= 3 for chain-sa, got {r}"));
    }
    let mut init_cp = CheckpointData::default();
    if cfg.resume {
        if let Some(ref p) = cfg.checkpoint {
            if p.exists() {
                init_cp = load_checkpoint(p)?;
                eprintln!("[resume] loaded {} (best={:?})", p.display(), init_cp.best_exact);
            }
        }
    }

    let nthreads = cfg.threads.max(1);
    let fast_m = if cfg.fast_m > 0 {
        cfg.fast_m
    } else {
        (160 / (2 * r as i64)).clamp(12, 32)
    };
    let stop_flag = AtomicBool::new(false);
    let active_workers = AtomicUsize::new(nthreads);
    let total_evals = AtomicU64::new(init_cp.total_evals);
    let exact_evals = AtomicU64::new(init_cp.exact_evals);

    struct BestState {
        best_fast: f64,
        best_exact: Option<BigRat>,
        best_spec: String,
        best_lane_text: String,
    }
    let best_mtx = Mutex::new(BestState {
        best_fast: init_cp.best_fast.unwrap_or_else(|| cfg.goal.init_f64()),
        best_exact: init_cp.best_exact.clone(),
        best_spec: init_cp.best_spec.clone(),
        best_lane_text: init_cp.best_lane_text.clone(),
    });

    let t0 = Instant::now();
    let prev_secs = init_cp.elapsed_prev_secs;
    let init_evals = init_cp.total_evals;
    println!(
        "[chain-sa] r={r} dirs={} delays={}..={} fast_m={fast_m} prob={} goal={} threads={} T=[{:.1e},{:.1e}]",
        if cfg.all_up { "all-up" } else { "free(+-1)" },
        cfg.delay_min,
        cfg.delay_max,
        if cfg.odd { "odd" } else { "#34" },
        cfg.goal.as_str(),
        nthreads,
        cfg.temp_min,
        cfg.temp_max
    );

    std::thread::scope(|sc| {
        let stop_mon = &stop_flag;
        let eval_mon = &total_evals;
        let ex_mon = &exact_evals;
        let best_mon = &best_mtx;
        let act_mon = &active_workers;
        sc.spawn(move || {
            let mut last_rep = Instant::now();
            let mut last_save = Instant::now();
            while act_mon.load(Ordering::Relaxed) > 0 {
                std::thread::sleep(Duration::from_millis(100));
                let elapsed = t0.elapsed().as_secs();
                if cfg.time_limit_secs > 0 && elapsed >= cfg.time_limit_secs {
                    stop_mon.store(true, Ordering::Relaxed);
                }
                if cfg.report_every_secs > 0
                    && last_rep.elapsed().as_secs() >= cfg.report_every_secs
                {
                    last_rep = Instant::now();
                    let ev = eval_mon.load(Ordering::Relaxed);
                    let ex = ex_mon.load(Ordering::Relaxed);
                    let rate = (ev.saturating_sub(init_evals)) as f64
                        / t0.elapsed().as_secs_f64().max(1e-6);
                    let guard = best_mon.lock().unwrap();
                    let bstr = match &guard.best_exact {
                        Some(br) => fmt_rat(br, cfg),
                        None => format!("fast={:.6}", guard.best_fast),
                    };
                    println!(
                        "[{:>6}s] evals={ev} exact={ex} rate={rate:.1}/s best_fast={:.6} best_exact={bstr}",
                        prev_secs + elapsed,
                        guard.best_fast
                    );
                }
                if cfg.save_every_secs > 0
                    && last_save.elapsed().as_secs() >= cfg.save_every_secs
                {
                    last_save = Instant::now();
                    if let Some(ref cp_path) = cfg.checkpoint {
                        let guard = best_mon.lock().unwrap();
                        let snap = CheckpointData {
                            elapsed_prev_secs: prev_secs + elapsed,
                            total_evals: eval_mon.load(Ordering::Relaxed),
                            exact_evals: ex_mon.load(Ordering::Relaxed),
                            cursor: 0,
                            best_fast: Some(guard.best_fast),
                            best_exact: guard.best_exact.clone(),
                            best_spec: guard.best_spec.clone(),
                            best_lane_text: guard.best_lane_text.clone(),
                        };
                        drop(guard);
                        let _ = save_checkpoint(cp_path, cfg, &snap);
                    }
                }
            }
        });

        for tid in 0..nthreads {
            let stop_ref = &stop_flag;
            let eval_ref = &total_evals;
            let ex_ref = &exact_evals;
            let best_ref = &best_mtx;
            let act_ref = &active_workers;
            sc.spawn(move || {
                let mut rng = Rng::seed_from_u64(cfg.seed ^ ((tid as u64 + 1) * 0x9e3779b97f4a7c15));
                let temp = replica_temp(tid, nthreads, cfg.temp_min, cfg.temp_max);
                let mut bit = BitsetScratch::default();

                let mut order: Vec<usize> = (0..r).collect();
                for i in (2..r).rev() {
                    let j = 1 + rng.gen_range(i);
                    order.swap(i, j);
                }
                let mut dirs: Vec<i64> = if cfg.all_up {
                    vec![1; r]
                } else {
                    (0..r)
                        .map(|_| if (rng.next_u64() & 1) == 0 { 1 } else { -1 })
                        .collect()
                };
                let d_span = (cfg.delay_max - cfg.delay_min + 1).max(1) as usize;
                let mut delay = cfg.delay_min + rng.gen_range(d_span) as i64;

                let eval_fast = |ord: &[usize], dr: &[i64], del: i64, b: &mut BitsetScratch| -> f64 {
                    let il = window_walk(ord, dr);
                    let p = chain_perm(&il, del, fast_m);
                    let n = p.len();
                    b.count_sums(&p, cfg.odd) as f64 / (n * n) as f64
                };

                let mut cur_score = eval_fast(&order, &dirs, delay, &mut bit);
                let mut local_evals = 0u64;
                let mut local_exact = 0u64;
                let mut step_in_chain = 0u64;

                while !stop_ref.load(Ordering::Relaxed) {
                    if cfg.max_iters > 0
                        && eval_ref.load(Ordering::Relaxed) + local_evals >= cfg.max_iters
                    {
                        stop_ref.store(true, Ordering::Relaxed);
                        break;
                    }
                    let mut next_order = order.clone();
                    let mut next_dirs = dirs.clone();
                    let mut next_delay = delay;

                    let mv = rng.gen_range(100);
                    if mv < 55 {
                        // Swap two windows (keep order[0] = 0)
                        let a = 1 + rng.gen_range(r - 1);
                        let mut b = 1 + rng.gen_range(r - 1);
                        if b == a {
                            b = 1 + ((a) % (r - 1));
                        }
                        next_order.swap(a, b);
                    } else if mv < 80 {
                        // 2-opt reverse slice in 1..r
                        let a = 1 + rng.gen_range(r - 1);
                        let b = 1 + rng.gen_range(r - 1);
                        let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
                        next_order[lo..=hi].reverse();
                    } else if !cfg.all_up && mv < 95 {
                        let a = rng.gen_range(r);
                        next_dirs[a] = -next_dirs[a];
                    } else if d_span > 1 {
                        next_delay = cfg.delay_min + rng.gen_range(d_span) as i64;
                    } else if !cfg.all_up {
                        let a = rng.gen_range(r);
                        next_dirs[a] = -next_dirs[a];
                    } else {
                        let a = 1 + rng.gen_range(r - 1);
                        let b = 1 + rng.gen_range(r - 1);
                        next_order.swap(a, b);
                    }

                    let new_score = eval_fast(&next_order, &next_dirs, next_delay, &mut bit);
                    local_evals += 1;
                    step_in_chain += 1;

                    let delta = cfg.goal.delta_for_sa(new_score, cur_score);
                    if delta >= 0.0 || rng.next_f64() < (delta / temp).exp() {
                        order = next_order;
                        dirs = next_dirs;
                        delay = next_delay;
                        cur_score = new_score;

                        let trigger_exact = {
                            let guard = best_ref.lock().unwrap();
                            cfg.goal.is_better_f64(cur_score, guard.best_fast)
                                || cfg
                                    .exact_threshold
                                    .map(|th| cfg.goal.is_better_f64(cur_score, th))
                                    .unwrap_or(false)
                        };
                        if trigger_exact {
                            let il = window_walk(&order, &dirs);
                            if let Ok(c) = chain_constant(&il, delay, cfg.odd, 1) {
                                local_exact += 1;
                                let mut guard = best_ref.lock().unwrap();
                                if cfg.goal.is_better_f64(cur_score, guard.best_fast) {
                                    guard.best_fast = cur_score;
                                }
                                let exact_imp = match &guard.best_exact {
                                    None => true,
                                    Some(prev) => cfg.goal.is_better_rat(&c, prev),
                                };
                                if exact_imp {
                                    let lspec = format_lanes(&il);
                                    let btxt = format_lane_text(&chain_blocks(&il, delay));
                                    guard.best_exact = Some(c.clone());
                                    guard.best_spec = format!(
                                        "order={order:?} dirs={dirs:?} delay={delay} lanes={lspec}"
                                    );
                                    guard.best_lane_text = btxt.clone();
                                    println!(
                                        "[NEW BEST {:>5}s T={tid}] {} (fast={cur_score:.6}) | --lanes \"{lspec}\" --delay {delay}",
                                        prev_secs + t0.elapsed().as_secs(),
                                        fmt_rat(&c, cfg)
                                    );
                                    if let Some(ref dir) = cfg.out_best {
                                        let _ = atomic_write_file(
                                            &dir.join("best_latest.txt"),
                                            &btxt,
                                        );
                                    }
                                }
                            }
                        }
                    }

                    // Periodic random restart on hottest replicas to escape deep basins
                    if step_in_chain % 50_000 == 0 && tid >= nthreads / 2 {
                        for i in (2..r).rev() {
                            let j = 1 + rng.gen_range(i);
                            order.swap(i, j);
                        }
                        if !cfg.all_up {
                            for d in &mut dirs {
                                *d = if (rng.next_u64() & 1) == 0 { 1 } else { -1 };
                            }
                        }
                        cur_score = eval_fast(&order, &dirs, delay, &mut bit);
                    }

                    if local_evals >= 256 {
                        eval_ref.fetch_add(local_evals, Ordering::Relaxed);
                        ex_ref.fetch_add(local_exact, Ordering::Relaxed);
                        local_evals = 0;
                        local_exact = 0;
                    }
                }

                if local_evals > 0 {
                    eval_ref.fetch_add(local_evals, Ordering::Relaxed);
                    ex_ref.fetch_add(local_exact, Ordering::Relaxed);
                }
                act_ref.fetch_sub(1, Ordering::Relaxed);
            });
        }
    });

    let elapsed = t0.elapsed();
    let ev = total_evals.load(Ordering::Relaxed);
    let ex = exact_evals.load(Ordering::Relaxed);
    let guard = best_mtx.lock().unwrap();
    if let Some(ref cp_path) = cfg.checkpoint {
        let snap = CheckpointData {
            elapsed_prev_secs: prev_secs + elapsed.as_secs(),
            total_evals: ev,
            exact_evals: ex,
            cursor: 0,
            best_fast: Some(guard.best_fast),
            best_exact: guard.best_exact.clone(),
            best_spec: guard.best_spec.clone(),
            best_lane_text: guard.best_lane_text.clone(),
        };
        save_checkpoint(cp_path, cfg, &snap)?;
    }
    let bstr = match &guard.best_exact {
        Some(br) => fmt_rat(br, cfg),
        None => format!("fast={:.6}", guard.best_fast),
    };
    println!(
        "[DONE {:.2}s] evals={ev} exact={ex} ({:.1}/s) BEST={bstr} ({})",
        elapsed.as_secs_f64(),
        (ev.saturating_sub(init_evals)) as f64 / elapsed.as_secs_f64().max(1e-6),
        guard.best_spec
    );
    Ok(())
}

// =========================================================================
// Mode 3: General Lane-Design SA (`lane-sa`)
// =========================================================================

fn lane_parity(lane: (i64, i64, i64)) -> i64 {
    // Parity when `a` and `c` are even (standard 5:3 lanes), else -1
    if (lane.0 & 1) == 0 && (lane.2 & 1) == 0 {
        lane.1.rem_euclid(2)
    } else {
        -1
    }
}

fn block_parity(bl: &Block) -> i64 {
    if bl.is_empty() {
        return -1;
    }
    let p0 = lane_parity(bl[0]);
    if p0 < 0 {
        return -1;
    }
    if bl.iter().all(|&l| lane_parity(l) == p0) {
        p0
    } else {
        -1
    }
}

/// Apply one bijection-preserving & `sum(c) == 0`-preserving random move to `blocks`.
/// The flat pair-sum shape: every block has an even number of lanes, and each pair of consecutive lanes (2t, 2t + 1)
/// has a1 + a2 = N (the total number of lanes) and c1 + c2 = 0, so its two values sum to n + (b1 + b2).
pub fn is_flat_shape(blocks: &[Block]) -> bool {
    let n_lanes: i64 = blocks.iter().map(|b| b.len() as i64).sum();
    blocks.iter().all(|b| {
        b.len() % 2 == 0
            && b.chunks(2).all(|p| p[0].0 + p[1].0 == n_lanes && p[0].2 + p[1].2 == 0)
    })
}

fn mutate_lane_blocks(blocks: &mut Vec<Block>, rng: &mut Rng, keep_parity: bool) -> bool {
    let nb = blocks.len();
    if nb == 0 {
        return false;
    }
    let mv = rng.gen_range(100);
    if mv < 35 {
        // Move 1: swap two lanes within a random block
        let bi = rng.gen_range(nb);
        let k = blocks[bi].len();
        if k < 2 {
            return false;
        }
        let i = rng.gen_range(k);
        let mut j = rng.gen_range(k);
        if j == i {
            j = (i + 1) % k;
        }
        blocks[bi].swap(i, j);
        true
    } else if mv < 55 {
        // Move 2: paired opposite-slope direction flip inside a block:
        // (a, b, c) -> (a + c, b - c, -c) reverses the exact same set of values!
        let bi = rng.gen_range(nb);
        let bl = &mut blocks[bi];
        let k = bl.len();
        if k < 2 {
            return false;
        }
        let i = rng.gen_range(k);
        let c_i = bl[i].2;
        if c_i == 0 {
            return false;
        }
        // Find a partner j with c_j == -c_i
        let mut cands = Vec::new();
        for j in 0..k {
            if j != i && bl[j].2 == -c_i {
                cands.push(j);
            }
        }
        if cands.is_empty() {
            return false;
        }
        let j = cands[rng.gen_range(cands.len())];
        let (a1, b1, c1) = bl[i];
        let (a2, b2, c2) = bl[j];
        bl[i] = (a1 + c1, b1 - c1, -c1);
        bl[j] = (a2 + c2, b2 - c2, -c2);
        true
    } else if mv < 75 && nb >= 2 {
        // Move 3: cross-block swap of two lanes with identical slope `c`
        let b1 = rng.gen_range(nb);
        let mut b2 = rng.gen_range(nb);
        if b2 == b1 {
            b2 = (b1 + 1) % nb;
        }
        if blocks[b1].is_empty() || blocks[b2].is_empty() {
            return false;
        }
        let i = rng.gen_range(blocks[b1].len());
        let target_c = blocks[b1][i].2;
        let target_p = lane_parity(blocks[b1][i]);
        let mut cands = Vec::new();
        for j in 0..blocks[b2].len() {
            if blocks[b2][j].2 == target_c
                && (!keep_parity || target_p < 0 || lane_parity(blocks[b2][j]) == target_p)
            {
                cands.push(j);
            }
        }
        if cands.is_empty() {
            return false;
        }
        let j = cands[rng.gen_range(cands.len())];
        let tmp = blocks[b1][i];
        blocks[b1][i] = blocks[b2][j];
        blocks[b2][j] = tmp;
        true
    } else if mv < 88 && nb >= 2 {
        // Move 4: swap two blocks
        let b1 = rng.gen_range(nb);
        let mut b2 = rng.gen_range(nb);
        if b2 == b1 {
            b2 = (b1 + 1) % nb;
        }
        if keep_parity {
            let p1 = block_parity(&blocks[b1]);
            let p2 = block_parity(&blocks[b2]);
            if p1 >= 0 && p2 >= 0 && p1 != p2 {
                return false;
            }
        }
        blocks.swap(b1, b2);
        true
    } else if mv < 95 {
        // Move 5: reverse lane order inside a block
        let bi = rng.gen_range(nb);
        if blocks[bi].len() < 2 {
            return false;
        }
        blocks[bi].reverse();
        true
    } else if nb >= 2 {
        // Move 6: swap an opposite-slope pair across two blocks
        let b1 = rng.gen_range(nb);
        let mut b2 = rng.gen_range(nb);
        if b2 == b1 {
            b2 = (b1 + 1) % nb;
        }
        if keep_parity {
            let p1 = block_parity(&blocks[b1]);
            let p2 = block_parity(&blocks[b2]);
            if p1 >= 0 && p2 >= 0 && p1 != p2 {
                return false;
            }
        }
        let find_opp_pair = |bl: &Block, r: &mut Rng| -> Option<(usize, usize)> {
            if bl.len() < 2 {
                return None;
            }
            let i = r.gen_range(bl.len());
            let ci = bl[i].2;
            let mut cs = Vec::new();
            for j in 0..bl.len() {
                if j != i && bl[j].2 == -ci {
                    cs.push(j);
                }
            }
            if cs.is_empty() {
                None
            } else {
                Some((i, cs[r.gen_range(cs.len())]))
            }
        };
        if let (Some((i1, j1)), Some((i2, j2))) =
            (find_opp_pair(&blocks[b1], rng), find_opp_pair(&blocks[b2], rng))
        {
            let p1a = blocks[b1][i1];
            let p1b = blocks[b1][j1];
            let p2a = blocks[b2][i2];
            let p2b = blocks[b2][j2];
            blocks[b1][i1] = p2a;
            blocks[b1][j1] = p2b;
            blocks[b2][i2] = p1a;
            blocks[b2][j2] = p1b;
            true
        } else {
            false
        }
    } else {
        false
    }
}

fn run_lane_sa(cfg: &SearchConfig) -> Result<(), String> {
    let mut seed_blocks = if let Some(ref f) = cfg.seed_file {
        load_lane_file(f)?
    } else if let Some(ref nm) = cfg.seed_design {
        builtin_blocks(nm)?
    } else {
        builtin_blocks("best1")?
    };

    let mut init_cp = CheckpointData::default();
    if cfg.resume {
        if let Some(ref p) = cfg.checkpoint {
            if p.exists() {
                init_cp = load_checkpoint(p)?;
                if !init_cp.best_lane_text.trim().is_empty() {
                    if let Ok(bl) = parse_lane_text(&init_cp.best_lane_text) {
                        seed_blocks = bl;
                    }
                }
                eprintln!(
                    "[resume] loaded {} (best_exact={:?})",
                    p.display(),
                    init_cp.best_exact
                );
            }
        }
    }

    let n_lanes: usize = seed_blocks.iter().map(|b| b.len()).sum();
    let fast_m = if cfg.fast_m > 0 {
        cfg.fast_m
    } else {
        (256 / n_lanes as i64).clamp(6, 40)
    };
    let fast_m2 = cfg.fast_m2;

    // Evaluate initial seed exactly
    let seed_exact = class_design_mod3(&seed_blocks, cfg.m_mod_3, cfg.odd, "seed")
        .and_then(|d| evaluate_design(&d, 0, cfg.threads))
        .map(|(c, _, _)| c)
        .ok();

    let mut init_bit = BitsetScratch::default();
    let score_blocks = |bl: &[Block], b: &mut BitsetScratch| -> f64 {
        let p1 = build_perm(bl, fast_m, None);
        let n1 = p1.len();
        let s1 = b.count_sums(&p1, cfg.odd);
        if fast_m2 > fast_m {
            let p2 = build_perm(bl, fast_m2, None);
            let n2 = p2.len();
            let s2 = b.count_sums(&p2, cfg.odd);
            (s2 as f64 - s1 as f64) / ((n2 * n2) as f64 - (n1 * n1) as f64)
        } else {
            s1 as f64 / (n1 * n1) as f64
        }
    };
    let seed_fast = score_blocks(&seed_blocks, &mut init_bit);

    let nthreads = cfg.threads.max(1);
    let stop_flag = AtomicBool::new(false);
    let active_workers = AtomicUsize::new(nthreads);
    let total_evals = AtomicU64::new(init_cp.total_evals);
    let exact_evals = AtomicU64::new(init_cp.exact_evals);

    struct BestState {
        best_fast: f64,
        best_exact: Option<BigRat>,
        best_lane_text: String,
    }
    let best_exact_init = match (init_cp.best_exact.clone(), seed_exact.clone()) {
        (Some(a), Some(b)) => Some(if cfg.goal.is_better_rat(&a, &b) { a } else { b }),
        (Some(a), None) => Some(a),
        (None, b) => b,
    };
    let best_fast_init = match init_cp.best_fast {
        Some(f) if cfg.goal.is_better_f64(f, seed_fast) => f,
        _ => seed_fast,
    };
    let best_mtx = Mutex::new(BestState {
        best_fast: best_fast_init,
        best_exact: best_exact_init.clone(),
        best_lane_text: format_lane_text(&seed_blocks),
    });

    let t0 = Instant::now();
    let prev_secs = init_cp.elapsed_prev_secs;
    let init_evals = init_cp.total_evals;
    println!(
        "[lane-sa] lanes={n_lanes} blocks={} fast_m={fast_m}{} prob={} goal={} keep_parity={} keep_flat={} threads={} seed_fast={seed_fast:.6} seed_exact={}",
        seed_blocks.len(),
        if fast_m2 > fast_m {
            format!("..{fast_m2}")
        } else {
            String::new()
        },
        if cfg.odd { "odd" } else { "#34" },
        cfg.goal.as_str(),
        cfg.keep_parity,
        cfg.keep_flat,
        nthreads,
        best_exact_init
            .as_ref()
            .map(|r| fmt_rat(r, cfg))
            .unwrap_or_else(|| "n/a".into())
    );

    std::thread::scope(|sc| {
        let stop_mon = &stop_flag;
        let eval_mon = &total_evals;
        let ex_mon = &exact_evals;
        let best_mon = &best_mtx;
        let act_mon = &active_workers;
        sc.spawn(move || {
            let mut last_rep = Instant::now();
            let mut last_save = Instant::now();
            while act_mon.load(Ordering::Relaxed) > 0 {
                std::thread::sleep(Duration::from_millis(100));
                let elapsed = t0.elapsed().as_secs();
                if cfg.time_limit_secs > 0 && elapsed >= cfg.time_limit_secs {
                    stop_mon.store(true, Ordering::Relaxed);
                }
                if cfg.report_every_secs > 0
                    && last_rep.elapsed().as_secs() >= cfg.report_every_secs
                {
                    last_rep = Instant::now();
                    let ev = eval_mon.load(Ordering::Relaxed);
                    let ex = ex_mon.load(Ordering::Relaxed);
                    let rate = (ev.saturating_sub(init_evals)) as f64
                        / t0.elapsed().as_secs_f64().max(1e-6);
                    let guard = best_mon.lock().unwrap();
                    let bstr = guard
                        .best_exact
                        .as_ref()
                        .map(|r| fmt_rat(r, cfg))
                        .unwrap_or_else(|| "n/a".into());
                    println!(
                        "[{:>6}s] evals={ev} exact={ex} rate={rate:.1}/s best_fast={:.6} best_exact={bstr}",
                        prev_secs + elapsed,
                        guard.best_fast
                    );
                }
                if cfg.save_every_secs > 0
                    && last_save.elapsed().as_secs() >= cfg.save_every_secs
                {
                    last_save = Instant::now();
                    if let Some(ref cp_path) = cfg.checkpoint {
                        let guard = best_mon.lock().unwrap();
                        let snap = CheckpointData {
                            elapsed_prev_secs: prev_secs + elapsed,
                            total_evals: eval_mon.load(Ordering::Relaxed),
                            exact_evals: ex_mon.load(Ordering::Relaxed),
                            cursor: 0,
                            best_fast: Some(guard.best_fast),
                            best_exact: guard.best_exact.clone(),
                            best_spec: format!("lanes={n_lanes}"),
                            best_lane_text: guard.best_lane_text.clone(),
                        };
                        drop(guard);
                        let _ = save_checkpoint(cp_path, cfg, &snap);
                    }
                }
            }
        });

        for tid in 0..nthreads {
            let stop_ref = &stop_flag;
            let eval_ref = &total_evals;
            let ex_ref = &exact_evals;
            let best_ref = &best_mtx;
            let act_ref = &active_workers;
            let init_bl = seed_blocks.clone();
            sc.spawn(move || {
                let mut rng = Rng::seed_from_u64(cfg.seed ^ ((tid as u64 + 1) * 0x517cc1b727220a95));
                let temp = replica_temp(tid, nthreads, cfg.temp_min, cfg.temp_max);
                let mut bit = BitsetScratch::default();
                let mut seen_perm: Vec<u32> = Vec::new();
                let mut stamp = 1u32;

                let mut cur = init_bl;
                // Diversify replicas slightly at start
                if tid > 0 {
                    for _ in 0..(tid % 8 + 1) {
                        let mut cand = cur.clone();
                        if mutate_lane_blocks(&mut cand, &mut rng, cfg.keep_parity)
                            && (!cfg.keep_flat || is_flat_shape(&cand))
                        {
                            let check_p = build_perm(&cand, 5, None);
                            stamp = stamp.wrapping_add(1).max(1);
                            if is_valid_perm_1_to_n(&check_p, &mut seen_perm, stamp) {
                                cur = cand;
                            }
                        }
                    }
                }
                let mut cur_score = score_blocks(&cur, &mut bit);
                let mut local_evals = 0u64;
                let mut local_exact = 0u64;

                while !stop_ref.load(Ordering::Relaxed) {
                    if cfg.max_iters > 0
                        && eval_ref.load(Ordering::Relaxed) + local_evals >= cfg.max_iters
                    {
                        stop_ref.store(true, Ordering::Relaxed);
                        break;
                    }
                    let mut cand = cur.clone();
                    if !mutate_lane_blocks(&mut cand, &mut rng, cfg.keep_parity) {
                        continue;
                    }
                    if cfg.keep_flat && !is_flat_shape(&cand) {
                        continue;
                    }
                    // Verify bijection at probe m=5 (sub-microsecond)
                    let probe = build_perm(&cand, 5, None);
                    stamp = stamp.wrapping_add(1);
                    if stamp == 0 {
                        seen_perm.fill(0);
                        stamp = 1;
                    }
                    if !is_valid_perm_1_to_n(&probe, &mut seen_perm, stamp) {
                        continue;
                    }

                    let new_score = score_blocks(&cand, &mut bit);
                    local_evals += 1;

                    let delta = cfg.goal.delta_for_sa(new_score, cur_score);
                    if delta >= 0.0 || rng.next_f64() < (delta / temp).exp() {
                        cur = cand;
                        cur_score = new_score;

                        let trigger_exact = {
                            let guard = best_ref.lock().unwrap();
                            cfg.goal.is_better_f64(cur_score, guard.best_fast)
                                || cfg
                                    .exact_threshold
                                    .map(|th| cfg.goal.is_better_f64(cur_score, th))
                                    .unwrap_or(false)
                        };
                        if trigger_exact {
                            if let Ok(d) =
                                class_design_mod3(&cur, cfg.m_mod_3, cfg.odd, "lane_sa")
                            {
                                if let Ok((c, _, _)) = evaluate_design(&d, 0, 1) {
                                    local_exact += 1;
                                    let mut guard = best_ref.lock().unwrap();
                                    if cfg.goal.is_better_f64(cur_score, guard.best_fast) {
                                        guard.best_fast = cur_score;
                                    }
                                    let exact_imp = match &guard.best_exact {
                                        None => true,
                                        Some(prev) => cfg.goal.is_better_rat(&c, prev),
                                    };
                                    if exact_imp {
                                        let btxt = format_lane_text(&cur);
                                        guard.best_exact = Some(c.clone());
                                        guard.best_lane_text = btxt.clone();
                                        println!(
                                            "[NEW BEST {:>5}s T={tid}] {} (fast={cur_score:.6})",
                                            prev_secs + t0.elapsed().as_secs(),
                                            fmt_rat(&c, cfg)
                                        );
                                        if let Some(ref dir) = cfg.out_best {
                                            let fname = format!("best_{:.6}.txt", c.to_f64());
                                            let _ = atomic_write_file(&dir.join(&fname), &btxt);
                                            let _ = atomic_write_file(
                                                &dir.join("best_latest.txt"),
                                                &btxt,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }

                    if local_evals >= 128 {
                        eval_ref.fetch_add(local_evals, Ordering::Relaxed);
                        ex_ref.fetch_add(local_exact, Ordering::Relaxed);
                        local_evals = 0;
                        local_exact = 0;
                    }
                }
                if local_evals > 0 {
                    eval_ref.fetch_add(local_evals, Ordering::Relaxed);
                    ex_ref.fetch_add(local_exact, Ordering::Relaxed);
                }
                act_ref.fetch_sub(1, Ordering::Relaxed);
            });
        }
    });

    let elapsed = t0.elapsed();
    let ev = total_evals.load(Ordering::Relaxed);
    let ex = exact_evals.load(Ordering::Relaxed);
    let guard = best_mtx.lock().unwrap();
    if let Some(ref cp_path) = cfg.checkpoint {
        let snap = CheckpointData {
            elapsed_prev_secs: prev_secs + elapsed.as_secs(),
            total_evals: ev,
            exact_evals: ex,
            cursor: 0,
            best_fast: Some(guard.best_fast),
            best_exact: guard.best_exact.clone(),
            best_spec: format!("lanes={n_lanes}"),
            best_lane_text: guard.best_lane_text.clone(),
        };
        save_checkpoint(cp_path, cfg, &snap)?;
    }
    let bstr = guard
        .best_exact
        .as_ref()
        .map(|r| fmt_rat(r, cfg))
        .unwrap_or_else(|| format!("fast={:.6}", guard.best_fast));
    println!(
        "[DONE {:.2}s] evals={ev} exact={ex} ({:.1}/s) BEST={bstr}",
        elapsed.as_secs_f64(),
        (ev.saturating_sub(init_evals)) as f64 / elapsed.as_secs_f64().max(1e-6)
    );
    Ok(())
}

// =========================================================================
// Mode 4: Raw finite-n permutation SA (`perm-sa`)
// =========================================================================

fn run_perm_sa(cfg: &SearchConfig) -> Result<(), String> {
    let n = cfg.perm_n;
    if n < 4 {
        return Err(format!("--n must be >= 4, got {n}"));
    }
    let nthreads = cfg.threads.max(1);
    let stop_flag = AtomicBool::new(false);
    let active_workers = AtomicUsize::new(nthreads);
    let total_evals = AtomicU64::new(0);

    struct BestPerm {
        score: usize,
        perm: Vec<i64>,
    }
    let init_s = match cfg.goal {
        Goal::Max => 0,
        Goal::Min => usize::MAX,
    };
    let best_mtx = Mutex::new(BestPerm {
        score: init_s,
        perm: Vec::new(),
    });

    let t0 = Instant::now();
    println!(
        "[perm-sa] n={n} prob={} goal={} threads={} T=[{:.1e},{:.1e}]",
        if cfg.odd { "odd" } else { "#34" },
        cfg.goal.as_str(),
        nthreads,
        cfg.temp_min,
        cfg.temp_max
    );

    std::thread::scope(|sc| {
        let stop_mon = &stop_flag;
        let eval_mon = &total_evals;
        let best_mon = &best_mtx;
        let act_mon = &active_workers;
        sc.spawn(move || {
            let mut last_rep = Instant::now();
            while act_mon.load(Ordering::Relaxed) > 0 {
                std::thread::sleep(Duration::from_millis(100));
                let elapsed = t0.elapsed().as_secs();
                if cfg.time_limit_secs > 0 && elapsed >= cfg.time_limit_secs {
                    stop_mon.store(true, Ordering::Relaxed);
                }
                if cfg.report_every_secs > 0
                    && last_rep.elapsed().as_secs() >= cfg.report_every_secs
                {
                    last_rep = Instant::now();
                    let ev = eval_mon.load(Ordering::Relaxed);
                    let rate = ev as f64 / t0.elapsed().as_secs_f64().max(1e-6);
                    let guard = best_mon.lock().unwrap();
                    println!(
                        "[{:>6}s] evals={ev} rate={rate:.1}/s best_S={} (S/n^2={:.6})",
                        elapsed,
                        guard.score,
                        guard.score as f64 / (n * n) as f64
                    );
                }
            }
        });

        for tid in 0..nthreads {
            let stop_ref = &stop_flag;
            let eval_ref = &total_evals;
            let best_ref = &best_mtx;
            let act_ref = &active_workers;
            sc.spawn(move || {
                let mut rng = Rng::seed_from_u64(cfg.seed ^ ((tid as u64 + 1) * 0x2545f4914f6cdd1d));
                let temp = replica_temp(tid, nthreads, cfg.temp_min, cfg.temp_max) * (n * n) as f64;
                let mut bit = BitsetScratch::default();
                let mut cur: Vec<i64> = (1..=(n as i64)).collect();
                for i in (1..n).rev() {
                    let j = rng.gen_range(i + 1);
                    cur.swap(i, j);
                }
                let mut cur_s = bit.count_sums(&cur, cfg.odd);
                let mut local_evals = 0u64;

                while !stop_ref.load(Ordering::Relaxed) {
                    if cfg.max_iters > 0
                        && eval_ref.load(Ordering::Relaxed) + local_evals >= cfg.max_iters
                    {
                        stop_ref.store(true, Ordering::Relaxed);
                        break;
                    }
                    let mv = rng.gen_range(100);
                    let i = rng.gen_range(n);
                    let mut j = rng.gen_range(n);
                    if j == i {
                        j = (i + 1) % n;
                    }
                    let (lo, hi) = if i < j { (i, j) } else { (j, i) };
                    if mv < 65 {
                        cur.swap(lo, hi);
                    } else {
                        cur[lo..=hi].reverse();
                    }
                    let new_s = bit.count_sums(&cur, cfg.odd);
                    local_evals += 1;

                    let delta = cfg.goal.delta_for_sa(new_s as f64, cur_s as f64);
                    let accept = delta >= 0.0 || rng.next_f64() < (delta / temp.max(1e-9)).exp();
                    if accept {
                        cur_s = new_s;
                        let mut guard = best_ref.lock().unwrap();
                        let imp = match cfg.goal {
                            Goal::Max => cur_s > guard.score,
                            Goal::Min => cur_s < guard.score,
                        };
                        if imp {
                            guard.score = cur_s;
                            guard.perm = cur.clone();
                            println!(
                                "[NEW BEST {:>5}s T={tid}] n={n} S={cur_s} (S/n^2={:.6})",
                                t0.elapsed().as_secs(),
                                cur_s as f64 / (n * n) as f64
                            );
                            if let Some(ref dir) = cfg.out_best {
                                let pstr = cur
                                    .iter()
                                    .map(|x| x.to_string())
                                    .collect::<Vec<_>>()
                                    .join(" ");
                                let _ = atomic_write_file(
                                    &dir.join(format!("perm_n{n}_best.txt")),
                                    &format!("{n} {cur_s}: {pstr}\n"),
                                );
                            }
                        }
                    } else {
                        // Undo move in-place (zero allocation!)
                        if mv < 65 {
                            cur.swap(lo, hi);
                        } else {
                            cur[lo..=hi].reverse();
                        }
                    }

                    if local_evals >= 256 {
                        eval_ref.fetch_add(local_evals, Ordering::Relaxed);
                        local_evals = 0;
                    }
                }
                if local_evals > 0 {
                    eval_ref.fetch_add(local_evals, Ordering::Relaxed);
                }
                act_ref.fetch_sub(1, Ordering::Relaxed);
            });
        }
    });

    let elapsed = t0.elapsed();
    let ev = total_evals.load(Ordering::Relaxed);
    let guard = best_mtx.lock().unwrap();
    println!(
        "[DONE {:.2}s] evals={ev} ({:.1}/s) BEST S={} (S/n^2={:.6})",
        elapsed.as_secs_f64(),
        ev as f64 / elapsed.as_secs_f64().max(1e-6),
        guard.score,
        guard.score as f64 / (n * n) as f64
    );
    Ok(())
}

// =========================================================================
// Mode 5: Parallel File / Spec Batch Evaluator (`file-batch`)
// =========================================================================

fn run_file_batch(cfg: &SearchConfig) -> Result<(), String> {
    let mut specs: Vec<String> = Vec::new();
    match &cfg.batch_input {
        Some(path) if path.to_str() != Some("-") => {
            let f = File::open(path)
                .map_err(|e| format!("failed to open {}: {e}", path.display()))?;
            for line in BufReader::new(f).lines() {
                let l = line.map_err(|e| e.to_string())?;
                let t = l.trim();
                if !t.is_empty() && !t.starts_with('#') {
                    specs.push(t.to_string());
                }
            }
        }
        _ => {
            let stdin = io::stdin();
            for line in stdin.lock().lines() {
                let l = line.map_err(|e| e.to_string())?;
                let t = l.trim();
                if !t.is_empty() && !t.starts_with('#') {
                    specs.push(t.to_string());
                }
            }
        }
    }

    let n = specs.len();
    let nthreads = cfg.threads.max(1).min(n.max(1));
    let nxt = AtomicUsize::new(0);
    let mut out_rows: Vec<Option<String>> = vec![None; n];
    let prob = if cfg.odd { "odd" } else { "34" };

    println!("spec,problem,class,numerator,denominator,decimal,level,elapsed_ms,formatted");

    let mut per_t: Vec<Vec<(usize, String)>> = (0..nthreads).map(|_| Vec::new()).collect();
    std::thread::scope(|sc| {
        for slot in &mut per_t {
            let nxt_ref = &nxt;
            let specs_ref = &specs;
            sc.spawn(move || loop {
                let idx = nxt_ref.fetch_add(1, Ordering::Relaxed);
                if idx >= n {
                    break;
                }
                let sp = &specs_ref[idx];
                let t_item = Instant::now();
                let res: Result<BigRat, String> = if let Some(rest) = sp.strip_prefix("lanes:") {
                    let (lspec, del) = match rest.rsplit_once(':') {
                        Some((a, b)) => (a, b.parse::<i64>().unwrap_or(1)),
                        None => (rest, 1),
                    };
                    parse_lanes(lspec).and_then(|il| {
                        if !ilanes_partition(&il) {
                            return Err("lanes do not partition 1..rm".into());
                        }
                        chain_constant(&il, del, cfg.odd, 1)
                    })
                } else if let Some(rest) = sp.strip_prefix("digit:") {
                    let parts: Vec<&str> = rest.split(',').collect();
                    if parts.len() != 2 {
                        Err("expected digit:b,Kp".into())
                    } else {
                        match (parts[0].parse::<usize>(), parts[1].parse::<usize>()) {
                            (Ok(b), Ok(kp)) => digit_constant(b, kp, cfg.odd, 1),
                            _ => Err("bad digit:b,Kp ints".into()),
                        }
                    }
                } else if let Some(nm) = sp.strip_prefix("design:") {
                    builtin_blocks(nm).and_then(|bl| {
                        let d = class_design_mod3(&bl, cfg.m_mod_3, cfg.odd, nm)?;
                        evaluate_design(&d, 0, 1).map(|(c, _, _)| c)
                    })
                } else {
                    load_lane_file(Path::new(sp)).and_then(|bl| {
                        let d = class_design_mod3(&bl, cfg.m_mod_3, cfg.odd, sp)?;
                        evaluate_design(&d, 0, 1).map(|(c, _, _)| c)
                    })
                };
                let ms = t_item.elapsed().as_millis();
                let line = match res {
                    Ok(c) => format!(
                        "\"{sp}\",{prob},{},{},{},{:.8},\"{}\",{ms},\"{}\"",
                        cfg.m_mod_3,
                        c.num,
                        c.den,
                        c.to_f64(),
                        level_str(&c),
                        fmt_rat(&c, cfg)
                    ),
                    Err(e) => format!("\"{sp}\",{prob},{},ERR,ERR,0,\"\",{ms},\"ERR: {e}\"" , cfg.m_mod_3),
                };
                slot.push((idx, line));
            });
        }
    });
    for chunk in per_t {
        for (idx, line) in chunk {
            out_rows[idx] = Some(line);
        }
    }

    for row in out_rows.into_iter().flatten() {
        println!("{row}");
    }
    Ok(())
}

#[cfg(test)]
mod flat_shape_tests {
    use super::is_flat_shape;
    use crate::designs::builtin_blocks;

    #[test]
    fn flat_designs_are_flat_and_staircases_are_not() {
        for name in ["523", "4717", "6277", "two_snakes"] {
            assert!(is_flat_shape(&builtin_blocks(name).unwrap()), "{name} should be flat");
        }
        for name in ["best1", "t4g8"] {
            assert!(!is_flat_shape(&builtin_blocks(name).unwrap()), "{name} is not flat");
        }
    }
}
