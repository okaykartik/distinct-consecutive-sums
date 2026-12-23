//! `e34cells transform` (alias: `e34cells qlattice`): parameterized `q`-lattice, `--action snake`,
//! and rechaining transformations on any shape/design.
//!
//! Four orthogonal sliders (2 exploratory/structural + 2 mathematical proof-oriented):
//!
//!   [Slider 1 — Modulus & scale (for exploring `q` / `q/n`)]
//!     --q-mode first|primes|prime-powers|all|divisors:M|list:q1,q2,...
//!     --q-frac F      (0.0..=1.0, sets q_max = floor(F * n); comma list sweeps `q/n`!)
//!     --q-max Q       (explicit integer cap on q; overrides --q-frac)
//!     --q Q           (shorthand for `--q-mode first --q-max Q`)
//!
//!   [Slider 2 — Swap action & reach (for controlling the move along each `q`-lattice)]
//!     Per-`q` lattice actions:
//!       pull-q | push-q | break-hit | assemble | assemble-pull | sort-asc | sort-desc |
//!       rev-lattice | pair-flat | cluster-left | cluster-right
//!     Global canonical / snake / retention actions (run once per job):
//!       snake (alias to-snake) | snake-q1 (alias full-snake) | snake-odd-even |
//!       flat-canon | eo-stable | eo-flat | random-swaps
//!     --steps K       (max swaps/passes; 0 = run to fixed point / front, or 0 swaps for random-swaps; comma list sweeps!)
//!     --seed S        (deterministic RNG seed for `random-swaps`, default 1)
//!
//!   [Slider 3 — Invariant guard & lattice type (for mathematicians: frozen symmetries)]
//!     --preserve M    (0 = free; M > 0 requires pi[a] == pi[b] (mod M), freezing EVERY prefix sum mod M;
//!                      comma list sweeps, e.g. --preserve 0,2,6,30)
//!     --lattice value|index|prefix0
//!                     value   = slots i with pi[i] % q == 0 (preserves ALL prefix colours mod q!)
//!                     index   = literal periodic positions (i + 1) % q == 0
//!                     prefix0 = slots i whose preceding prefix sum P[i] % q == 0
//!
//!   [Slider 4 — Acceptance / compression gate (for mathematicians: testing monotonicity)]
//!     --accept always|monotone-S|strict-S|dec-S|strict-dec-S|monotone-cap|monotone-moment|window-gt
//!     --windows W     (number of equal windows for `window-gt`, default 4)
//!     --stage-log     (print stage-by-stage holes(lo/hi), ocoll(lo/hi), pair%, Ep3, Op3, ee/oo/mixed, LeanUB(r))
//!
//! Works on all 32 embedded built-in lane designs (`best1`, `4717`, `523`, `6277`, `t4g8`, `record_2phase`,
//! `record_3phase`, `snake`, `two_snakes`, `min53_8`, `min53_16`, `minodd_8`, `agent16`, `phase16_best`, ...),
//! `--digit b,K`, `--lanes SPEC`, `--file LANES`, `--perm PATH`, and extra built-in shapes:
//! `increasing`, `decreasing`, `random:SEED`, `mountain`, `mountain-all`, `tent`, `fstar`, `open-chain`.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::bands;
use crate::designs::{chain_perm, parse_lanes};
use crate::fast_count::{is_valid_perm_1_to_n, BitsetScratch};
use crate::readings::{values, Source};

/// Exact 64-bin profile of `f*` from `synthesis/barrier_above_7_16_N1024.json` (sum = 10^8).
const FSTAR_BINS64: [u64; 64] = [
    8817414, 3673079, 2813816, 2370087, 2087407, 1886900, 1735061, 1614889,
    1516684, 1434311, 1345345, 1223339, 1153334, 983473, 798728, 818821,
    836052, 854355, 868288, 878993, 890006, 900102, 912527, 928960,
    944939, 966405, 993675, 1023294, 1063482, 1122964, 1227020, 1316250,
    1316250, 1227020, 1122964, 1063482, 1023294, 993675, 966405, 944939,
    928960, 912527, 900102, 890006, 878993, 868288, 854355, 836052,
    818821, 798728, 983473, 1153334, 1223339, 1345345, 1434311, 1516684,
    1614889, 1735061, 1886900, 2087407, 2370087, 2813816, 3673079, 8817414,
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum QMode {
    First,
    Primes,
    PrimePowers,
    All,
    Divisors(usize),
    List(Vec<usize>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SwapAction {
    PullQ,
    PushQ,
    BreakHit,
    Assemble,
    AssemblePull,
    SortAsc,
    SortDesc,
    RevLattice,
    PairFlat,
    ClusterLeft,
    ClusterRight,
    /// Canonical `q = 2` split (`{1..m}` on even indices, `{m+1..2m}` on odd) + opposite-sort into exact `1/4` snake.
    Snake,
    /// Full-grid `q = 1` pair-flat directly into exact `1/4` snake `(1, n, 2, n-1, ...)`.
    SnakeQ1,
    /// Sister odd-even `1/4` snake `(1, 2m, 3, 2m-2, ...)` via `q = 2` parity split + opposite-sort.
    SnakeOddEven,
    /// Canonical `T_flat` into the flat/snake family `F_flat` (`pi[2k] + pi[2k+1] = n + 1`, 0 swaps on `F_flat`).
    FlatCanon,
    /// Stable `E || O` parity separation (evens left, odds right, preserving internal order).
    EoStable,
    /// Canonical `E || O_flat` (evens left in order, odds paired to sum `n` on right).
    EoFlat,
    /// Deterministic `k` random transpositions (`--steps k`, `--seed S`) for retention / moat testing.
    RandomSwaps,
}

impl SwapAction {
    pub fn is_global(self) -> bool {
        matches!(
            self,
            SwapAction::Snake
                | SwapAction::SnakeQ1
                | SwapAction::SnakeOddEven
                | SwapAction::FlatCanon
                | SwapAction::EoStable
                | SwapAction::EoFlat
                | SwapAction::RandomSwaps
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LatticeKind {
    Value,
    Index,
    Prefix0,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AcceptRule {
    Always,
    MonotoneS,
    StrictS,
    DecS,
    StrictDecS,
    MonotoneCap,
    MonotoneMoment,
    WindowGt,
}

#[derive(Clone, Debug)]
pub struct TransformCfg {
    pub q_mode: QMode,
    pub q_max: Option<usize>,
    pub q_frac: f64,
    pub action: SwapAction,
    pub steps: usize,
    pub seed: u64,
    pub preserve: usize,
    pub lattice: LatticeKind,
    pub accept: AcceptRule,
    pub windows: usize,
    pub odd_problem: bool,
    pub trace_swaps: bool,
    pub stage_log: bool,
    pub band_k: usize,
}

impl Default for TransformCfg {
    fn default() -> Self {
        Self {
            q_mode: QMode::Primes,
            q_max: None,
            q_frac: 0.5,
            action: SwapAction::PullQ,
            steps: 1,
            seed: 1,
            preserve: 0,
            lattice: LatticeKind::Index,
            accept: AcceptRule::Always,
            windows: 4,
            odd_problem: false,
            trace_swaps: false,
            stage_log: false,
            band_k: 32,
        }
    }
}

#[derive(Clone, Debug)]
pub struct PermMetrics {
    pub n: usize,
    pub t: u64,
    pub s: usize,
    pub s_norm: f64,
    pub cap: f64,
    pub forced_even: f64,
    pub forced_odd: f64,
    pub holes: f64,
    pub odd_coll: f64,
    pub z0_share: f64,
    pub mu: f64,
    pub mu_even: f64,
    /// Minimum pairing defect across colour classes `(n + K + 2 - 2 * max_c z_c)` for q in [2,3,5,7].
    pub defect: [usize; 4],
}

#[derive(Clone, Debug)]
pub struct StageSnapshot {
    pub step: usize,
    pub stage: String,
    pub s_norm: f64,
    pub holes: f64,
    pub holes_lo: f64,
    pub holes_hi: f64,
    pub ocoll: f64,
    pub ocoll_lo: f64,
    pub ocoll_hi: f64,
    pub pair_pct: f64,
    pub ep3: f64,
    pub op3: f64,
    pub z0_share: f64,
    pub ee_norm: f64,
    pub oo_norm: f64,
    pub mixed_norm: f64,
    pub r_broken_snake: usize,
    pub lean_ub_snake: f64,
}

#[derive(Clone, Debug)]
pub struct TransformReport {
    pub shape_label: String,
    pub cfg_tag: String,
    pub q_count: usize,
    pub q_max_eff: usize,
    pub candidates: usize,
    pub blocked_preserve: usize,
    pub blocked_accept: usize,
    pub applied: usize,
    pub traced: bool,
    pub inc: usize,
    pub dec: usize,
    pub eq: usize,
    pub min_delta_s: i64,
    pub max_delta_s: i64,
    pub before: PermMetrics,
    pub after: PermMetrics,
    pub final_diag: StageSnapshot,
    pub stage_snapshots: Vec<StageSnapshot>,
    pub perm_after: Vec<i64>,
}

fn is_prime(x: usize) -> bool {
    if x < 2 {
        return false;
    }
    if x == 2 || x == 3 {
        return true;
    }
    if x % 2 == 0 || x % 3 == 0 {
        return false;
    }
    let mut d = 5usize;
    while d * d <= x {
        if x % d == 0 || x % (d + 2) == 0 {
            return false;
        }
        d += 6;
    }
    true
}

fn is_prime_power(x: usize) -> bool {
    if x < 2 {
        return false;
    }
    let mut tmp = x;
    let mut d = 2usize;
    while d * d <= tmp {
        if tmp % d == 0 {
            while tmp % d == 0 {
                tmp /= d;
            }
            return tmp == 1;
        }
        d += if d == 2 { 1 } else { 2 };
    }
    true
}

fn build_q_list(n: usize, cfg: &TransformCfg) -> (Vec<usize>, usize) {
    let q_max = cfg
        .q_max
        .unwrap_or_else(|| ((cfg.q_frac * n as f64).floor() as usize).max(2))
        .min(n);
    let qs = match &cfg.q_mode {
        QMode::First => vec![q_max.max(2)],
        QMode::Primes => (2..=q_max).filter(|&q| is_prime(q)).collect(),
        QMode::PrimePowers => (2..=q_max).filter(|&q| is_prime_power(q)).collect(),
        QMode::All => (2..=q_max).collect(),
        QMode::Divisors(m) => {
            let mut v = Vec::new();
            for q in 2..=(*m).min(q_max) {
                if *m % q == 0 {
                    v.push(q);
                }
            }
            v
        }
        QMode::List(v) => v.iter().copied().filter(|&q| q >= 2 && q <= n).collect(),
    };
    (qs, q_max)
}

fn mod_pow(mut a: u64, mut e: u64, p: u64) -> u64 {
    let mut r = 1u64;
    a %= p;
    while e > 0 {
        if e & 1 == 1 {
            r = ((r as u128 * a as u128) % p as u128) as u64;
        }
        a = ((a as u128 * a as u128) % p as u128) as u64;
        e >>= 1;
    }
    r
}

fn neg2_is_primitive_root(p: usize) -> bool {
    if !is_prime(p) || p < 5 {
        return false;
    }
    let phi = (p - 1) as u64;
    let g = (p - 2) as u64;
    let mut rem = phi;
    let mut d = 2u64;
    while d * d <= rem {
        if rem % d == 0 {
            if mod_pow(g, phi / d, p as u64) == 1 {
                return false;
            }
            while rem % d == 0 {
                rem /= d;
            }
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if rem > 1 && mod_pow(g, phi / rem, p as u64) == 1 {
        return false;
    }
    true
}

/// Build extra named shapes beyond `readings::Source` (mountain, mountain-all, tent, fstar, open-chain, decreasing).
pub fn build_shape_perm(spec: &str, m: i64) -> Result<(String, Vec<i64>), String> {
    if m < 2 {
        return Err(format!("size --m must be >= 2, got {m}"));
    }
    if let Some(rest) = spec.strip_prefix("random:") {
        let seed: u64 = rest.parse().map_err(|_| format!("bad random seed in {spec:?}"))?;
        let v = values(&Source::Random(seed), m)?;
        return Ok((format!("random:{seed} (n={})", v.len()), v));
    }
    match spec {
        "increasing" => {
            let v: Vec<i64> = (1..=m).collect();
            Ok((format!("increasing (n={m})"), v))
        }
        "decreasing" => {
            let v: Vec<i64> = (1..=m).rev().collect();
            Ok((format!("decreasing (n={m})"), v))
        }
        "mountain-all" => {
            // 1, 3, 5, ..., n, ..., 4, 2 (symmetric mountain of all values)
            let n = m as usize;
            let mut up = Vec::with_capacity((n + 1) / 2);
            let mut dn = Vec::with_capacity(n / 2);
            for x in 1..=m {
                if x % 2 == 1 {
                    up.push(x);
                } else {
                    dn.push(x);
                }
            }
            dn.reverse();
            up.extend(dn);
            Ok((format!("mountain-all (n={n})"), up))
        }
        "mountain" => {
            // FAM-158 mountain: half evens rising (2, 6, ...), flat odd block of sum n, other evens falling (..., 8, 4)
            let n = (m / 4).max(2) * 4;
            let mut e_up = Vec::new();
            let mut e_dn = Vec::new();
            let mut x = 2i64;
            let mut toggle = false;
            while x <= n {
                if !toggle {
                    e_up.push(x);
                } else {
                    e_dn.push(x);
                }
                toggle = !toggle;
                x += 2;
            }
            e_dn.reverse();
            let mut odds = Vec::with_capacity((n / 2) as usize);
            let h = n / 4;
            for k in 0..h {
                odds.push(2 * k + 1);
                odds.push(n - 1 - 2 * k);
            }
            let mut out = Vec::with_capacity(n as usize);
            out.extend(e_up);
            out.extend(odds);
            out.extend(e_dn);
            Ok((format!("mountain (n={n})"), out))
        }
        "tent" => {
            // Symmetric 4-step tent (4 rising slices, 4 falling slices; each slice flat-paired)
            let n = (m / 16).max(2) * 16;
            let s = n / 8; // 8 slices of size s (4 up, 4 down)
            let mut up_slices: [Vec<i64>; 4] = Default::default();
            let mut dn_slices: [Vec<i64>; 4] = Default::default();
            for lv in 0..4i64 {
                let lo = 2 * lv * s + 1;
                let hi = 2 * (lv + 1) * s;
                let mut a = Vec::new();
                let mut b = Vec::new();
                for k in 0..s {
                    if k % 2 == 0 {
                        a.push(lo + k);
                        b.push(hi - k);
                    } else {
                        b.push(lo + k);
                        a.push(hi - k);
                    }
                }
                // Pair small/large inside each slice to match FAM-158 tent snakes
                a.sort_unstable();
                b.sort_unstable();
                let mut sa = Vec::with_capacity(s as usize);
                let mut sb = Vec::with_capacity(s as usize);
                for k in 0..(s as usize / 2) {
                    sa.push(a[k]);
                    sa.push(a[s as usize - 1 - k]);
                    sb.push(b[k]);
                    sb.push(b[s as usize - 1 - k]);
                }
                up_slices[lv as usize] = sa;
                dn_slices[lv as usize] = sb;
            }
            let mut out = Vec::with_capacity(n as usize);
            for lv in 0..4 {
                out.extend(&up_slices[lv]);
            }
            for lv in (0..4).rev() {
                out.extend(&dn_slices[lv]);
            }
            Ok((format!("tent (n={n})"), out))
        }
        "fstar" => {
            // Rank-ordered permutation matching the extremal camel density f* (barrier_above_7_16_N1024.json)
            let n = m as usize;
            let q_tot = 100_000_000.0f64;
            let mut cdf = [0.0f64; 65];
            for i in 0..64 {
                cdf[i + 1] = cdf[i] + FSTAR_BINS64[i] as f64 / q_tot;
            }
            cdf[64] = 1.0;
            let mut xs = Vec::with_capacity(n + 1);
            let mut j = 0usize;
            for k in 0..=n {
                let target = k as f64 / n as f64;
                while j < 64 && cdf[j + 1] < target - 1e-12 {
                    j += 1;
                }
                if j == 64 {
                    xs.push(1.0);
                } else {
                    let frac = (target - cdf[j]) / (cdf[j + 1] - cdf[j]).max(1e-15);
                    xs.push((j as f64 + frac) / 64.0);
                }
            }
            let mut gaps: Vec<(f64, usize)> = (0..n).map(|i| (xs[i + 1] - xs[i], i)).collect();
            gaps.sort_by(|a, b| a.0.total_cmp(&b.0).then(a.1.cmp(&b.1)));
            let mut pi = vec![0i64; n];
            for (rank, &(_, pos)) in gaps.iter().enumerate() {
                pi[pos] = (rank + 1) as i64;
            }
            Ok((format!("fstar (n={n})"), pi))
        }
        "open-chain" => {
            // Literal -2-orbit open chain (BND-21) at smallest prime p >= m/2 with -2 a primitive root
            let mut p = ((m as usize) / 2).max(5);
            while !neg2_is_primitive_root(p) {
                p += 1;
            }
            let mut orb = Vec::with_capacity(p - 1);
            let mut cur = (p - 2) % p;
            for _ in 0..(p - 1) {
                orb.push(cur as i64);
                cur = ((p - 2) * cur) % p;
            }
            let pi64 = p as i64;
            let h = |x: i64| pi64 + 1 + x;
            let mut seq = Vec::with_capacity(2 * p);
            seq.push(h(orb[0]));
            for t in 0..(p - 2) {
                seq.push(h(orb[t + 1]));
                seq.push(pi64 - orb[t]);
            }
            seq.push(pi64 - 1);
            seq.push(pi64);
            seq.push(pi64 + 1);
            Ok((format!("open-chain (p={p}, n={})", 2 * p), seq))
        }
        other => {
            let v = values(&Source::Named(other.to_string()), m)?;
            Ok((format!("{other} (m={m}, n={})", v.len()), v))
        }
    }
}

/// Compute `pairDefect_min(q) = (n + K + 2) - 2 * max_c z_c >= 0` for any sequence `v` and modulus `q >= 2`.
pub fn pair_defect_min(v: &[i64], q: usize) -> usize {
    let n = v.len();
    let q_i = q as i64;
    let mut keep = 0usize;
    let mut cnt = vec![0usize; q];
    let mut pref = 0i64;
    cnt[0] = 1;
    for &x in v {
        if x.rem_euclid(q_i) == 0 {
            keep += 1;
        }
        pref = (pref + x).rem_euclid(q_i);
        cnt[pref as usize] += 1;
    }
    let z_max = cnt.into_iter().max().unwrap_or(0);
    (n + keep + 2).saturating_sub(2 * z_max)
}

/// Normalized first moment `mu = sum_{i=0}^{n-1} (i + 0.5) * v[i] / (n * sum(v))` in `[1/3, 2/3]`.
pub fn first_moment(v: &[i64]) -> f64 {
    let n = v.len();
    if n == 0 {
        return 0.5;
    }
    let mut num = 0.0f64;
    let mut den = 0.0f64;
    for (i, &x) in v.iter().enumerate() {
        let xf = x as f64;
        num += (i as f64 + 0.5) * xf;
        den += xf;
    }
    if den <= 0.0 {
        0.5
    } else {
        num / (n as f64 * den)
    }
}

/// First moment restricted to even entries of `v` (in their relative order).
pub fn even_first_moment(v: &[i64]) -> f64 {
    let ev: Vec<i64> = v.iter().copied().filter(|&x| x % 2 == 0).collect();
    first_moment(&ev)
}

pub fn measure_metrics(v: &[i64], odd_problem: bool, band_k: usize) -> PermMetrics {
    let n = v.len();
    let seq: Vec<i64> = if odd_problem {
        v.iter().map(|&x| 2 * x + 1).collect()
    } else {
        v.to_vec()
    };
    let b = bands::measure(&seq);
    let c = bands::coarse(&b, band_k);
    let mut fe = 0u64;
    let mut fo = 0u64;
    let mut ue = 0u64;
    let mut uo = 0u64;
    let mut s = 0u64;
    for r in &c {
        let er = r[2] + r[3];
        let ed = r[5] + r[6];
        fe += r[0].saturating_sub(er);
        fo += r[1].saturating_sub(r[4]);
        ue += r[0].min(er) - ed;
        uo += r[1].min(r[4]) - r[7];
        s += ed + r[7];
    }
    let n2 = (n as f64) * (n as f64);
    let forced_even = fe as f64 / n2;
    let forced_odd = fo as f64 / n2;
    let holes = ue as f64 / n2;
    let odd_coll = uo as f64 / n2;
    let s_norm = s as f64 / n2;
    let cap = (b.t.saturating_sub(fe + fo)) as f64 / n2;
    let z0_share = b.e_points as f64 / (n + 1) as f64;
    let mu = first_moment(&seq);
    let mu_even = even_first_moment(v);
    let defect = [
        pair_defect_min(&seq, 2),
        pair_defect_min(&seq, 3),
        pair_defect_min(&seq, 5),
        pair_defect_min(&seq, 7),
    ];
    PermMetrics {
        n,
        t: b.t,
        s: s as usize,
        s_norm,
        cap,
        forced_even,
        forced_odd,
        holes,
        odd_coll,
        z0_share,
        mu,
        mu_even,
        defect,
    }
}

/// Measure detailed stage diagnostics (holes lo/hi, odd collisions lo/hi, pair%, Ep3, Op3, ee/oo/mixed, LeanUB(r)).
pub fn measure_stage_snapshot(
    v: &[i64],
    odd_problem: bool,
    step: usize,
    stage: &str,
) -> StageSnapshot {
    let n = v.len();
    let seq: Vec<i64> = if odd_problem {
        v.iter().map(|&x| 2 * x + 1).collect()
    } else {
        v.to_vec()
    };
    let b = bands::measure(&seq);
    let c8 = bands::coarse(&b, 8);
    let mut holes_lo_u = 0u64;
    let mut holes_hi_u = 0u64;
    let mut ocoll_lo_u = 0u64;
    let mut ocoll_hi_u = 0u64;
    let mut s_u = 0u64;
    for (idx, r) in c8.iter().enumerate() {
        let er = r[2] + r[3];
        let ed = r[5] + r[6];
        let ue = r[0].min(er) - ed;
        let uo = r[1].min(r[4]) - r[7];
        if idx < 4 {
            holes_lo_u += ue;
            ocoll_lo_u += uo;
        } else {
            holes_hi_u += ue;
            ocoll_hi_u += uo;
        }
        s_u += ed + r[7];
    }

    // One pass over all n(n+1)/2 runs for exact Ep3, Op3, and index-parity buckets (ee, oo, mixed).
    let mut p = vec![0usize; n + 1];
    for i in 0..n {
        p[i + 1] = p[i] + seq[i] as usize;
    }
    let t = p[n];
    let mut mult = vec![0u32; t + 1];
    let mut mask = vec![0u8; t + 1];
    for i in 0..n {
        let pi = p[i];
        let ie = i & 1;
        for j in (i + 1)..=n {
            let s = p[j] - pi;
            mult[s] += 1;
            let bit = if ie == 0 && (j & 1) == 0 {
                1u8
            } else if ie == 1 && (j & 1) == 1 {
                2u8
            } else {
                4u8
            };
            mask[s] |= bit;
        }
    }
    let mut even_pairs = 0u64;
    let mut odd_pairs = 0u64;
    let mut ee_cnt = 0u64;
    let mut oo_cnt = 0u64;
    let mut mix_cnt = 0u64;
    for s in 1..=t {
        let c = mult[s] as u64;
        if c >= 2 {
            let prs = c * (c - 1) / 2;
            if s & 1 == 0 {
                even_pairs += prs;
            } else {
                odd_pairs += prs;
            }
        }
        let mk = mask[s];
        if mk & 1 != 0 {
            ee_cnt += 1;
        }
        if mk & 2 != 0 {
            oo_cnt += 1;
        }
        if mk & 4 != 0 {
            mix_cnt += 1;
        }
    }

    let n2 = (n as f64) * (n as f64);
    let n3 = n2 * (n as f64);
    let m = n / 2;
    let n_plus_1 = (n as i64) + 1;
    let pair_ok = if m == 0 {
        0.0
    } else {
        (0..m).filter(|&k| v[2 * k] + v[2 * k + 1] == n_plus_1).count() as f64 / m as f64
    };
    let r_broken_snake = (0..m)
        .filter(|&k| v[2 * k] != (k + 1) as i64 || v[2 * k + 1] != (n - k) as i64)
        .count();
    let lean_ub_snake = if n == 0 {
        0.0
    } else {
        let r = r_broken_snake as u128;
        let mu = m as u128;
        let ub = mu * mu + (r * r + 5 * r + 3) * mu;
        ub as f64 / n2
    };

    StageSnapshot {
        step,
        stage: stage.to_string(),
        s_norm: s_u as f64 / n2,
        holes: (holes_lo_u + holes_hi_u) as f64 / n2,
        holes_lo: holes_lo_u as f64 / n2,
        holes_hi: holes_hi_u as f64 / n2,
        ocoll: (ocoll_lo_u + ocoll_hi_u) as f64 / n2,
        ocoll_lo: ocoll_lo_u as f64 / n2,
        ocoll_hi: ocoll_hi_u as f64 / n2,
        pair_pct: pair_ok,
        ep3: even_pairs as f64 / n3,
        op3: odd_pairs as f64 / n3,
        z0_share: b.e_points as f64 / (n + 1) as f64,
        ee_norm: ee_cnt as f64 / n2,
        oo_norm: oo_cnt as f64 / n2,
        mixed_norm: mix_cnt as f64 / n2,
        r_broken_snake,
        lean_ub_snake,
    }
}

/// Extract lattice indices for modulus `q` according to Slider 3 (`LatticeKind`).
fn lattice_slots(pi: &[i64], q: usize, kind: LatticeKind) -> Vec<usize> {
    let q_i = q as i64;
    match kind {
        LatticeKind::Value => pi
            .iter()
            .enumerate()
            .filter_map(|(i, &x)| if x.rem_euclid(q_i) == 0 { Some(i) } else { None })
            .collect(),
        LatticeKind::Index => (0..pi.len()).filter(|&i| (i + 1) % q == 0).collect(),
        LatticeKind::Prefix0 => {
            let mut out = Vec::new();
            let mut pref = 0i64;
            for (i, &x) in pi.iter().enumerate() {
                if pref.rem_euclid(q_i) == 0 {
                    out.push(i);
                }
                pref += x;
            }
            out
        }
    }
}

fn band_forced_total(v: &[i64], odd_problem: bool, band_k: usize) -> u64 {
    let seq: Vec<i64> = if odd_problem {
        v.iter().map(|&x| 2 * x + 1).collect()
    } else {
        v.to_vec()
    };
    let b = bands::measure(&seq);
    let c = bands::coarse(&b, band_k);
    let mut forced = 0u64;
    for r in &c {
        let er = r[2] + r[3];
        forced += r[0].saturating_sub(er) + r[1].saturating_sub(r[4]);
    }
    forced
}

fn window_sums(pi: &[i64], w: usize) -> Vec<i64> {
    let w = w.max(1);
    let n = pi.len();
    let mut out = vec![0i64; w];
    for (i, &x) in pi.iter().enumerate() {
        let wi = (i * w) / n.max(1);
        out[wi.min(w - 1)] += x;
    }
    out
}

struct SwapEngine<'a> {
    cfg: &'a TransformCfg,
    scratch: BitsetScratch,
    cur_s: usize,
    cur_forced: u64,
    cur_mu: f64,
    need_s: bool,
    candidates: usize,
    blocked_preserve: usize,
    blocked_accept: usize,
    applied: usize,
    inc: usize,
    dec: usize,
    eq: usize,
    min_delta_s: i64,
    max_delta_s: i64,
    history: Vec<(&'static str, usize, usize)>,
}

impl<'a> SwapEngine<'a> {
    fn new(pi: &[i64], cfg: &'a TransformCfg) -> Self {
        let need_s = cfg.trace_swaps
            || matches!(
                cfg.accept,
                AcceptRule::MonotoneS
                    | AcceptRule::StrictS
                    | AcceptRule::DecS
                    | AcceptRule::StrictDecS
            );
        let need_cap = matches!(cfg.accept, AcceptRule::MonotoneCap);
        let need_mu = matches!(cfg.accept, AcceptRule::MonotoneMoment);
        let mut scratch = BitsetScratch::default();
        let cur_s = if need_s {
            scratch.count_sums(pi, cfg.odd_problem)
        } else {
            0
        };
        let cur_forced = if need_cap {
            band_forced_total(pi, cfg.odd_problem, cfg.band_k)
        } else {
            0
        };
        let cur_mu = if need_mu { first_moment(pi) } else { 0.0 };
        Self {
            cfg,
            scratch,
            cur_s,
            cur_forced,
            cur_mu,
            need_s,
            candidates: 0,
            blocked_preserve: 0,
            blocked_accept: 0,
            applied: 0,
            inc: 0,
            dec: 0,
            eq: 0,
            min_delta_s: i64::MAX,
            max_delta_s: i64::MIN,
            history: Vec::new(),
        }
    }

    /// Attempt a single tagged transposition `(a, b)` subject to Slider 3 (`--preserve`) and Slider 4 (`--accept`).
    fn try_swap_tagged(&mut self, pi: &mut [i64], a: usize, b: usize, tag: &'static str) -> bool {
        if a == b {
            return false;
        }
        self.candidates += 1;

        // Slider 3: colour-invariant guard (mod M).
        if self.cfg.preserve > 0 {
            let m = self.cfg.preserve as i64;
            if (pi[a] - pi[b]).rem_euclid(m) != 0 {
                self.blocked_preserve += 1;
                return false;
            }
        }

        // Slider 4: window-gt check before mutating.
        if self.cfg.accept == AcceptRule::WindowGt {
            let w = self.cfg.windows.max(2);
            let n = pi.len().max(1);
            let (lo, hi) = if a < b { (a, b) } else { (b, a) };
            let wa = (lo * w) / n;
            let wb = (hi * w) / n;
            let ws = window_sums(pi, w);
            let ok = if wa != wb {
                ws[wa] > ws[wb]
            } else {
                pi[lo] > pi[hi]
            };
            if !ok {
                self.blocked_accept += 1;
                return false;
            }
        }

        // Apply tentatively to measure S / cap / moment if needed.
        pi.swap(a, b);

        let new_s = if self.need_s {
            self.scratch.count_sums(pi, self.cfg.odd_problem)
        } else {
            0
        };
        let delta_s = new_s as i64 - self.cur_s as i64;

        let accepted = match self.cfg.accept {
            AcceptRule::Always | AcceptRule::WindowGt => true,
            AcceptRule::MonotoneS => new_s >= self.cur_s,
            AcceptRule::StrictS => new_s > self.cur_s,
            AcceptRule::DecS => new_s <= self.cur_s,
            AcceptRule::StrictDecS => new_s < self.cur_s,
            AcceptRule::MonotoneCap => {
                let nf = band_forced_total(pi, self.cfg.odd_problem, self.cfg.band_k);
                if nf <= self.cur_forced {
                    self.cur_forced = nf;
                    true
                } else {
                    false
                }
            }
            AcceptRule::MonotoneMoment => {
                let nm = first_moment(pi);
                if nm >= self.cur_mu - 1e-15 {
                    self.cur_mu = nm;
                    true
                } else {
                    false
                }
            }
        };

        if !accepted {
            pi.swap(a, b);
            self.blocked_accept += 1;
            return false;
        }

        self.applied += 1;
        if self.cfg.stage_log {
            self.history.push((tag, a, b));
        }
        if self.need_s {
            if delta_s > 0 {
                self.inc += 1;
            } else if delta_s < 0 {
                self.dec += 1;
            } else {
                self.eq += 1;
            }
            if delta_s < self.min_delta_s {
                self.min_delta_s = delta_s;
            }
            if delta_s > self.max_delta_s {
                self.max_delta_s = delta_s;
            }
            self.cur_s = new_s;
        }
        true
    }
}

/// Apply one `q`-lattice pass according to Slider 2 (`SwapAction` + `--steps`).
fn apply_q_action(pi: &mut [i64], q: usize, eng: &mut SwapEngine<'_>) {
    let slots = lattice_slots(pi, q, eng.cfg.lattice);
    let m = slots.len();
    if m < 2 {
        return;
    }
    let max_steps = if eng.cfg.steps == 0 {
        usize::MAX
    } else {
        eng.cfg.steps
    };
    let q_val = q as i64;

    match eng.cfg.action {
        SwapAction::PullQ => {
            // Find x = q on this lattice and hop it backward one lattice slot at a time (up to max_steps).
            if let Some(mut j) = slots.iter().position(|&idx| pi[idx] == q_val) {
                let mut done = 0usize;
                while j > 0 && done < max_steps {
                    if !eng.try_swap_tagged(pi, slots[j - 1], slots[j], "pull") {
                        break;
                    }
                    j -= 1;
                    done += 1;
                }
            }
        }
        SwapAction::PushQ => {
            if let Some(mut j) = slots.iter().position(|&idx| pi[idx] == q_val) {
                let mut done = 0usize;
                while j + 1 < m && done < max_steps {
                    if !eng.try_swap_tagged(pi, slots[j], slots[j + 1], "push") {
                        break;
                    }
                    j += 1;
                    done += 1;
                }
            }
        }
        SwapAction::BreakHit => {
            // Whenever ANY multiple of q (pi[slots[j]] % q == 0) lines up on lattice slot j > 0,
            // swap it with the previous lattice slot j - 1 (up to max_steps swaps per q).
            let mut done = 0usize;
            for j in 1..m {
                if done >= max_steps {
                    break;
                }
                if pi[slots[j]].rem_euclid(q_val) == 0
                    && eng.try_swap_tagged(pi, slots[j - 1], slots[j], "hit")
                {
                    done += 1;
                }
            }
        }
        SwapAction::Assemble | SwapAction::AssemblePull => {
            // Assemble all multiples of q (pi[i] % q == 0) onto the chosen lattice slots
            // (for --lattice index, literal periodic positions i = q, 2q, 3q, ...).
            let target_slots = if eng.cfg.lattice == LatticeKind::Value {
                lattice_slots(pi, q, LatticeKind::Index)
            } else {
                slots.clone()
            };
            let n = pi.len();
            let mut is_target = vec![false; n];
            for &idx in &target_slots {
                is_target[idx] = true;
            }
            let non_mult_on_lat: Vec<usize> = target_slots
                .iter()
                .copied()
                .filter(|&idx| pi[idx].rem_euclid(q_val) != 0)
                .collect();
            let mult_off_lat: Vec<usize> = (0..n)
                .filter(|&idx| !is_target[idx] && pi[idx].rem_euclid(q_val) == 0)
                .collect();
            let assemble_limit = if eng.cfg.action == SwapAction::AssemblePull {
                usize::MAX
            } else {
                max_steps
            };
            let pairs = non_mult_on_lat
                .len()
                .min(mult_off_lat.len())
                .min(assemble_limit);
            for k in 0..pairs {
                let _ = eng.try_swap_tagged(pi, non_mult_on_lat[k], mult_off_lat[k], "asm");
            }
            if eng.cfg.action == SwapAction::AssemblePull {
                if let Some(mut j) = target_slots.iter().position(|&idx| pi[idx] == q_val) {
                    let mut done = 0usize;
                    while j > 0 && done < max_steps {
                        if !eng.try_swap_tagged(pi, target_slots[j - 1], target_slots[j], "pull") {
                            break;
                        }
                        j -= 1;
                        done += 1;
                    }
                }
            }
        }
        SwapAction::SortAsc | SwapAction::SortDesc => {
            let asc = eng.cfg.action == SwapAction::SortAsc;
            let tag = if asc { "sAsc" } else { "sDesc" };
            let passes = max_steps.min(m);
            for _ in 0..passes {
                let mut moved = false;
                for j in 1..m {
                    let (a, b) = (slots[j - 1], slots[j]);
                    let want = if asc { pi[a] > pi[b] } else { pi[a] < pi[b] };
                    if want && eng.try_swap_tagged(pi, a, b, tag) {
                        moved = true;
                    }
                }
                if !moved {
                    break;
                }
            }
        }
        SwapAction::RevLattice => {
            let pairs = (m / 2).min(max_steps);
            for j in 0..pairs {
                let _ = eng.try_swap_tagged(pi, slots[j], slots[m - 1 - j], "rev");
            }
        }
        SwapAction::PairFlat => {
            // Target order along the lattice: smallest, largest, 2nd smallest, 2nd largest, ...
            let mut vals: Vec<i64> = slots.iter().map(|&idx| pi[idx]).collect();
            vals.sort_unstable();
            let mut target = Vec::with_capacity(m);
            let mut lo = 0usize;
            let mut hi = m - 1;
            while lo < hi {
                target.push(vals[lo]);
                target.push(vals[hi]);
                lo += 1;
                hi -= 1;
            }
            if lo == hi {
                target.push(vals[lo]);
            }
            let mut done = 0usize;
            for j in 0..m {
                if done >= max_steps {
                    break;
                }
                if pi[slots[j]] == target[j] {
                    continue;
                }
                if let Some(k) = (j + 1..m).find(|&k| pi[slots[k]] == target[j]) {
                    if eng.try_swap_tagged(pi, slots[j], slots[k], "pflat") {
                        done += 1;
                    }
                }
            }
        }
        SwapAction::ClusterLeft | SwapAction::ClusterRight => {
            // Pull the lattice positions themselves toward the left (or right) via adjacent transpositions,
            // preserving relative order inside and outside the lattice (generalized stable A||B).
            let left = eng.cfg.action == SwapAction::ClusterLeft;
            let tag = if left { "cL" } else { "cR" };
            let n = pi.len();
            let mut in_lat = vec![false; n];
            for &idx in &slots {
                in_lat[idx] = true;
            }
            let passes = max_steps.min(n);
            for _ in 0..passes {
                let mut moved = false;
                if left {
                    for i in 1..n {
                        if !in_lat[i - 1] && in_lat[i] {
                            if eng.try_swap_tagged(pi, i - 1, i, tag) {
                                in_lat.swap(i - 1, i);
                                moved = true;
                            }
                        }
                    }
                } else {
                    for i in (1..n).rev() {
                        if in_lat[i - 1] && !in_lat[i] {
                            if eng.try_swap_tagged(pi, i - 1, i, tag) {
                                in_lat.swap(i - 1, i);
                                moved = true;
                            }
                        }
                    }
                }
                if !moved {
                    break;
                }
            }
        }
        _ => {}
    }
}

/// Apply a global canonical / snake / flat / parity / retention transformation once.
fn apply_global_action(pi: &mut [i64], eng: &mut SwapEngine<'_>) {
    let n = pi.len();
    if n < 2 {
        return;
    }
    let m = n / 2;
    let max_steps = if eng.cfg.steps == 0 {
        usize::MAX
    } else {
        eng.cfg.steps
    };

    match eng.cfg.action {
        SwapAction::Snake => {
            // Canonical q = 2 split ({1..m} onto even indices 2k, {m+1..2m} onto odd indices 2k+1)
            // followed by interleaved opposite-sort (even indices ascending, odd indices descending)
            // into the exact 1/4 snake (1, n, 2, n-1, ..., m, m+1).
            let mut done = 0usize;
            let m_i = m as i64;
            let bad_e: Vec<usize> = (0..m).map(|k| 2 * k).filter(|&i| pi[i] > m_i).collect();
            let bad_o: Vec<usize> = (0..m)
                .map(|k| 2 * k + 1)
                .filter(|&i| pi[i] <= m_i)
                .collect();
            for (&i, &j) in bad_e.iter().zip(bad_o.iter()) {
                if done >= max_steps {
                    return;
                }
                if eng.try_swap_tagged(pi, i, j, "split") {
                    done += 1;
                }
            }
            for k in 0..m {
                if done >= max_steps {
                    return;
                }
                if let Some(be) = (k..m).min_by_key(|&t| pi[2 * t]) {
                    if be != k && eng.try_swap_tagged(pi, 2 * k, 2 * be, "sortE") {
                        done += 1;
                    }
                }
                if done >= max_steps {
                    return;
                }
                if let Some(bo) = (k..m).max_by_key(|&t| pi[2 * t + 1]) {
                    if bo != k && eng.try_swap_tagged(pi, 2 * k + 1, 2 * bo + 1, "sortO") {
                        done += 1;
                    }
                }
            }
        }
        SwapAction::SnakeQ1 => {
            // Full-grid q = 1 pair-flat directly into (1, n, 2, n-1, ...).
            let mut target = Vec::with_capacity(n);
            let mut lo = 1i64;
            let mut hi = n as i64;
            while lo < hi {
                target.push(lo);
                target.push(hi);
                lo += 1;
                hi -= 1;
            }
            if lo == hi {
                target.push(lo);
            }
            let mut done = 0usize;
            for j in 0..n {
                if done >= max_steps {
                    return;
                }
                if pi[j] == target[j] {
                    continue;
                }
                if let Some(k) = (j + 1..n).find(|&k| pi[k] == target[j]) {
                    if eng.try_swap_tagged(pi, j, k, "q1") {
                        done += 1;
                    }
                }
            }
        }
        SwapAction::SnakeOddEven => {
            // Sister 1/4 snake (1, 2m, 3, 2m-2, ..., 2m-1, 2): odds ascending on even indices, evens descending on odd.
            let mut done = 0usize;
            let bad_e: Vec<usize> = (0..m).map(|k| 2 * k).filter(|&i| pi[i] % 2 == 0).collect();
            let bad_o: Vec<usize> = (0..m)
                .map(|k| 2 * k + 1)
                .filter(|&i| pi[i] % 2 != 0)
                .collect();
            for (&i, &j) in bad_e.iter().zip(bad_o.iter()) {
                if done >= max_steps {
                    return;
                }
                if eng.try_swap_tagged(pi, i, j, "split") {
                    done += 1;
                }
            }
            for k in 0..m {
                if done >= max_steps {
                    return;
                }
                if let Some(be) = (k..m).min_by_key(|&t| pi[2 * t]) {
                    if be != k && eng.try_swap_tagged(pi, 2 * k, 2 * be, "sortE") {
                        done += 1;
                    }
                }
                if done >= max_steps {
                    return;
                }
                if let Some(bo) = (k..m).max_by_key(|&t| pi[2 * t + 1]) {
                    if bo != k && eng.try_swap_tagged(pi, 2 * k + 1, 2 * bo + 1, "sortO") {
                        done += 1;
                    }
                }
            }
        }
        SwapAction::FlatCanon => {
            // Canonical T_flat into F_flat (pi[2k] + pi[2k+1] = n + 1): 0 swaps on every pi in F_flat.
            let target_sum = (n as i64) + 1;
            let mut done = 0usize;
            for k in 0..m {
                if done >= max_steps {
                    return;
                }
                let want = target_sum - pi[2 * k];
                if pi[2 * k + 1] == want {
                    continue;
                }
                if let Some(idx) = (2 * k + 2..n).find(|&t| pi[t] == want) {
                    if eng.try_swap_tagged(pi, 2 * k + 1, idx, "flat") {
                        done += 1;
                    }
                }
            }
        }
        SwapAction::EoStable | SwapAction::EoFlat => {
            // Pull all even values left and all odd values right via adjacent transpositions (stable E || O).
            let mut done = 0usize;
            for _ in 0..n {
                let mut moved = false;
                for i in 1..n {
                    if done >= max_steps {
                        return;
                    }
                    if pi[i - 1] % 2 != 0 && pi[i] % 2 == 0 {
                        if eng.try_swap_tagged(pi, i - 1, i, "eo") {
                            moved = true;
                            done += 1;
                        }
                    }
                }
                if !moved {
                    break;
                }
            }
            if eng.cfg.action == SwapAction::EoFlat {
                // Pair-flat the right odd block to constant odd-pair sum n (even n => odd complement n - x is odd).
                let start_o = pi.iter().filter(|&&x| x % 2 == 0).count();
                let target_sum = if n % 2 == 0 { n as i64 } else { (n as i64) + 1 };
                let o_pairs = (n.saturating_sub(start_o)) / 2;
                for k in 0..o_pairs {
                    if done >= max_steps {
                        return;
                    }
                    let base = start_o + 2 * k;
                    let want = target_sum - pi[base];
                    if pi[base + 1] == want {
                        continue;
                    }
                    if let Some(idx) = (base + 2..n).find(|&t| pi[t] == want) {
                        if eng.try_swap_tagged(pi, base + 1, idx, "oflat") {
                            done += 1;
                        }
                    }
                }
            }
        }
        SwapAction::RandomSwaps => {
            // Deterministic k random transpositions (steps = 0 applies 0 swaps; seeded by cfg.seed).
            let target_swaps = eng.cfg.steps;
            let mut st = eng
                .cfg
                .seed
                .wrapping_add((n as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
            let mut next_u64 = || {
                st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                let mut z = st;
                z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                z ^ (z >> 31)
            };
            let mut done = 0usize;
            let max_tries = target_swaps.saturating_mul(64).saturating_add(64);
            let mut tries = 0usize;
            while done < target_swaps && tries < max_tries {
                tries += 1;
                let a = (next_u64() as usize) % n;
                let b = (next_u64() as usize) % n;
                if a == b {
                    continue;
                }
                if eng.try_swap_tagged(pi, a, b, "rand") {
                    done += 1;
                }
            }
        }
        _ => {}
    }
}

pub fn run_transform(
    shape_label: &str,
    base_perm: &[i64],
    cfg: &TransformCfg,
    cfg_tag: &str,
) -> Result<TransformReport, String> {
    let mut seen = Vec::new();
    if !is_valid_perm_1_to_n(base_perm, &mut seen, 1) {
        return Err(format!(
            "input {shape_label:?} is not a permutation of 1..{}",
            base_perm.len()
        ));
    }
    let before = measure_metrics(base_perm, cfg.odd_problem, cfg.band_k);
    let mut pi = base_perm.to_vec();
    let mut eng = SwapEngine::new(&pi, cfg);

    let (q_count, q_max_eff) = if cfg.action.is_global() {
        apply_global_action(&mut pi, &mut eng);
        (0, 0)
    } else {
        let (qs, qm) = build_q_list(pi.len(), cfg);
        for &q in &qs {
            apply_q_action(&mut pi, q, &mut eng);
        }
        (qs.len(), qm)
    };

    if !is_valid_perm_1_to_n(&pi, &mut seen, 2) {
        return Err("internal error: transformed sequence broke bijection!".into());
    }
    let after = measure_metrics(&pi, cfg.odd_problem, cfg.band_k);
    let final_diag = measure_stage_snapshot(&pi, cfg.odd_problem, eng.applied, "final");

    // Populate milestone stage snapshots when `--stage-log` is requested.
    let mut stage_snapshots = Vec::new();
    if cfg.stage_log {
        let l = eng.history.len();
        let sp = eng
            .history
            .iter()
            .filter(|&&(t, _, _)| t == "split" || t == "eo")
            .count();
        let mut marks: Vec<usize> = if l <= 20 {
            (0..=l).collect()
        } else {
            let mut v = vec![
                0,
                1,
                sp,
                l / 4,
                l / 2,
                (3 * l) / 4,
                (l * 85) / 100,
                l.saturating_sub(12),
                l.saturating_sub(5),
                l,
            ];
            v.sort_unstable();
            v.dedup();
            v
        };
        marks.retain(|&x| x <= l);
        let mut cur = base_perm.to_vec();
        let mut m_idx = 0usize;
        for step in 0..=l {
            if m_idx < marks.len() && marks[m_idx] == step {
                let tag = if step == 0 {
                    "start"
                } else if step == l && matches!(cfg.action, SwapAction::Snake | SwapAction::SnakeQ1 | SwapAction::SnakeOddEven) {
                    "SNAKE"
                } else {
                    eng.history[step - 1].0
                };
                stage_snapshots.push(measure_stage_snapshot(&cur, cfg.odd_problem, step, tag));
                m_idx += 1;
            }
            if step < l {
                let (_, a, b) = eng.history[step];
                cur.swap(a, b);
            }
        }
    }

    Ok(TransformReport {
        shape_label: shape_label.to_string(),
        cfg_tag: cfg_tag.to_string(),
        q_count,
        q_max_eff,
        candidates: eng.candidates,
        blocked_preserve: eng.blocked_preserve,
        blocked_accept: eng.blocked_accept,
        applied: eng.applied,
        traced: eng.need_s,
        inc: eng.inc,
        dec: eng.dec,
        eq: eng.eq,
        min_delta_s: if eng.min_delta_s == i64::MAX {
            0
        } else {
            eng.min_delta_s
        },
        max_delta_s: if eng.max_delta_s == i64::MIN {
            0
        } else {
            eng.max_delta_s
        },
        before,
        after,
        final_diag,
        stage_snapshots,
        perm_after: pi,
    })
}

fn parse_q_mode(s: &str) -> Result<QMode, String> {
    if let Some(rest) = s.strip_prefix("divisors:") {
        let m: usize = rest.parse().map_err(|_| format!("bad --q-mode {s:?}"))?;
        if m < 2 {
            return Err("divisors:M needs M >= 2".into());
        }
        return Ok(QMode::Divisors(m));
    }
    if let Some(rest) = s.strip_prefix("list:") {
        let mut v = Vec::new();
        for tok in rest.split(',') {
            let t = tok.trim();
            if !t.is_empty() {
                v.push(t.parse::<usize>().map_err(|_| format!("bad q in {s:?}"))?);
            }
        }
        return Ok(QMode::List(v));
    }
    match s {
        "first" => Ok(QMode::First),
        "primes" => Ok(QMode::Primes),
        "prime-powers" => Ok(QMode::PrimePowers),
        "all" => Ok(QMode::All),
        _ => Err(format!(
            "invalid --q-mode {s:?} (first|primes|prime-powers|all|divisors:M|list:2,3,5)"
        )),
    }
}

fn parse_action(s: &str) -> Result<SwapAction, String> {
    match s {
        "pull-q" => Ok(SwapAction::PullQ),
        "push-q" => Ok(SwapAction::PushQ),
        "break-hit" => Ok(SwapAction::BreakHit),
        "assemble" => Ok(SwapAction::Assemble),
        "assemble-pull" => Ok(SwapAction::AssemblePull),
        "sort-asc" => Ok(SwapAction::SortAsc),
        "sort-desc" => Ok(SwapAction::SortDesc),
        "rev-lattice" => Ok(SwapAction::RevLattice),
        "pair-flat" => Ok(SwapAction::PairFlat),
        "cluster-left" => Ok(SwapAction::ClusterLeft),
        "cluster-right" => Ok(SwapAction::ClusterRight),
        "snake" | "to-snake" => Ok(SwapAction::Snake),
        "snake-q1" | "full-snake" => Ok(SwapAction::SnakeQ1),
        "snake-odd-even" => Ok(SwapAction::SnakeOddEven),
        "flat-canon" => Ok(SwapAction::FlatCanon),
        "eo-stable" => Ok(SwapAction::EoStable),
        "eo-flat" => Ok(SwapAction::EoFlat),
        "random-swaps" => Ok(SwapAction::RandomSwaps),
        _ => Err(format!(
            "invalid --action {s:?} (pull-q|push-q|break-hit|assemble|assemble-pull|sort-asc|sort-desc|rev-lattice|pair-flat|cluster-left|cluster-right|snake|snake-q1|snake-odd-even|flat-canon|eo-stable|eo-flat|random-swaps)"
        )),
    }
}

fn parse_lattice(s: &str) -> Result<LatticeKind, String> {
    match s {
        "value" => Ok(LatticeKind::Value),
        "index" => Ok(LatticeKind::Index),
        "prefix0" => Ok(LatticeKind::Prefix0),
        _ => Err(format!("invalid --lattice {s:?} (value|index|prefix0)")),
    }
}

fn parse_accept(s: &str) -> Result<AcceptRule, String> {
    match s {
        "always" => Ok(AcceptRule::Always),
        "monotone-S" | "monotone-s" => Ok(AcceptRule::MonotoneS),
        "strict-S" | "strict-s" => Ok(AcceptRule::StrictS),
        "dec-S" | "dec-s" => Ok(AcceptRule::DecS),
        "strict-dec-S" | "strict-dec-s" => Ok(AcceptRule::StrictDecS),
        "monotone-cap" => Ok(AcceptRule::MonotoneCap),
        "monotone-moment" => Ok(AcceptRule::MonotoneMoment),
        "window-gt" => Ok(AcceptRule::WindowGt),
        _ => Err(format!(
            "invalid --accept {s:?} (always|monotone-S|strict-S|dec-S|strict-dec-S|monotone-cap|monotone-moment|window-gt)"
        )),
    }
}

fn parse_f64_list(s: &str) -> Result<Vec<f64>, String> {
    let mut out = Vec::new();
    for tok in s.split(',') {
        let t = tok.trim();
        if !t.is_empty() {
            let v: f64 = t.parse().map_err(|_| format!("bad float {t:?}"))?;
            if !(0.0..=1.0).contains(&v) {
                return Err(format!("--q-frac must be in [0, 1], got {v}"));
            }
            out.push(v);
        }
    }
    if out.is_empty() {
        return Err("empty float list".into());
    }
    Ok(out)
}

fn parse_usize_list(s: &str) -> Result<Vec<usize>, String> {
    let mut out = Vec::new();
    for tok in s.split(',') {
        let t = tok.trim();
        if !t.is_empty() {
            out.push(t.parse::<usize>().map_err(|_| format!("bad int {t:?}"))?);
        }
    }
    if out.is_empty() {
        return Err("empty integer list".into());
    }
    Ok(out)
}

fn load_first_perm(path: &PathBuf) -> Result<Vec<i64>, String> {
    let txt = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    for line in txt.lines() {
        let l = line.trim();
        if l.is_empty() || l.starts_with('#') {
            continue;
        }
        return l
            .split(|c: char| c.is_whitespace() || c == ',')
            .filter(|x| !x.is_empty())
            .map(|x| x.parse::<i64>().map_err(|_| format!("bad int {x:?}")))
            .collect();
    }
    Err(format!("{}: no permutation found", path.display()))
}

fn format_stage_json(st: &StageSnapshot) -> String {
    format!(
        "{{\"step\":{},\"stage\":\"{}\",\"S_norm\":{:.6},\"holes\":{:.6},\"holes_lo\":{:.6},\"holes_hi\":{:.6},\"ocoll\":{:.6},\"ocoll_lo\":{:.6},\"ocoll_hi\":{:.6},\"pair_pct\":{:.5},\"ep3\":{:.6},\"op3\":{:.6},\"z0\":{:.5},\"ee\":{:.6},\"oo\":{:.6},\"mixed\":{:.6},\"r_broken_snake\":{},\"lean_ub_snake\":{:.6}}}",
        st.step,
        st.stage.replace('"', "'"),
        st.s_norm,
        st.holes,
        st.holes_lo,
        st.holes_hi,
        st.ocoll,
        st.ocoll_lo,
        st.ocoll_hi,
        st.pair_pct,
        st.ep3,
        st.op3,
        st.z0_share,
        st.ee_norm,
        st.oo_norm,
        st.mixed_norm,
        st.r_broken_snake,
        st.lean_ub_snake,
    )
}

fn print_report_json(r: &TransformReport) {
    let b = &r.before;
    let a = &r.after;
    let fd = &r.final_diag;
    let stages_js: Vec<String> = r.stage_snapshots.iter().map(format_stage_json).collect();
    println!(
        "{{\"shape\":\"{}\",\"cfg\":\"{}\",\"n\":{},\"T\":{},\"q_count\":{},\"q_max\":{},\"candidates\":{},\"applied\":{},\"blocked_preserve\":{},\"blocked_accept\":{},\"traced\":{},\"inc\":{},\"dec\":{},\"eq\":{},\"min_delta_S\":{},\"max_delta_S\":{},\"S_before\":{},\"S_after\":{},\"c_before\":{:.7},\"c_after\":{:.7},\"dc\":{:.7},\"cap_before\":{:.7},\"cap_after\":{:.7},\"forced_even_before\":{:.7},\"forced_even_after\":{:.7},\"forced_odd_before\":{:.7},\"forced_odd_after\":{:.7},\"holes_before\":{:.7},\"holes_after\":{:.7},\"odd_coll_before\":{:.7},\"odd_coll_after\":{:.7},\"z0_before\":{:.5},\"z0_after\":{:.5},\"mu_before\":{:.5},\"mu_after\":{:.5},\"mu_even_before\":{:.5},\"mu_even_after\":{:.5},\"defect_before\":[{},{},{},{}],\"defect_after\":[{},{},{},{}],\"final_diag\":{},\"stages\":[{}]}}",
        r.shape_label.replace('"', "'"),
        r.cfg_tag.replace('"', "'"),
        b.n, b.t, r.q_count, r.q_max_eff, r.candidates, r.applied, r.blocked_preserve, r.blocked_accept,
        r.traced, r.inc, r.dec, r.eq, r.min_delta_s, r.max_delta_s,
        b.s, a.s, b.s_norm, a.s_norm, a.s_norm - b.s_norm,
        b.cap, a.cap, b.forced_even, a.forced_even, b.forced_odd, a.forced_odd,
        b.holes, a.holes, b.odd_coll, a.odd_coll,
        b.z0_share, a.z0_share, b.mu, a.mu, b.mu_even, a.mu_even,
        b.defect[0], b.defect[1], b.defect[2], b.defect[3],
        a.defect[0], a.defect[1], a.defect[2], a.defect[3],
        format_stage_json(fd),
        stages_js.join(","),
    );
}

fn print_stage_log(r: &TransformReport) {
    if r.stage_snapshots.is_empty() {
        return;
    }
    let total = r.applied;
    println!(
        "  [stage-log {} | {} | total_swaps={}]",
        r.shape_label, r.cfg_tag, total
    );
    for st in &r.stage_snapshots {
        println!(
            "    step={:4} (rem={:4}, {:>5}): S={:.5} holes={:.4}({:.3}/{:.3}) ocoll={:.4}({:.3}/{:.3}) pair={:4.0}% Ep3={:.4} Op3={:.4} z0={:.3} ee={:.4} oo={:.4} mix={:.4} r={:3} LeanUB={:.4}",
            st.step,
            total.saturating_sub(st.step),
            st.stage,
            st.s_norm,
            st.holes,
            st.holes_lo,
            st.holes_hi,
            st.ocoll,
            st.ocoll_lo,
            st.ocoll_hi,
            st.pair_pct * 100.0,
            st.ep3,
            st.op3,
            st.z0_share,
            st.ee_norm,
            st.oo_norm,
            st.mixed_norm,
            st.r_broken_snake,
            st.lean_ub_snake,
        );
    }
}

fn print_table_header() {
    println!(
        "{:<24} {:<24} {:>5} {:>8} {:>8} {:>9} {:>7}->{:<7} {:>7}->{:<7} {:>7}->{:<7} {:>5}->{:<5} {:>12} {:>13}",
        "shape", "sliders", "swaps", "c_orig", "c_new", "delta_c",
        "cap0", "cap1", "hole0", "hole1", "odd0", "odd1",
        "z0_0", "z0_1", "def(2,3,5)1", "mono(+/-/=)"
    );
    println!("{}", "-".repeat(162));
}

fn print_report_row(r: &TransformReport) {
    let b = &r.before;
    let a = &r.after;
    let mono = if r.traced {
        format!("{}/{}/{}", r.inc, r.dec, r.eq)
    } else {
        "-".to_string()
    };
    let defs = format!("{},{},{}", a.defect[0], a.defect[1], a.defect[2]);
    println!(
        "{:<24} {:<24} {:>5} {:>8.5} {:>8.5} {:>+9.5} {:>7.4}->{:<7.4} {:>7.4}->{:<7.4} {:>7.4}->{:<7.4} {:>5.3}->{:<5.3} {:>12} {:>13}",
        r.shape_label,
        r.cfg_tag,
        r.applied,
        b.s_norm,
        a.s_norm,
        a.s_norm - b.s_norm,
        b.cap, a.cap,
        b.holes, a.holes,
        b.odd_coll, a.odd_coll,
        b.z0_share, a.z0_share,
        defs,
        mono,
    );
}

fn print_transform_help() {
    eprintln!(
        r#"e34cells qlattice (alias: transform) — Parameterized q-lattice, --action snake, & rechaining engine

USAGE:
  e34cells qlattice (--design NAME|--all-shapes|--digit b,K|--lanes SPEC|--file LANES|--perm PATH) --m M [SLIDERS...]

SHAPES (--design NAME):
  All 32 embedded built-in lane designs (best1, 4717, 523, 6277, t4g8, record_2phase, record_3phase,
    snake, two_snakes, agent03, agent16, min53_8, min53_16, minodd_8, phase16_best, cells_t8_g12, ...)
  PLUS: increasing, decreasing, random:SEED, mountain, mountain-all, tent, fstar, open-chain
  OR:   --lanes "A0,B0,b0;A1,B1,b1;..." [--delay D]   (open-chain lane family via chain_perm)

THE 4 SLIDERS:
  [Your Slider 1 — Modulus & q/n scale]
    --q-mode MODE      first | primes | prime-powers | all | divisors:M | list:2,3,5 (default: primes)
    --q-frac LIST      q_max = floor(frac * n), e.g. 0.05 or sweep 0.02,0.05,0.1,0.25,0.5 (default: 0.5)
    --q-max Q          Explicit max modulus (overrides --q-frac)
    --q Q              Shorthand for `--q-mode first --q-max Q` (only the single modulus Q)

  [Your Slider 2 — Swap action & reach]
    Per-q actions:     pull-q | push-q | break-hit | assemble | assemble-pull | sort-asc | sort-desc |
                       rev-lattice | pair-flat | cluster-left | cluster-right (default: pull-q)
    Global actions:    snake (alias to-snake) | snake-q1 (alias full-snake) | snake-odd-even |
                       flat-canon | eo-stable | eo-flat | random-swaps
    --steps LIST       Max swaps/passes (0 = fixed point / full canonical run; comma list sweeps;
                       defaults to 0 for global canonical actions and 1 for per-q / random-swaps)
    --seed S           Deterministic SplitMix64 seed for `random-swaps` (default: 1)

  [Mathematician Slider 3 — Frozen colour invariant & lattice definition]
    --preserve LIST    Require pi[a] == pi[b] (mod M), freezing EVERY prefix sum mod M (0 = off; e.g. 0,2,6,30)
    --lattice KIND     index ((i+1)%q==0, default) | value (pi[i]%q==0, freezes mod-q colours) | prefix0 (P[i]%q==0)

  [Mathematician Slider 4 — Acceptance / compression monotonicity gate]
    --accept RULE      always | monotone-S | strict-S | dec-S | strict-dec-S | monotone-cap | monotone-moment | window-gt
    --windows W        Number of equal windows for `window-gt` (default: 4)

OTHER OPTIONS:
  --problem 34|odd     Count distinct sums in #34 (v) or odd problem (2v+1) (default: 34)
  --trace              Measure exact S after every swap (reports inc/dec/eq & min/max delta_S)
  --stage-log          Log milestone snapshots: holes(lo/hi), ocoll(lo/hi), pair%, Ep3, Op3, ee/oo/mix, LeanUB(r)
  --json               Emit JSON lines (including final_diag and stages array)
  --out-perm PATH      Write transformed permutation (last row) to PATH (pipeable into `e34cells bands --perm`)
  --threads T          Parallel workers for sweeps / --all-shapes"#
    );
}

pub fn cmd_transform(args: &[String], default_threads: usize) -> Result<(), String> {
    if args.is_empty() || args.iter().any(|a| a == "-h" || a == "--help") {
        print_transform_help();
        return Ok(());
    }

    let mut design: Option<String> = None;
    let mut all_shapes = false;
    let mut digit: Option<(usize, usize)> = None;
    let mut lanes_spec: Option<String> = None;
    let mut delay: i64 = 1;
    let mut lane_file: Option<PathBuf> = None;
    let mut perm_file: Option<PathBuf> = None;
    let mut m: i64 = 200;
    let mut m_set = false;

    let mut base_cfg = TransformCfg::default();
    let mut q_fracs: Vec<f64> = vec![0.5];
    let mut q_frac_set = false;
    let mut steps_list: Vec<usize> = vec![1];
    let mut steps_set = false;
    let mut preserve_list: Vec<usize> = vec![0];
    let mut json_out = false;
    let mut out_perm: Option<PathBuf> = None;
    let mut threads = default_threads;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--design" | "-d" => {
                i += 1;
                design = Some(args.get(i).ok_or("--design needs value")?.clone());
            }
            "--all-shapes" => all_shapes = true,
            "--digit" => {
                i += 1;
                let s = args.get(i).ok_or("--digit needs b,K")?;
                let mut parts = s.split(',');
                let b: usize = parts.next().ok_or("bad --digit")?.parse().map_err(|_| "bad b")?;
                let k: usize = parts.next().ok_or("bad --digit")?.parse().map_err(|_| "bad K")?;
                digit = Some((b, k));
            }
            "--lanes" => {
                i += 1;
                lanes_spec = Some(args.get(i).ok_or("--lanes needs A,B,beta;...")?.clone());
            }
            "--delay" => {
                i += 1;
                delay = args
                    .get(i)
                    .ok_or("--delay needs int")?
                    .parse()
                    .map_err(|_| "bad --delay")?;
            }
            "--file" | "-f" => {
                i += 1;
                lane_file = Some(PathBuf::from(args.get(i).ok_or("--file needs path")?));
            }
            "--perm" => {
                i += 1;
                perm_file = Some(PathBuf::from(args.get(i).ok_or("--perm needs path")?));
            }
            "--m" | "--n" => {
                i += 1;
                m = args.get(i).ok_or("--m needs int")?.parse().map_err(|_| "bad --m")?;
                m_set = true;
            }
            "--q-mode" => {
                i += 1;
                base_cfg.q_mode = parse_q_mode(args.get(i).ok_or("--q-mode needs value")?)?;
            }
            "--q-frac" => {
                i += 1;
                q_fracs = parse_f64_list(args.get(i).ok_or("--q-frac needs value")?)?;
                q_frac_set = true;
            }
            "--q-max" => {
                i += 1;
                base_cfg.q_max = Some(
                    args.get(i)
                        .ok_or("--q-max needs int")?
                        .parse()
                        .map_err(|_| "bad --q-max")?,
                );
            }
            "--q" => {
                i += 1;
                let q: usize = args.get(i).ok_or("--q needs int")?.parse().map_err(|_| "bad --q")?;
                base_cfg.q_mode = QMode::First;
                base_cfg.q_max = Some(q);
            }
            "--action" => {
                i += 1;
                base_cfg.action = parse_action(args.get(i).ok_or("--action needs value")?)?;
            }
            "--steps" => {
                i += 1;
                steps_list = parse_usize_list(args.get(i).ok_or("--steps needs value")?)?;
                steps_set = true;
            }
            "--seed" => {
                i += 1;
                base_cfg.seed = args
                    .get(i)
                    .ok_or("--seed needs int")?
                    .parse()
                    .map_err(|_| "bad --seed")?;
            }
            "--preserve" => {
                i += 1;
                preserve_list = parse_usize_list(args.get(i).ok_or("--preserve needs value")?)?;
            }
            "--lattice" => {
                i += 1;
                base_cfg.lattice = parse_lattice(args.get(i).ok_or("--lattice needs value")?)?;
            }
            "--accept" => {
                i += 1;
                base_cfg.accept = parse_accept(args.get(i).ok_or("--accept needs value")?)?;
            }
            "--windows" => {
                i += 1;
                base_cfg.windows = args
                    .get(i)
                    .ok_or("--windows needs int")?
                    .parse()
                    .map_err(|_| "bad --windows")?;
            }
            "--problem" | "-p" => {
                i += 1;
                match args.get(i).ok_or("--problem needs value")?.as_str() {
                    "34" => base_cfg.odd_problem = false,
                    "odd" => base_cfg.odd_problem = true,
                    other => return Err(format!("invalid --problem {other:?} (34|odd)")),
                }
            }
            "--trace" => base_cfg.trace_swaps = true,
            "--stage-log" => base_cfg.stage_log = true,
            "--json" => json_out = true,
            "--out-perm" => {
                i += 1;
                out_perm = Some(PathBuf::from(args.get(i).ok_or("--out-perm needs path")?));
            }
            "--threads" | "-t" => {
                i += 1;
                threads = args
                    .get(i)
                    .ok_or("--threads needs int")?
                    .parse()
                    .map_err(|_| "bad --threads")?;
            }
            other => return Err(format!("unknown transform/qlattice option {other:?}")),
        }
        i += 1;
    }

    // Default to full canonical run (`--steps 0`) for global canonical actions unless overridden.
    if !steps_set && base_cfg.action.is_global() && base_cfg.action != SwapAction::RandomSwaps {
        steps_list = vec![0];
    }

    // Build list of input shapes.
    let mut shapes: Vec<(String, Vec<i64>)> = Vec::new();
    if all_shapes {
        // Choose comparable sizes near `m` (~192-256 by default) across all canonical shapes.
        let target_n = if m_set { m } else { 256 };
        let m_snake = (target_n / 2).max(4);
        let m_best1 = (target_n / 8).max(4);
        let m_4717 = (target_n / 16).max(4);
        let m_523 = (target_n / 8).max(4);
        let m_t4g8 = (target_n / 128).max(2);
        let m_min8 = (target_n / 8).max(4);
        for (nm, mm) in [
            ("best1", m_best1),
            ("523", m_523),
            ("4717", m_4717),
            ("t4g8", m_t4g8),
            ("snake", m_snake),
            ("min53_8", m_min8),
            ("minodd_8", m_min8),
            ("mountain", target_n),
            ("mountain-all", target_n),
            ("tent", target_n),
            ("fstar", target_n),
            ("open-chain", target_n),
            ("increasing", target_n),
            ("decreasing", target_n),
            ("random:1", target_n),
        ] {
            shapes.push(build_shape_perm(nm, mm)?);
        }
    } else if let Some(p) = perm_file {
        let v = load_first_perm(&p)?;
        shapes.push((format!("perm (n={})", v.len()), v));
    } else if let Some(spec) = lanes_spec {
        let ilanes = parse_lanes(&spec)?;
        let v = chain_perm(&ilanes, delay, m);
        shapes.push((format!("lanes(r={},d={delay},n={})", ilanes.len(), v.len()), v));
    } else if let Some(p) = lane_file {
        let v = values(&Source::File(p.clone()), m)?;
        shapes.push((format!("file (m={m}, n={})", v.len()), v));
    } else if let Some((b, k)) = digit {
        let v = values(&Source::Digit(b, k), m)?;
        shapes.push((format!("digit({b},{k}) (n={})", v.len()), v));
    } else if let Some(nm) = design {
        shapes.push(build_shape_perm(&nm, m)?);
    } else {
        return Err("specify --design NAME, --all-shapes, --digit b,K, --lanes SPEC, --file LANES, or --perm PATH".into());
    }

    // Build grid of slider jobs.
    let mut jobs: Vec<(usize, TransformCfg, String)> = Vec::new();
    let act_label = match base_cfg.action {
        SwapAction::Snake => "snake",
        SwapAction::SnakeQ1 => "snake-q1",
        SwapAction::SnakeOddEven => "snake-oe",
        SwapAction::FlatCanon => "flat-canon",
        SwapAction::EoStable => "eo-stable",
        SwapAction::EoFlat => "eo-flat",
        SwapAction::RandomSwaps => "rand-swaps",
        _ => "",
    };
    for s_idx in 0..shapes.len() {
        for &qf in &q_fracs {
            for &st in &steps_list {
                for &pr in &preserve_list {
                    let mut c = base_cfg.clone();
                    if q_frac_set {
                        c.q_max = None;
                        c.q_frac = qf;
                    }
                    c.steps = st;
                    c.preserve = pr;
                    let st_tag = if st == 0 && c.action != SwapAction::RandomSwaps {
                        "st=all".to_string()
                    } else {
                        format!("st={st}")
                    };
                    let pr_tag = format!("p={pr}");
                    let tag = if c.action.is_global() {
                        format!("{act_label} {st_tag} {pr_tag}")
                    } else {
                        let q_tag = if let Some(qm) = c.q_max {
                            format!("q={qm}")
                        } else {
                            format!("q/n={qf:.2}")
                        };
                        format!("{q_tag} {st_tag} {pr_tag}")
                    };
                    jobs.push((s_idx, c, tag));
                }
            }
        }
    }

    let n_jobs = jobs.len();
    let n_threads = threads.max(1).min(n_jobs.max(1));
    let next_idx = AtomicUsize::new(0);
    let results: Vec<std::sync::Mutex<Option<Result<TransformReport, String>>>> =
        (0..n_jobs).map(|_| std::sync::Mutex::new(None)).collect();

    std::thread::scope(|sc| {
        for _ in 0..n_threads {
            sc.spawn(|| loop {
                let j = next_idx.fetch_add(1, Ordering::Relaxed);
                if j >= n_jobs {
                    break;
                }
                let (s_idx, ref cfg, ref tag) = jobs[j];
                let (ref label, ref perm) = shapes[s_idx];
                let r = run_transform(label, perm, cfg, tag);
                *results[j].lock().unwrap() = Some(r);
            });
        }
    });

    if !json_out {
        print_table_header();
    }
    let mut last_perm: Option<Vec<i64>> = None;
    for cell in results {
        let r = cell.into_inner().unwrap().unwrap()?;
        if json_out {
            print_report_json(&r);
        } else {
            print_report_row(&r);
            if base_cfg.stage_log {
                print_stage_log(&r);
            }
        }
        last_perm = Some(r.perm_after);
    }

    if let (Some(path), Some(p)) = (out_perm, last_perm) {
        let line: Vec<String> = p.iter().map(|x| x.to_string()).collect();
        fs::write(&path, format!("{}\n", line.join(" ")))
            .map_err(|e| format!("failed to write {}: {e}", path.display()))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::designs::{builtin_blocks, BUILTIN_DESIGN_NAMES};
    use crate::lattice::build_perm;

    #[test]
    fn test_value_lattice_preserves_mod_q_prefixes() {
        let (_, base) = build_shape_perm("random:42", 96).unwrap();
        for q in [2usize, 3, 5, 7] {
            let mut cfg = TransformCfg::default();
            cfg.q_mode = QMode::First;
            cfg.q_max = Some(q);
            cfg.steps = 0;
            cfg.action = SwapAction::SortAsc;
            cfg.lattice = LatticeKind::Value;
            let rep = run_transform("rand", &base, &cfg, "t").unwrap();
            // Every prefix sum mod q must be 100% identical!
            let mut p0 = 0i64;
            let mut p1 = 0i64;
            for i in 0..base.len() {
                p0 += base[i];
                p1 += rep.perm_after[i];
                assert_eq!(
                    p0.rem_euclid(q as i64),
                    p1.rem_euclid(q as i64),
                    "mod-{q} prefix shifted at i={i}"
                );
            }
        }
    }

    #[test]
    fn test_preserve_guard_freezes_mod_m_prefixes() {
        let (_, base) = build_shape_perm("best1", 12).unwrap(); // n = 96, 5:3
        let mut cfg = TransformCfg::default();
        cfg.q_mode = QMode::Primes;
        cfg.q_frac = 0.5;
        cfg.action = SwapAction::PullQ;
        cfg.steps = 0;
        cfg.preserve = 2; // freeze 5:3 parity!
        let rep = run_transform("best1", &base, &cfg, "t").unwrap();
        assert_eq!(rep.before.defect[0], 0);
        assert_eq!(rep.after.defect[0], 0);
        let mut p0 = 0i64;
        let mut p1 = 0i64;
        for i in 0..base.len() {
            p0 += base[i];
            p1 += rep.perm_after[i];
            assert_eq!(p0 & 1, p1 & 1);
        }
    }

    #[test]
    fn test_monotone_s_and_monotone_cap_never_drop() {
        let (_, base) = build_shape_perm("fstar", 96).unwrap();
        let mut cfg_s = TransformCfg::default();
        cfg_s.q_mode = QMode::Primes;
        cfg_s.action = SwapAction::SortAsc;
        cfg_s.steps = 2;
        cfg_s.accept = AcceptRule::MonotoneS;
        let rs = run_transform("fstar", &base, &cfg_s, "ms").unwrap();
        assert!(rs.after.s >= rs.before.s);
        assert_eq!(rs.dec, 0);

        let mut cfg_c = TransformCfg::default();
        cfg_c.q_mode = QMode::Primes;
        cfg_c.action = SwapAction::PullQ;
        cfg_c.steps = 0;
        cfg_c.accept = AcceptRule::MonotoneCap;
        let rc = run_transform("fstar", &base, &cfg_c, "mc").unwrap();
        assert!(rc.after.cap + 1e-12 >= rc.before.cap);
    }

    #[test]
    fn test_all_builtin_shapes_valid_perms() {
        let mut seen = Vec::new();
        for (idx, (nm, m)) in [
            ("mountain", 64),
            ("mountain-all", 64),
            ("tent", 64),
            ("fstar", 64),
            ("open-chain", 46),
            ("increasing", 64),
            ("decreasing", 64),
        ]
        .iter()
        .enumerate()
        {
            let (_, v) = build_shape_perm(nm, *m).unwrap();
            assert!(
                is_valid_perm_1_to_n(&v, &mut seen, (idx + 1) as u32),
                "shape {nm} not a valid perm"
            );
        }
    }

    #[test]
    fn test_all_actions_preserve_bijection() {
        let (_, base) = build_shape_perm("random:9", 64).unwrap();
        for act in [
            SwapAction::PullQ,
            SwapAction::PushQ,
            SwapAction::BreakHit,
            SwapAction::Assemble,
            SwapAction::AssemblePull,
            SwapAction::SortAsc,
            SwapAction::SortDesc,
            SwapAction::RevLattice,
            SwapAction::PairFlat,
            SwapAction::ClusterLeft,
            SwapAction::ClusterRight,
            SwapAction::Snake,
            SwapAction::SnakeQ1,
            SwapAction::SnakeOddEven,
            SwapAction::FlatCanon,
            SwapAction::EoStable,
            SwapAction::EoFlat,
            SwapAction::RandomSwaps,
        ] {
            let mut cfg = TransformCfg::default();
            cfg.q_mode = QMode::List(vec![2, 3, 5]);
            cfg.action = act;
            cfg.steps = 3;
            let rep = run_transform("r9", &base, &cfg, "a").unwrap();
            assert_eq!(rep.perm_after.len(), 64);
        }
    }

    #[test]
    fn test_assemble_places_multiples_on_index_lattice() {
        let (_, base) = build_shape_perm("random:17", 60).unwrap();
        for q in [2usize, 3, 5] {
            let mut cfg = TransformCfg::default();
            cfg.q_mode = QMode::First;
            cfg.q_max = Some(q);
            cfg.lattice = LatticeKind::Index;
            cfg.action = SwapAction::Assemble;
            cfg.steps = 0;
            let rep = run_transform("r17", &base, &cfg, "asm").unwrap();
            for (i, &val) in rep.perm_after.iter().enumerate() {
                assert_eq!(
                    (i + 1) % q == 0,
                    val.rem_euclid(q as i64) == 0,
                    "q={q} mismatch at 1-based idx {}",
                    i + 1
                );
            }
        }
    }

    #[test]
    fn test_action_snake_hits_exact_snake_and_is_fixed_point() {
        let n = 64usize;
        let m = n / 2;
        let expected: Vec<i64> = (1..=m as i64).flat_map(|k| [k, (n as i64) + 1 - k]).collect();
        for shape in ["random:3", "best1", "523", "increasing"] {
            let mm = match shape {
                "best1" | "523" => 8,
                _ => n as i64,
            };
            let (_, base) = build_shape_perm(shape, mm).unwrap();
            let mut cfg = TransformCfg::default();
            cfg.action = SwapAction::Snake;
            cfg.steps = 0;
            cfg.stage_log = true;
            let rep = run_transform(shape, &base, &cfg, "snake").unwrap();
            assert_eq!(rep.perm_after, expected, "shape {shape} did not hit exact 1/4 snake");
            assert_eq!(rep.final_diag.r_broken_snake, 0);
            assert!((rep.final_diag.pair_pct - 1.0).abs() < 1e-12);
            assert!(!rep.stage_snapshots.is_empty());

            // Second application on the exact snake must be a 0-swap fixed point.
            let rep2 = run_transform("snake", &rep.perm_after, &cfg, "snake2").unwrap();
            assert_eq!(rep2.applied, 0);
            assert_eq!(rep2.perm_after, expected);
        }
    }

    #[test]
    fn test_action_snake_q1_and_odd_even() {
        let (_, base) = build_shape_perm("random:5", 48).unwrap();
        let expected_q1: Vec<i64> = (1..=24i64).flat_map(|k| [k, 49 - k]).collect();
        let mut cfg = TransformCfg::default();
        cfg.action = SwapAction::SnakeQ1;
        cfg.steps = 0;
        let r1 = run_transform("r5", &base, &cfg, "q1").unwrap();
        assert_eq!(r1.perm_after, expected_q1);

        cfg.action = SwapAction::SnakeOddEven;
        let r2 = run_transform("r5", &base, &cfg, "oe").unwrap();
        let expected_oe: Vec<i64> = (0..24i64).flat_map(|k| [2 * k + 1, 48 - 2 * k]).collect();
        assert_eq!(r2.perm_after, expected_oe);
        assert!((r2.final_diag.pair_pct - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_action_flat_canon_and_eo_flat_fixed_points() {
        let (_, base) = build_shape_perm("random:11", 64).unwrap();
        let mut cfg = TransformCfg::default();
        cfg.action = SwapAction::FlatCanon;
        cfg.steps = 0;
        let r1 = run_transform("r11", &base, &cfg, "flat").unwrap();
        assert!((r1.final_diag.pair_pct - 1.0).abs() < 1e-12);
        // Fixed point on F_flat: 0 swaps on second pass!
        let r1_fp = run_transform("flat", &r1.perm_after, &cfg, "flat2").unwrap();
        assert_eq!(r1_fp.applied, 0);

        cfg.action = SwapAction::EoFlat;
        let r2 = run_transform("r11", &base, &cfg, "eof").unwrap();
        // Left half all even, right half odd pairs summing to n = 64.
        assert!(r2.perm_after[..32].iter().all(|&x| x % 2 == 0));
        assert!(r2.perm_after[32..].iter().all(|&x| x % 2 != 0));
        for k in 0..16 {
            assert_eq!(r2.perm_after[32 + 2 * k] + r2.perm_after[32 + 2 * k + 1], 64);
        }
        let r2_fp = run_transform("eof", &r2.perm_after, &cfg, "eof2").unwrap();
        assert_eq!(r2_fp.applied, 0);
    }

    #[test]
    fn test_accept_dec_s_never_increases() {
        let (_, base) = build_shape_perm("best1", 12).unwrap();
        let mut cfg = TransformCfg::default();
        cfg.action = SwapAction::Snake;
        cfg.steps = 0;
        cfg.accept = AcceptRule::DecS;
        let r = run_transform("best1", &base, &cfg, "dec").unwrap();
        assert!(r.after.s <= r.before.s);
        assert_eq!(r.inc, 0);
    }

    #[test]
    fn test_random_swaps_obeys_lean_snake_retention_bound() {
        let (_, snake) = build_shape_perm("snake", 64).unwrap(); // n = 128
        for k in [0usize, 1, 2, 4, 8, 16, 32] {
            let mut cfg = TransformCfg::default();
            cfg.action = SwapAction::RandomSwaps;
            cfg.steps = k;
            cfg.seed = 7;
            let r = run_transform("snake", &snake, &cfg, "ret").unwrap();
            assert_eq!(r.applied, k);
            assert!(r.final_diag.r_broken_snake <= 2 * k);
            // Exact Lean theorem `snake_r_broken_pairs_bound`: S <= m^2 + (r^2 + 5r + 3)m.
            assert!(
                r.after.s_norm <= r.final_diag.lean_ub_snake + 1e-12,
                "k={k}: S/n^2={} exceeded Lean UB {}",
                r.after.s_norm,
                r.final_diag.lean_ub_snake
            );
        }
    }

    #[test]
    fn test_all_builtin_designs_parse_and_build() {
        // 41, and since 2026-12-17 flat_alive_right and flat_alive_both (FAM-174): every one must still parse and be a permutation
        assert_eq!(BUILTIN_DESIGN_NAMES.len(), 43);
        let mut seen = Vec::new();
        for (idx, &nm) in BUILTIN_DESIGN_NAMES.iter().enumerate() {
            let blocks = builtin_blocks(nm).unwrap_or_else(|e| panic!("failed to parse {nm}: {e}"));
            assert!(!blocks.is_empty(), "{nm} has no blocks");
            let p = build_perm(&blocks, 4, None);
            assert!(
                is_valid_perm_1_to_n(&p, &mut seen, (idx + 1) as u32),
                "embedded design {nm} failed perm check at m=4"
            );
        }
    }
}
