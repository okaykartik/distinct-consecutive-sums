//! `e34cells readings`: the repeat counts and the polar number of a construction, both ways (FAM-153, 2026-12-16).
//!
//! For each reading (v, 2v+1, 4v+3) and each size m, every run (i < j, sum P[j] - P[i]) is grouped by its sum.
//! Four kinds of run are kept apart: `odd` (odd sum, the polar record's own class), `even` (even sum), and the two
//! halves of `even`, `left` (both prefix sums even) and `right` (both odd).  Per kind:
//!   runs, distinct sums, lost sums (= runs - distinct), repeated sums (sums with two or more runs), pairs (pairs of
//!   runs with one sum), the deepest sum, and for each prime q:
//!   G[d] = the pairs whose start colours (prefix sums mod q) differ by d = later - earlier   (z by pairs)
//!   H[d] = the same with every repeated sum given weight 1, split over d in proportion to its own pairs
//!          (z per repeated sum; sum over d of H[d] = repeated sums)
//! Output: one JSON line per (reading, m).  The work is split by ranges of sums, so memory stays small at any n.

use crate::designs::{
    builtin_blocks, chain_perm, digit_lane_design, ilanes_partition, load_lane_file, parse_lanes,
    prime_open_chain_perm, record_perm,
};
use crate::lattice::{build_perm, parse_readings, Lane};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

const KINDS: [&str; 4] = ["odd", "even", "left", "right"];
const IBITS: u32 = 31; // start index i < 2^31

#[derive(Clone)]
struct Acc {
    runs: u64,
    distinct: u64,
    repeated: u64,
    pairs: u64,
    maxdepth: u64,
    g: Vec<u64>,
    h: Vec<f64>,
}

impl Acc {
    fn new(width: usize) -> Self {
        Acc { runs: 0, distinct: 0, repeated: 0, pairs: 0, maxdepth: 0, g: vec![0; width], h: vec![0.0; width] }
    }
    fn merge(&mut self, o: &Acc) {
        self.runs += o.runs;
        self.distinct += o.distinct;
        self.repeated += o.repeated;
        self.pairs += o.pairs;
        self.maxdepth = self.maxdepth.max(o.maxdepth);
        for (a, b) in self.g.iter_mut().zip(&o.g) {
            *a += *b;
        }
        for (a, b) in self.h.iter_mut().zip(&o.h) {
            *a += *b;
        }
    }
}

pub(crate) enum Source {
    Named(String),
    Digit(usize, usize),
    File(PathBuf),
    LaneChain(Vec<Lane>, i64),
    OpenChain(i64, i64), // (g_signed, shift) with m = prime p
    Increasing,
    Random(u64),
}

/// The arrangement at size m; a design's (named, digit, file, chain, open-chain) must be a permutation of 1..n, checked here.
pub(crate) fn values(src: &Source, m: i64) -> Result<Vec<i64>, String> {
    let v = values_unchecked(src, m)?;
    if matches!(
        src,
        Source::Named(_) | Source::Digit(..) | Source::File(_) | Source::LaneChain(..) | Source::OpenChain(..)
    ) {
        let mut s = v.clone();
        s.sort_unstable();
        if s.iter().enumerate().any(|(i, &x)| x != i as i64 + 1) {
            return Err(format!("the arrangement at m = {m} is not a permutation of 1..{}", v.len()));
        }
    }
    Ok(v)
}

fn values_unchecked(src: &Source, m: i64) -> Result<Vec<i64>, String> {
    match src {
        Source::Named(nm) => match nm.as_str() {
            "4717" | "523" | "6277" | "best1" => record_perm(nm, m),
            _ => Ok(build_perm(&builtin_blocks(nm)?, m, None)),
        },
        Source::Digit(b, k) => {
            let (bl, ln) = digit_lane_design(*b, *k)?;
            Ok(build_perm(&bl, m - 1, Some(&ln)))
        }
        Source::File(p) => Ok(build_perm(&load_lane_file(p)?, m, None)),
        Source::LaneChain(il, delay) => Ok(chain_perm(il, *delay, m)),
        Source::OpenChain(g, shift) => prime_open_chain_perm(m, *g, *shift),
        Source::Increasing => Ok((1..=m).collect()),
        Source::Random(seed) => {
            // splitmix64 + Fisher-Yates: the same order for the same (seed, n)
            let mut st = seed.wrapping_add((m as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
            let mut next = || {
                st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                let mut z = st;
                z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
                z ^ (z >> 31)
            };
            let mut v: Vec<i64> = (1..=m).collect();
            for i in (1..v.len()).rev() {
                let j = (next() % (i as u64 + 1)) as usize;
                v.swap(i, j);
            }
            Ok(v)
        }
    }
}

/// Group processing of one sum: `idx` holds the start indices of its runs in increasing order.
#[inline]
fn add_group(acc: &mut Acc, idx: &[u32], col: &[Vec<u8>], qs: &[usize], off: &[usize], cnt: &mut [u64], gs: &mut [u64]) {
    let k = idx.len() as u64;
    if k == 0 {
        return;
    }
    acc.runs += k;
    acc.distinct += 1;
    acc.maxdepth = acc.maxdepth.max(k);
    if k < 2 {
        return;
    }
    acc.repeated += 1;
    let p = k * (k - 1) / 2;
    acc.pairs += p;
    // cnt holds each q's counts twice over (2q slots), so the shifts d = c - c2 of the earlier runs read as one
    // contiguous run of slots: gs[d] += cnt[c + q - d] for d = 0..q
    cnt.fill(0);
    gs.fill(0);
    for &i in idx {
        let i = i as usize;
        for (qi, &q) in qs.iter().enumerate() {
            let c = col[qi][i] as usize;
            let cb = 2 * off[qi];
            let gb = off[qi];
            let src = &cnt[cb + c + 1..cb + c + q + 1];
            let dst = &mut gs[gb..gb + q];
            for d in 0..q {
                dst[d] += src[q - 1 - d];
            }
            cnt[cb + c] += 1;
            cnt[cb + c + q] += 1;
        }
    }
    let pf = p as f64;
    for t in 0..gs.len() {
        acc.g[t] += gs[t];
        acc.h[t] += gs[t] as f64 / pf;
    }
}

fn measure(v: &[i64], qs: &[usize], threads: usize) -> Result<Vec<Acc>, String> {
    measure_kinds(v, qs, threads, false)
}

/// The odd-sum runs only (the polar record of stage I, `polar.rs`): for each q, the pairs of runs with one odd sum by the
/// shift d = later - earlier of their start colours, and the number of such pairs.  The same bounded counter as
/// `readings` (memory O(n) per thread at any n); the even-sum runs are skipped when the runs are generated.
pub fn odd_shift_counts(v: &[i64], qs: &[usize], threads: usize) -> Result<(Vec<Vec<u64>>, u64), String> {
    if qs.iter().any(|&q| q < 2 || q > 255) {
        return Err("each q must be in 2..255".into());
    }
    let acc = measure_kinds(v, qs, threads, true)?;
    let mut out = Vec::with_capacity(qs.len());
    let mut o = 0;
    for &q in qs {
        out.push(acc[0].g[o..o + q].to_vec());
        o += q;
    }
    Ok((out, acc[0].pairs))
}

/// `odd_only`: keep the odd-sum runs alone (kinds even, left and right stay empty).
fn measure_kinds(v: &[i64], qs: &[usize], threads: usize, odd_only: bool) -> Result<Vec<Acc>, String> {
    let n = v.len();
    if n >= (1usize << IBITS) {
        return Err("n too large".into());
    }
    if v.iter().any(|&x| x <= 0) {
        return Err("values must be positive".into());
    }
    let mut pref = Vec::with_capacity(n + 1);
    pref.push(0i64);
    for &x in v {
        let s = *pref.last().unwrap() + x;
        pref.push(s);
    }
    let total = pref[n];
    let par: Vec<u8> = pref.iter().map(|&s| (s & 1) as u8).collect();
    let col: Vec<Vec<u8>> = qs.iter().map(|&q| pref.iter().map(|&s| s.rem_euclid(q as i64) as u8).collect()).collect();
    let mut off = Vec::with_capacity(qs.len());
    let mut width = 0usize;
    for &q in qs {
        off.push(width);
        width += q;
    }
    let nruns = (n as u64) * (n as u64 + 1) / 2;
    // sums are cut into ranges of width w; each range is ordered by a stable counting sort on the sum, and as the runs
    // are generated in increasing start i, the runs of one sum come out in increasing i (needed for the shift order)
    let target = (8 * n as u64).max(262_144);
    let w = ((target as u128 * total as u128 / nruns as u128) as u64).clamp(4096, 1 << 20) as i64;
    let nb = ((total + w - 1) / w).max(1) as usize; // sums in [1 + b*w, 1 + (b+1)*w)
    let nchunks = nb.min(16 * threads.max(1));
    let next = AtomicUsize::new(0);
    let out: Mutex<Vec<Acc>> = Mutex::new(vec![Acc::new(width); 4]);
    std::thread::scope(|sc| {
        for _ in 0..threads.max(1).min(nchunks) {
            sc.spawn(|| {
                let mut acc = vec![Acc::new(width); 4];
                let mut ptr = vec![0usize; n];
                let mut tmp: Vec<(u32, u32)> = Vec::new();
                let mut elems: Vec<u32> = Vec::new();
                let mut startv = vec![0u32; w as usize + 1];
                let mut cnt = vec![0u64; 2 * width];
                let mut gs = vec![0u64; width];
                let mut gl: Vec<u32> = Vec::new();
                let mut gr: Vec<u32> = Vec::new();
                loop {
                    let ch = next.fetch_add(1, Ordering::Relaxed);
                    if ch >= nchunks {
                        break;
                    }
                    let b0 = ch * nb / nchunks;
                    let b1 = (ch + 1) * nb / nchunks;
                    let lo0 = 1 + b0 as i64 * w;
                    for i in 0..n {
                        let t = pref[i] + lo0;
                        ptr[i] = pref.partition_point(|&x| x < t);
                    }
                    for b in b0..b1 {
                        let lo = 1 + b as i64 * w;
                        let hi = lo + w;
                        tmp.clear();
                        for i in 0..n {
                            let base = pref[i];
                            let mut j = ptr[i];
                            while j <= n && pref[j] - base < hi {
                                let s = pref[j] - base;
                                if !odd_only || (s & 1) == 1 {
                                    tmp.push(((s - lo) as u32, i as u32));
                                }
                                j += 1;
                            }
                            ptr[i] = j;
                        }
                        if tmp.is_empty() {
                            continue;
                        }
                        startv.fill(0);
                        for &(o, _) in &tmp {
                            startv[o as usize + 1] += 1;
                        }
                        for o in 0..w as usize {
                            startv[o + 1] += startv[o];
                        }
                        elems.resize(tmp.len(), 0);
                        for &(o, i) in &tmp {
                            let c = &mut startv[o as usize];
                            elems[*c as usize] = i;
                            *c += 1;
                        }
                        // now startv[o] = end of the runs with sum lo + o
                        let mut a = 0usize;
                        for o in 0..w as usize {
                            let e = startv[o] as usize;
                            if e == a {
                                continue;
                            }
                            let ga = &elems[a..e];
                            let sum = lo + o as i64;
                            if sum & 1 == 1 {
                                add_group(&mut acc[0], ga, &col, qs, &off, &mut cnt, &mut gs);
                            } else {
                                add_group(&mut acc[1], ga, &col, qs, &off, &mut cnt, &mut gs);
                                if ga.len() == 1 {
                                    let k = if par[ga[0] as usize] == 0 { 2 } else { 3 };
                                    add_group(&mut acc[k], ga, &col, qs, &off, &mut cnt, &mut gs);
                                } else {
                                    gl.clear();
                                    gr.clear();
                                    for &i in ga {
                                        if par[i as usize] == 0 {
                                            gl.push(i)
                                        } else {
                                            gr.push(i)
                                        }
                                    }
                                    add_group(&mut acc[2], &gl, &col, qs, &off, &mut cnt, &mut gs);
                                    add_group(&mut acc[3], &gr, &col, qs, &off, &mut cnt, &mut gs);
                                }
                            }
                            a = e;
                        }
                    }
                }
                let mut o = out.lock().unwrap();
                for k in 0..4 {
                    o[k].merge(&acc[k]);
                }
            });
        }
    });
    let res = out.into_inner().unwrap();
    if odd_only {
        // a run has an odd sum exactly when its two prefix sums differ in parity
        let even = par.iter().filter(|&&p| p == 0).count() as u64;
        let odd_runs = even * (n as u64 + 1 - even);
        if res[0].runs != odd_runs || res[1].runs != 0 {
            return Err(format!("odd run count mismatch: {} != {} (even {})", res[0].runs, odd_runs, res[1].runs));
        }
    } else if res[0].runs + res[1].runs != nruns {
        return Err(format!("run count mismatch: {} + {} != {}", res[0].runs, res[1].runs, nruns));
    }
    Ok(res)
}

fn parse_list<T: std::str::FromStr>(s: &str, what: &str) -> Result<Vec<T>, String> {
    let mut out = Vec::new();
    for t in s.split(',') {
        let t = t.trim();
        if t.is_empty() {
            continue;
        }
        if let Some((a, b)) = t.split_once(':') {
            // a:b inclusive range (integers only)
            let a: i64 = a.parse().map_err(|_| format!("bad {what} {t:?}"))?;
            let b: i64 = b.parse().map_err(|_| format!("bad {what} {t:?}"))?;
            for x in a..=b {
                out.push(x.to_string().parse::<T>().map_err(|_| format!("bad {what} {t:?}"))?);
            }
        } else {
            out.push(t.parse::<T>().map_err(|_| format!("bad {what} {t:?}"))?);
        }
    }
    Ok(out)
}

pub fn cmd_readings(args: &[String], default_threads: usize) -> Result<(), String> {
    let mut src: Option<Source> = None;
    let mut perm_path: Option<PathBuf> = None;
    let mut lanes_spec: Option<String> = None;
    let mut delay: i64 = 1;
    let mut label = String::new();
    let mut ms: Vec<i64> = Vec::new();
    let mut qs: Vec<usize> = vec![3, 5, 7, 11, 13];
    let mut reads: Vec<(String, i64, i64)> = vec![("v".into(), 1, 0), ("2v+1".into(), 2, 1), ("4v+3".into(), 4, 3)];
    let mut threads = default_threads;
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        let val = |i: usize| args.get(i + 1).cloned().ok_or(format!("{a} needs a value"));
        match a {
            "--design" => {
                let v = val(i)?;
                src = Some(match v.as_str() {
                    "increasing" => Source::Increasing,
                    s if s.starts_with("random") => Source::Random(s[6..].trim_start_matches(':').parse().unwrap_or(1)),
                    _ => Source::Named(v.clone()),
                });
                label = v;
                i += 1;
            }
            "--digit" => {
                let v = val(i)?;
                let p: Vec<usize> = parse_list(&v, "--digit")?;
                if p.len() != 2 {
                    return Err("--digit expects b,K".into());
                }
                src = Some(Source::Digit(p[0], p[1]));
                label = format!("digit {},{}", p[0], p[1]);
                i += 1;
            }
            "--file" => {
                let v = val(i)?;
                src = Some(Source::File(PathBuf::from(&v)));
                label = v;
                i += 1;
            }
            "--lanes" => {
                lanes_spec = Some(val(i)?);
                i += 1;
            }
            "--delay" => {
                delay = val(i)?.parse().map_err(|_| "bad --delay")?;
                i += 1;
            }
            "--open-chain" => {
                let v = val(i)?;
                let parts: Vec<&str> = v.split(':').collect();
                let p: i64 = parts[0].parse().map_err(|_| "bad prime p in --open-chain P[:G[:SHIFT]]")?;
                let g: i64 = if parts.len() >= 2 && !parts[1].is_empty() {
                    parts[1].parse().map_err(|_| "bad root g in --open-chain")?
                } else {
                    -2
                };
                let sh: i64 = if parts.len() >= 3 && !parts[2].is_empty() {
                    parts[2].parse().map_err(|_| "bad shift in --open-chain")?
                } else {
                    1
                };
                src = Some(Source::OpenChain(g, sh));
                ms = vec![p];
                label = format!("open_chain(p={p},g={g},sh={sh})");
                i += 1;
            }
            "--perm" => {
                perm_path = Some(PathBuf::from(val(i)?));
                i += 1;
            }
            "--m" => {
                ms = parse_list(&val(i)?, "--m")?;
                i += 1;
            }
            "--q" => {
                qs = parse_list(&val(i)?, "--q")?;
                i += 1;
            }
            "--readings" | "--reading" => {
                reads = parse_readings(&val(i)?)?;
                i += 1;
            }
            "--threads" => {
                threads = val(i)?.parse().map_err(|_| "bad --threads")?;
                i += 1;
            }
            o => return Err(format!("unknown option {o:?}")),
        }
        i += 1;
    }
    if let Some(ls) = lanes_spec {
        let il = parse_lanes(&ls)?;
        if !ilanes_partition(&il) {
            return Err("the lanes must cover 1..r*m once".into());
        }
        label = format!("chain {ls}, delay {delay}");
        src = Some(Source::LaneChain(il, delay));
    }
    if qs.iter().any(|&q| q < 2 || q > 255) {
        return Err("each q must be in 2..255".into());
    }
    let mut items: Vec<(String, i64, Vec<i64>)> = Vec::new();
    if let Some(p) = perm_path {
        for (j, base) in crate::bands::load_perms(&p)?.into_iter().enumerate() {
            crate::bands::check_perm(&base)?;
            let n = base.len() as i64;
            items.push((format!("{}#{}", p.display(), j + 1), n, base));
        }
    } else {
        let src = src.ok_or("give --design NAME (also increasing, random:SEED), --digit b,K, --file PATH, --lanes SPEC, --open-chain P[:G[:SHIFT]], or --perm PATH")?;
        if ms.is_empty() {
            return Err("give --m LIST".into());
        }
        for &m in &ms {
            let base = values(&src, m)?;
            items.push((label.clone(), m, base));
        }
    }
    for (item_label, m, base) in items {
        for (rname, a, b) in &reads {
            let v: Vec<i64> = base.iter().map(|&x| a * x + b).collect();
            let t0 = std::time::Instant::now();
            let acc = measure(&v, &qs, threads)?;
            let mut s = format!(
                "{{\"design\": \"{}\", \"reading\": \"{}\", \"m\": {}, \"n\": {}, \"seconds\": {:.2}",
                item_label.replace('\\', "/").replace('"', "'"),
                rname,
                m,
                v.len(),
                t0.elapsed().as_secs_f64()
            );
            for (k, kind) in KINDS.iter().enumerate() {
                let x = &acc[k];
                s.push_str(&format!(
                    ", \"{kind}\": {{\"runs\": {}, \"distinct\": {}, \"repeated\": {}, \"pairs\": {}, \"maxdepth\": {}",
                    x.runs, x.distinct, x.repeated, x.pairs, x.maxdepth
                ));
                let mut o = 0;
                for &q in &qs {
                    let g: Vec<String> = x.g[o..o + q].iter().map(|y| y.to_string()).collect();
                    let h: Vec<String> = x.h[o..o + q].iter().map(|y| format!("{:.6}", y)).collect();
                    s.push_str(&format!(", \"q{q}\": {{\"G\": [{}], \"H\": [{}]}}", g.join(", "), h.join(", ")));
                    o += q;
                }
                s.push('}');
            }
            s.push('}');
            println!("{s}");
        }
    }
    Ok(())
}
