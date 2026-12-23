//! `bands` (2026-12-16): every run of an arrangement by the parity of its sum, its colour side and its position in
//! the range of sums 1..=T, in K equal bands. For each parity and band: the targets (integers of that parity in the
//! band), the runs with a sum there, and the distinct sums reached. Then
//!   forced   = max(0, targets − runs)              (not enough runs land in the band: counting alone loses these)
//!   unforced = min(targets, runs) − distinct       (the runs were there and repeated a sum)
//! so that targets − distinct = forced + unforced in every band, and T − S is the sum of both over both parities.
//! Even sums are also split by side: left (both ends even prefix sums), right (both ends odd), right only.
//! Bitsets of T bits, one pass over the n(n + 1)/2 runs; no fitting is done here (driver: `synthesis/bands.py`).

use crate::readings::{values, Source};
use std::path::PathBuf;

const FINE: usize = 4096;

/// counts per fine bin, for one arrangement
pub(crate) struct Bins {
    pub n: usize,
    pub t: u64,
    pub e_points: usize,
    /// [bin] = (even targets, odd targets, left runs, right runs, cross runs, left distinct, right only, odd distinct)
    pub fine: Vec<[u64; 8]>,
}

pub(crate) fn measure(v: &[i64]) -> Bins {
    let n = v.len();
    let mut p = vec![0u64; n + 1];
    for i in 0..n {
        p[i + 1] = p[i] + v[i] as u64;
    }
    let t = p[n].max(1);
    let words = (t as usize >> 6) + 1;
    let mut lb = vec![0u64; words];
    let mut rb = vec![0u64; words];
    let mut ob = vec![0u64; words];
    // first sum of each fine bin: bin(s) = floor((s − 1)·FINE / T); start[b] = ceil(b·T / FINE) + 1
    let mut start = vec![0u64; FINE + 1];
    for b in 0..=FINE {
        start[b] = ((b as u128 * t as u128 + FINE as u128 - 1) / FINE as u128) as u64 + 1;
    }
    let bin = |s: u64| -> usize { (((s - 1) as u128 * FINE as u128) / t as u128) as usize };
    let mut fine = vec![[0u64; 8]; FINE];
    for i in 0..n {
        let ci = p[i] & 1;
        let mut b = bin(p[i + 1] - p[i]);
        for j in i + 1..=n {
            let s = p[j] - p[i];
            while s >= start[b + 1] {
                b += 1;
            }
            let (w, bit) = ((s >> 6) as usize, 1u64 << (s & 63));
            if s & 1 == 1 {
                ob[w] |= bit;
                fine[b][4] += 1;
            } else if ci == 0 {
                lb[w] |= bit;
                fine[b][2] += 1;
            } else {
                rb[w] |= bit;
                fine[b][3] += 1;
            }
        }
    }
    let mut b = 0usize;
    for s in 1..=t {
        while s >= start[b + 1] {
            b += 1;
        }
        let (w, bit) = ((s >> 6) as usize, 1u64 << (s & 63));
        if s & 1 == 1 {
            fine[b][1] += 1;
            if ob[w] & bit != 0 {
                fine[b][7] += 1;
            }
        } else {
            fine[b][0] += 1;
            if lb[w] & bit != 0 {
                fine[b][5] += 1;
            } else if rb[w] & bit != 0 {
                fine[b][6] += 1;
            }
        }
    }
    let e_points = p.iter().filter(|&&x| x & 1 == 0).count();
    Bins { n, t, e_points, fine }
}

/// the fine bins summed into K bands (K must divide FINE)
pub(crate) fn coarse(b: &Bins, k: usize) -> Vec<[u64; 8]> {
    let mut out = vec![[0u64; 8]; k];
    for (i, row) in b.fine.iter().enumerate() {
        let c = i * k / FINE;
        for x in 0..8 {
            out[c][x] += row[x];
        }
    }
    out
}

fn js(a: &[u64]) -> String {
    let s: Vec<String> = a.iter().map(|x| x.to_string()).collect();
    format!("[{}]", s.join(", "))
}

fn report(name: &str, b: &Bins, k: usize) -> String {
    let c = coarse(b, k);
    let col = |x: usize| -> Vec<u64> { c.iter().map(|r| r[x]).collect() };
    let (et, ot, lr, rr, xr, ld, ro, od) = (col(0), col(1), col(2), col(3), col(4), col(5), col(6), col(7));
    let mut tot = [0u64; 4]; // forced even, forced odd, unforced even, unforced odd
    for r in &c {
        let (er, ed) = (r[2] + r[3], r[5] + r[6]);
        tot[0] += r[0].saturating_sub(er);
        tot[1] += r[1].saturating_sub(r[4]);
        tot[2] += r[0].min(er) - ed;
        tot[3] += r[1].min(r[4]) - r[7];
    }
    let s: u64 = c.iter().map(|r| r[5] + r[6] + r[7]).sum();
    format!(
        "{{\"src\": \"{}\", \"n\": {}, \"T\": {}, \"S\": {}, \"e_points\": {}, \"K\": {}, \"forced_even\": {}, \"forced_odd\": {}, \"unforced_even\": {}, \"unforced_odd\": {}, \"even_targets\": {}, \"left_runs\": {}, \"right_runs\": {}, \"left\": {}, \"right_only\": {}, \"odd_targets\": {}, \"cross_runs\": {}, \"odd\": {}}}",
        name.replace('\\', "/").replace('"', "'"), b.n, b.t, s, b.e_points, k, tot[0], tot[1], tot[2], tot[3],
        js(&et), js(&lr), js(&rr), js(&ld), js(&ro), js(&ot), js(&xr), js(&od)
    )
}

pub(crate) fn load_perms(path: &PathBuf) -> Result<Vec<Vec<i64>>, String> {
    let txt = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut out = Vec::new();
    for (ln, line) in txt.lines().enumerate() {
        let l = line.trim();
        if l.is_empty() || l.starts_with('#') {
            continue;
        }
        let v: Vec<i64> = l
            .split(|c: char| c.is_whitespace() || c == ',')
            .filter(|x| !x.is_empty())
            .map(|x| x.parse::<i64>().map_err(|_| format!("{} line {}: bad value {x:?}", path.display(), ln + 1)))
            .collect::<Result<_, _>>()?;
        out.push(v);
    }
    Ok(out)
}

pub(crate) fn check_perm(v: &[i64]) -> Result<(), String> {
    let n = v.len();
    let mut seen = vec![false; n + 1];
    for &x in v {
        if x < 1 || x as usize > n || seen[x as usize] {
            return Err(format!("not a permutation of 1..{n}"));
        }
        seen[x as usize] = true;
    }
    Ok(())
}

pub fn cmd_bands(args: &[String]) -> Result<(), String> {
    let mut src: Option<(String, Source)> = None;
    let mut perm: Option<PathBuf> = None;
    let mut ms: Vec<i64> = Vec::new();
    let mut ks: Vec<usize> = vec![2, 8, 32];
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        let val = |i: usize| args.get(i + 1).cloned().ok_or(format!("{a} needs a value"));
        match a {
            "--design" => {
                let v = val(i)?;
                let s = match v.as_str() {
                    "increasing" => Source::Increasing,
                    x if x.starts_with("random") => Source::Random(x[6..].trim_start_matches(':').parse().unwrap_or(1)),
                    _ => Source::Named(v.clone()),
                };
                src = Some((v, s));
                i += 1;
            }
            "--file" => {
                let v = val(i)?;
                src = Some((v.clone(), Source::File(PathBuf::from(&v))));
                i += 1;
            }
            "--perm" => {
                perm = Some(PathBuf::from(val(i)?));
                i += 1;
            }
            "--m" => {
                ms = val(i)?.split(',').map(|x| x.trim().parse().map_err(|_| format!("bad --m value {x:?}"))).collect::<Result<_, _>>()?;
                i += 1;
            }
            "--k" => {
                ks = val(i)?.split(',').map(|x| x.trim().parse().map_err(|_| format!("bad --k value {x:?}"))).collect::<Result<_, _>>()?;
                i += 1;
            }
            o => return Err(format!("unknown option {o:?}")),
        }
        i += 1;
    }
    for &k in &ks {
        if k == 0 || FINE % k != 0 {
            return Err(format!("--k {k} must divide {FINE}"));
        }
    }
    let mut perms: Vec<(String, Vec<i64>)> = Vec::new();
    if let Some(p) = perm {
        for (j, v) in load_perms(&p)?.into_iter().enumerate() {
            perms.push((format!("{}#{}", p.display(), j + 1), v));
        }
    } else {
        let (name, s) = src.ok_or("give --design NAME (also increasing, random:SEED), --file LANES or --perm PATH")?;
        if ms.is_empty() {
            return Err("give --m with --design or --file".into());
        }
        for &m in &ms {
            perms.push((name.clone(), values(&s, m)?));
        }
    }
    for (name, v) in perms {
        check_perm(&v).map_err(|e| format!("{name}: {e}"))?;
        let b = measure(&v);
        for &k in &ks {
            println!("{}", report(&name, &b, k));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn bands_match_brute_force() {
        let mut st = 12345u64;
        for n in [1usize, 2, 3, 7, 16, 33, 60, 97] {
            let mut v: Vec<i64> = (1..=n as i64).collect();
            for i in (1..n).rev() {
                st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                v.swap(i, (st >> 33) as usize % (i + 1));
            }
            let mut p = vec![0i64; n + 1];
            for i in 0..n {
                p[i + 1] = p[i] + v[i];
            }
            let (mut all, mut left, mut right) = (HashSet::new(), HashSet::new(), HashSet::new());
            let (mut nl, mut nr, mut nx) = (0u64, 0u64, 0u64);
            for i in 0..n {
                for j in i + 1..=n {
                    let s = p[j] - p[i];
                    all.insert(s);
                    if s % 2 == 1 {
                        nx += 1;
                    } else if p[i] % 2 == 0 {
                        left.insert(s);
                        nl += 1;
                    } else {
                        right.insert(s);
                        nr += 1;
                    }
                }
            }
            let b = measure(&v);
            for k in [1usize, 2, 8, 64, 4096] {
                let c = coarse(&b, k);
                let tot = |x: usize| -> u64 { c.iter().map(|r| r[x]).sum() };
                assert_eq!(tot(0) + tot(1), p[n] as u64, "targets n={n} k={k}");
                assert_eq!(tot(5) + tot(6) + tot(7), all.len() as u64, "S n={n} k={k}");
                assert_eq!(tot(5), left.len() as u64);
                assert_eq!(tot(6), right.difference(&left).count() as u64);
                assert_eq!((tot(2), tot(3), tot(4)), (nl, nr, nx));
                for r in &c {
                    assert!(r[5] + r[6] <= r[0].min(r[2] + r[3]) && r[7] <= r[1].min(r[4]));
                }
            }
            // a band's targets are the integers of that parity in it
            let c = coarse(&b, 8);
            let t = p[n] as u64;
            for (bi, r) in c.iter().enumerate() {
                let (mut e, mut o) = (0u64, 0u64);
                for s in 1..=t {
                    if ((s - 1) as u128 * 8 / t as u128) as usize == bi {
                        if s % 2 == 0 { e += 1 } else { o += 1 }
                    }
                }
                assert_eq!((r[0], r[1]), (e, o), "band {bi} n={n}");
            }
        }
    }
}
