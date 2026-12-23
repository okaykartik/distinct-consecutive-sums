//! Stage I of `ENGINE_SPEC.md`: exact polar record (`FAM-117`, `cells_polar.py`).
//! Computes `z = mean(exp(2*pi*i*d/q))` over ordered pairs of runs with the same odd sum
//! across a full cycle of `q` consecutive sizes in readings `v`, `2v+1`, and `4v+3`.
//! The pairs are counted by the bounded counter of `readings.rs` (2026-12-16; see `z_of_qs`).

use std::f64::consts::PI;

pub const READINGS: &[(&str, i64, i64)] = &[("v", 1, 0), ("2v+1", 2, 1), ("4v+3", 4, 3)];

#[derive(Clone, Copy, Debug)]
pub struct C64 {
    pub re: f64,
    pub im: f64,
}

impl C64 {
    #[inline]
    pub fn abs(self) -> f64 {
        self.re.hypot(self.im)
    }

    #[inline]
    pub fn phase_deg_360(self) -> f64 {
        let deg = self.im.atan2(self.re).to_degrees();
        let r = deg.rem_euclid(360.0);
        if (r - 360.0).abs() < 1e-12 {
            0.0
        } else {
            r
        }
    }
}

/// z and the shift shares from the pairs by shift `g` (G[d], d = later - earlier) and their number.
fn z_from_counts(g: &[u64], pairs: u64) -> (C64, Vec<f64>) {
    let q = g.len();
    let denom = if pairs > 0 { pairs as f64 } else { 1.0 };
    let shares: Vec<f64> = g.iter().map(|&x| x as f64 / denom).collect();
    let mut re = 0.0f64;
    let mut im = 0.0f64;
    for (d, &share) in shares.iter().enumerate() {
        let ang = 2.0 * PI * (d as f64) / (q as f64);
        re += share * ang.cos();
        im += share * ang.sin();
    }
    (C64 { re, im }, shares)
}

/// Exact `cells_polar.py:z_of(v, q)` for several q at once, on `threads` threads.  The pairs are counted by the
/// bounded counter of `readings.rs` (`odd_shift_counts`: sums cut into ranges, each ordered by a stable counting sort),
/// so memory is O(n) per thread at any n.  Until 2026-12-16 this kept every odd run of the size in one array once the
/// sums passed 16M table slots (n(n+1)/4 runs of 16 bytes, 1.5 GB at n = 19440) and `polar_report_lines` ran all 3q
/// sizes at once: from five levels of the digit designs on (q = 5, 7) that is more than the machine's memory.
pub fn z_of_qs(v: &[i64], qs: &[usize], threads: usize) -> Result<Vec<(C64, Vec<f64>)>, String> {
    let (g, pairs) = crate::readings::odd_shift_counts(v, qs, threads)?;
    Ok(g.iter().map(|gq| z_from_counts(gq, pairs)).collect())
}

/// One q (see `z_of_qs`).
#[allow(dead_code)] // the unit tests' entry point
pub fn z_of(v: &[i64], q: usize, threads: usize) -> Result<(C64, Vec<f64>), String> {
    Ok(z_of_qs(v, &[q], threads)?.remove(0))
}

/// Format Stage-I polar report matching `cells_polar.py:polar_report`.  One size at a time, each counted on all
/// `nthreads` (memory stays O(n) per thread); a size m serves every q whose cycle m_start..m_start+q contains it.
pub fn polar_report_lines<F>(
    values_of_m: F,
    m_start: i64,
    qs: &[usize],
    tag: &str,
    nthreads: usize,
) -> Result<Vec<String>, String>
where
    F: Fn(i64) -> Vec<i64> + Sync,
{
    let qmax = qs.iter().copied().max().unwrap_or(0);
    // results[(ri * nq + qi) * qmax + off] = (m, z, shares) for the size m = m_start + off of q's cycle
    let nq = qs.len();
    let mut results: Vec<Option<(i64, C64, Vec<f64>)>> = vec![None; READINGS.len() * nq * qmax];
    for off in 0..qmax {
        let m = m_start + off as i64;
        let here: Vec<usize> = (0..nq).filter(|&qi| qs[qi] > off).collect();
        let qs_here: Vec<usize> = here.iter().map(|&qi| qs[qi]).collect();
        let base = values_of_m(m);
        for (ri, &(rname, a, b)) in READINGS.iter().enumerate() {
            let v: Vec<i64> = base.iter().map(|&x| a * x + b).collect();
            let zs = z_of_qs(&v, &qs_here, nthreads.max(1))
                .map_err(|e| format!("polar record, m = {m}, reading {rname}: {e}"))?;
            for (k, (z, sh)) in zs.into_iter().enumerate() {
                results[(ri * nq + here[k]) * qmax + off] = Some((m, z, sh));
            }
        }
    }

    // Reassemble in canonical `(reading, q)` order
    let mut lines = Vec::new();
    for (ri, &(rname, _, _)) in READINGS.iter().enumerate() {
        for (qi, &q) in qs.iter().enumerate() {
            let mut cyc = Vec::with_capacity(q);
            for off in 0..q {
                cyc.push(results[(ri * nq + qi) * qmax + off].take().unwrap());
            }
            let mean = C64 {
                re: cyc.iter().map(|t| t.1.re).sum::<f64>() / q as f64,
                im: cyc.iter().map(|t| t.1.im).sum::<f64>() / q as f64,
            };
            let mx = cyc
                .iter()
                .max_by(|a, b| a.1.abs().partial_cmp(&b.1.abs()).unwrap())
                .unwrap();
            let big: Vec<String> = cyc
                .iter()
                .filter(|t| t.1.abs() > 0.1)
                .map(|(m, z, sh)| {
                    let sh_str = sh
                        .iter()
                        .enumerate()
                        .filter(|&(_, &s)| s > 0.1)
                        .map(|(d, &s)| format!("{d}: {:.0}%", 100.0 * s))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!(
                        "m = {m} (m mod {q} = {}): z = {:+.2} {:+.2}i, |z| = {:.2} at {:5.1} deg, shifts {sh_str}",
                        m.rem_euclid(q as i64),
                        z.re,
                        z.im,
                        z.abs(),
                        z.phase_deg_360()
                    )
                })
                .collect();
            let tail = if big.is_empty() {
                "; every size at the centre (|z| <= 0.1)".to_string()
            } else {
                format!("\n        {}", big.join("; "))
            };
            lines.push(format!(
                "{tag} as {rname:<5} q = {q:2}: largest |z| = {:.3} (m = {}, {:5.1} deg, z = {:+.3} {:+.3}i); mean over the cycle {:+.3} {:+.3}i (|mean| {:.3}){tail}",
                mx.1.abs(),
                mx.0,
                mx.1.phase_deg_360(),
                mx.1.re,
                mx.1.im,
                mean.re,
                mean.im,
                mean.abs(),
            ));
        }
    }
    Ok(lines)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::designs::record_perm;
    use std::collections::HashMap;

    /// The definition, directly: group the odd-sum runs by sum in order of start, count ordered pairs by shift.
    fn naive(v: &[i64], q: usize) -> (Vec<u64>, u64) {
        let mut pref = vec![0i64];
        for &x in v {
            pref.push(pref.last().unwrap() + x);
        }
        let mut by_sum: HashMap<i64, Vec<usize>> = HashMap::new();
        for i in 0..v.len() {
            for j in (i + 1)..=v.len() {
                let s = pref[j] - pref[i];
                if s & 1 == 1 {
                    by_sum.entry(s).or_default().push(pref[i].rem_euclid(q as i64) as usize);
                }
            }
        }
        let mut g = vec![0u64; q];
        let mut pairs = 0u64;
        for cols in by_sum.values() {
            for (b, &cb) in cols.iter().enumerate() {
                for &ca in &cols[..b] {
                    g[(cb + q - ca) % q] += 1;
                    pairs += 1;
                }
            }
        }
        (g, pairs)
    }

    #[test]
    fn test_polar_counts_match_definition() {
        // permutations of 1..n (an LCG shuffle) in the three readings, and the 523 record
        let mut cases: Vec<Vec<i64>> = Vec::new();
        for &n in &[1usize, 2, 7, 60, 211, 400] {
            let mut st: u64 = 0x2545_F491_4F6C_DD1D ^ n as u64;
            let mut p: Vec<i64> = (1..=n as i64).collect();
            for i in (1..n).rev() {
                st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                p.swap(i, ((st >> 33) % (i as u64 + 1)) as usize);
            }
            for &(_, a, b) in READINGS {
                cases.push(p.iter().map(|&x| a * x + b).collect());
            }
        }
        cases.push(record_perm("523", 9).unwrap());
        let qs = [2usize, 3, 5, 7, 11, 13];
        for v in &cases {
            for &t in &[1usize, 4] {
                let (g, pairs) = crate::readings::odd_shift_counts(v, &qs, t).unwrap();
                for (k, &q) in qs.iter().enumerate() {
                    let (g0, p0) = naive(v, q);
                    assert_eq!(pairs, p0, "pairs, n = {}, q = {q}, threads {t}", v.len());
                    assert_eq!(g[k], g0, "shifts, n = {}, q = {q}, threads {t}", v.len());
                }
            }
        }
    }

    #[test]
    fn test_polar_523_fam117() {
        let hit = (100..114)
            .find(|&m| (2 * (8 * m + 4) + 2) % 7 == 0)
            .unwrap();
        let v: Vec<i64> = record_perm("523", hit)
            .unwrap()
            .into_iter()
            .map(|x| 2 * x + 1)
            .collect();
        let (z, sh) = z_of(&v, 7, 2).unwrap();
        assert!(z.abs() > 0.90, "expected |z| ~ 0.96, got {}", z.abs());
        assert!(sh[2] > 0.90, "expected shift 2 share ~ 0.97, got {}", sh[2]);
    }
}
