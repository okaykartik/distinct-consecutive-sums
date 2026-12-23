//! Ultra-fast exact finite-`n` distinct run-sum counter using packed `u64` bitsets and
//! hardware `popcnt` (`u64::count_ones`), with zero heap allocation per evaluation.
//! Powers Stage-1 search screening across 64-128 EPYC cores.

#[derive(Default)]
pub struct BitsetScratch {
    pref: Vec<usize>,
    bits: Vec<u64>,
}

impl BitsetScratch {
    /// Count exact number of distinct contiguous run sums of `seq` (all entries >= 0).
    #[inline]
    pub fn count_distinct_sums(&mut self, seq: &[i64]) -> usize {
        let n = seq.len();
        self.pref.clear();
        self.pref.reserve(n + 1);
        let mut s: usize = 0;
        self.pref.push(0);
        for &v in seq {
            debug_assert!(v >= 0);
            s += v as usize;
            self.pref.push(s);
        }
        let words = (s >> 6) + 1;
        if self.bits.len() < words {
            self.bits.resize(words, 0);
        }
        let bits = &mut self.bits[..words];
        bits.fill(0);

        let pref = &self.pref;
        for i in 0..n {
            let pi = pref[i];
            // SAFETY: every `pref[j] - pi <= s`, so `d >> 6 < words == bits.len()`.
            for &pj in &pref[(i + 1)..=n] {
                let d = pj - pi;
                unsafe {
                    *bits.get_unchecked_mut(d >> 6) |= 1u64 << (d & 63);
                }
            }
        }
        let mut total = 0usize;
        for &w in bits.iter() {
            total += w.count_ones() as usize;
        }
        total
    }

    /// Count distinct run sums of `2*v + 1` (odd problem) without allocating a transformed `Vec`.
    #[inline]
    pub fn count_distinct_sums_odd(&mut self, seq: &[i64]) -> usize {
        let n = seq.len();
        self.pref.clear();
        self.pref.reserve(n + 1);
        let mut s: usize = 0;
        self.pref.push(0);
        for &v in seq {
            debug_assert!(v >= 0);
            s += (2 * v + 1) as usize;
            self.pref.push(s);
        }
        let words = (s >> 6) + 1;
        if self.bits.len() < words {
            self.bits.resize(words, 0);
        }
        let bits = &mut self.bits[..words];
        bits.fill(0);

        let pref = &self.pref;
        for i in 0..n {
            let pi = pref[i];
            for &pj in &pref[(i + 1)..=n] {
                let d = pj - pi;
                unsafe {
                    *bits.get_unchecked_mut(d >> 6) |= 1u64 << (d & 63);
                }
            }
        }
        let mut total = 0usize;
        for &w in bits.iter() {
            total += w.count_ones() as usize;
        }
        total
    }

    /// Count distinct sums for `#34` (`odd == false`) or odd problem (`odd == true`).
    #[inline]
    pub fn count_sums(&mut self, seq: &[i64], odd: bool) -> usize {
        if odd {
            self.count_distinct_sums_odd(seq)
        } else {
            self.count_distinct_sums(seq)
        }
    }
}

/// Verify that `seq` is a valid permutation of `1..=n` (zero-allocation when reusing `seen`).
pub fn is_valid_perm_1_to_n(seq: &[i64], seen: &mut Vec<u32>, stamp: u32) -> bool {
    let n = seq.len();
    if seen.len() < n + 1 {
        seen.resize(n + 1, 0);
    }
    for &v in seq {
        if v < 1 || (v as usize) > n {
            return false;
        }
        let u = v as usize;
        if seen[u] == stamp {
            return false;
        }
        seen[u] = stamp;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::designs::record_perm;

    #[test]
    fn test_snake_count_formula() {
        let mut sc = BitsetScratch::default();
        for m in [10i64, 25, 64] {
            let p = record_perm("snake", m).unwrap();
            let n = p.len();
            assert_eq!(sc.count_distinct_sums(&p), n * n / 4 + 3 * n / 2 - 1);
        }
    }
}
