//! `e34cells fill`: the left's holes and where the right's sums land (CAND-33, FAM-106; 2026-12-16).
//!
//! For a 5:3 design (an even block and an odd block of pairs): left runs join two even prefix sums, right runs two odd
//! ones.  A right run of d pairs has sum d*C + (a difference of two lane values) (`right_run`, lean_oe/FlatForm.lean),
//! C the pair sum of the odd block.  Below half the sum range (T/2):
//!   holes = even targets that no left run reaches;  fill = holes that some right run reaches.
//! Every even target t below T/2 is put in a bin (offset of t from the nearest multiple of C, in `--bins` equal
//! parts of [-C/2, C/2); the offset mod `--res` (default 4); the position t/(T/2) in `--zbins` parts).  Per bin the command prints the
//! targets, the holes, the distinct right sums and the filled holes, so the fill can be predicted from the lane's
//! right sums against the left's coarse hole profile, and compared with the true fill.
//! `--right flat|from:NAME` replaces the odd block (the odd values) by the flat right (pairs (k, n-k) for odd
//! k < n/2, then (n-k, k)) or by the odd block of another design at the same n.

use crate::designs::{builtin_blocks, digit_lane_design, load_lane_file, record_perm};
use crate::lattice::build_perm;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

fn perm_of(src: &str, m: i64) -> Result<Vec<i64>, String> {
    if let Some(p) = src.strip_prefix("file:") {
        return Ok(build_perm(&load_lane_file(&PathBuf::from(p))?, m, None));
    }
    if let Some(d) = src.strip_prefix("digit:") {
        let v: Vec<usize> = d.split(',').map(|x| x.trim().parse().map_err(|_| "bad digit spec".to_string())).collect::<Result<_, _>>()?;
        let (bl, ln) = digit_lane_design(v[0], v[1])?;
        return Ok(build_perm(&bl, m - 1, Some(&ln)));
    }
    match src {
        "4717" | "523" | "6277" | "best1" => record_perm(src, m),
        _ => Ok(build_perm(&builtin_blocks(src)?, m, None)),
    }
}

/// the odd block: the positions of the odd values, which must be one contiguous segment
fn odd_segment(v: &[i64]) -> Result<(usize, usize), String> {
    let idx: Vec<usize> = (0..v.len()).filter(|&i| v[i] & 1 == 1).collect();
    if idx.is_empty() {
        return Err("no odd values".into());
    }
    let (a, b) = (idx[0], *idx.last().unwrap() + 1);
    if b - a != idx.len() {
        return Err("the odd values are not one block: not a 5:3 (E|O) design".into());
    }
    Ok((a, b))
}

fn flat_right(n: i64) -> Vec<i64> {
    let ks: Vec<i64> = (1..n / 2).step_by(2).collect();
    let h = ks.len() / 2;
    let mut out = Vec::with_capacity(n as usize / 2);
    for &k in &ks[..h] {
        out.push(k);
        out.push(n - k);
    }
    for &k in &ks[h..] {
        out.push(n - k);
        out.push(k);
    }
    out
}

/// the flat right's pairs (k, n-k), odd k < n/2, in a random order, each pair in a random orientation (splitmix64)
fn random_right(n: i64, seed: u64) -> Vec<i64> {
    let mut st = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ (n as u64);
    let mut next = || {
        st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = st;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };
    let mut ks: Vec<i64> = (1..n / 2).step_by(2).collect();
    for i in (1..ks.len()).rev() {
        let j = (next() % (i as u64 + 1)) as usize;
        ks.swap(i, j);
    }
    let mut out = Vec::with_capacity(n as usize / 2);
    for &k in &ks {
        if next() & 1 == 0 { out.push(k); out.push(n - k); } else { out.push(n - k); out.push(k); }
    }
    out
}

/// another design at the same n: its size m' = n / (its n at m = 1)
fn perm_at_n(src: &str, n: i64) -> Result<Vec<i64>, String> {
    let n1 = perm_of(src, 1)?.len() as i64;
    let n2 = perm_of(src, 2)?.len() as i64;
    let step = n2 - n1;
    if step <= 0 || (n - n1) % step != 0 {
        return Err(format!("{src} has no size n = {n}"));
    }
    let w = perm_of(src, 1 + (n - n1) / step)?;
    if w.len() as i64 != n { return Err(format!("{src}: size mismatch")); }
    Ok(w)
}

fn set_bits(bits: &[AtomicU64], x: usize) {
    bits[x >> 6].fetch_or(1u64 << (x & 63), Ordering::Relaxed);
}
fn get_bit(bits: &[u64], x: usize) -> bool {
    bits[x >> 6] >> (x & 63) & 1 == 1
}

pub fn cmd_fill(args: &[String], default_threads: usize) -> Result<(), String> {
    let mut src = String::new();
    let mut right = String::from("own");
    let mut ms: Vec<i64> = Vec::new();
    let mut bins = 100usize;
    let mut zbins = 8usize;
    let mut resm = 4i64;
    let mut lagm = 1usize;
    let mut shift = 0i64;
    let mut threads = default_threads;
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        let val = |i: usize| args.get(i + 1).cloned().ok_or(format!("{a} needs a value"));
        match a {
            "--design" => { src = val(i)?; i += 1; }
            "--file" => { src = format!("file:{}", val(i)?); i += 1; }
            "--digit" => { src = format!("digit:{}", val(i)?); i += 1; }
            "--right" => { right = val(i)?; i += 1; }
            "--m" => {
                for t in val(i)?.split(',') {
                    if let Some((x, y)) = t.split_once(':') {
                        let (x, y): (i64, i64) = (x.parse().map_err(|_| "bad --m")?, y.parse().map_err(|_| "bad --m")?);
                        ms.extend(x..=y);
                    } else {
                        ms.push(t.trim().parse().map_err(|_| "bad --m")?);
                    }
                }
                i += 1;
            }
            "--bins" => { bins = val(i)?.parse().map_err(|_| "bad --bins")?; i += 1; }
            "--zbins" => { zbins = val(i)?.parse().map_err(|_| "bad --zbins")?; i += 1; }
            "--res" => { resm = val(i)?.parse().map_err(|_| "bad --res")?; i += 1; }
            "--lagmod" => { lagm = val(i)?.parse().map_err(|_| "bad --lagmod")?; i += 1; }
            "--shift" => { shift = val(i)?.parse().map_err(|_| "bad --shift")?; i += 1; }
            "--threads" => { threads = val(i)?.parse().map_err(|_| "bad --threads")?; i += 1; }
            o => return Err(format!("unknown option {o:?}")),
        }
        i += 1;
    }
    if src.is_empty() || ms.is_empty() {
        return Err("give --design NAME (or --file PATH, --digit b,K) and --m LIST".into());
    }
    let threads = threads.max(1);
    for &m in &ms {
        let t0 = std::time::Instant::now();
        let mut v = perm_of(&src, m)?;
        let n = v.len() as i64;
        let (a, b) = odd_segment(&v)?;
        if right != "own" {
            let newr = if right == "flat" {
                flat_right(n)
            } else if let Some(sd) = right.strip_prefix("random:") {
                random_right(n, sd.parse().map_err(|_| "bad random seed")?)
            } else if let Some(nm) = right.strip_prefix("from:") {
                let w = perm_at_n(nm, n)?;
                let (c, d) = odd_segment(&w)?;
                w[c..d].to_vec()
            } else {
                return Err(format!("unknown --right {right:?}"));
            };
            if newr.len() != b - a {
                return Err(format!("the new odd block has {} values, the old {}", newr.len(), b - a));
            }
            v.splice(a..b, newr);
        }
        // a permutation of 1..n?
        let mut seen = vec![false; n as usize + 1];
        for &x in &v {
            if x < 1 || x > n || seen[x as usize] {
                return Err(format!("not a permutation of 1..{n} at m = {m}"));
            }
            seen[x as usize] = true;
        }
        // the pair sums of the odd block
        let mut pair_sums: Vec<i64> = v[a..b].chunks(2).map(|c| c.iter().sum()).collect();
        pair_sums.sort_unstable();
        pair_sums.dedup();
        let cc = if pair_sums.len() == 1 { pair_sums[0] } else { n };
        // the even block's adjacent pair sums (the values before the odd block and those after it, each in pairs from
        // its own start), the commonest first (added 2026-12-16, FAM-157)
        let mut eps: Vec<(i64, u64)> = Vec::new();
        {
            let mut cnt: std::collections::BTreeMap<i64, u64> = std::collections::BTreeMap::new();
            for c in v[..a].chunks(2).chain(v[b..].chunks(2)).filter(|c| c.len() == 2) {
                *cnt.entry(c[0] + c[1]).or_insert(0) += 1;
            }
            eps.extend(cnt.into_iter());
            eps.sort_by(|x, y| y.1.cmp(&x.1).then(x.0.cmp(&y.0)));
        }
        // fingerprints of the even block (the even values in order) and of the odd block (FNV-1a 64), to tell lefts apart
        let fnv = |xs: &mut dyn Iterator<Item = i64>| xs.fold(0xcbf2_9ce4_8422_2325u64, |h, x| (h ^ (x as u64)).wrapping_mul(0x0000_0100_0000_01b3));
        let even_hash = fnv(&mut v.iter().copied().filter(|x| x & 1 == 0));
        let odd_hash = fnv(&mut v.iter().copied().filter(|x| x & 1 == 1));
        let mut pref = vec![0i64; v.len() + 1];
        for k in 0..v.len() {
            pref[k + 1] = pref[k] + v[k];
        }
        let total = pref[v.len()];
        let half = (total / 2) as usize;
        let ev: Vec<i64> = pref.iter().copied().filter(|x| x & 1 == 0).collect();
        let od: Vec<i64> = pref.iter().copied().filter(|x| x & 1 == 1).collect();
        let words = half / 64 + 1;
        let lbits: Vec<AtomicU64> = (0..words).map(|_| AtomicU64::new(0)).collect();
        let rbits: Vec<AtomicU64> = (0..words).map(|_| AtomicU64::new(0)).collect();
        let rruns = AtomicU64::new(0);
        // left and right run sums below half
        for (pts, bits, count) in [(&ev, &lbits, None), (&od, &rbits, Some(&rruns))] {
            let next = AtomicUsize::new(0);
            std::thread::scope(|sc| {
                for _ in 0..threads {
                    sc.spawn(|| {
                        let mut c = 0u64;
                        loop {
                            let i = next.fetch_add(1, Ordering::Relaxed);
                            if i >= pts.len() {
                                break;
                            }
                            for j in i + 1..pts.len() {
                                let s = (pts[j] - pts[i]) as usize;
                                if s >= half {
                                    break;
                                }
                                set_bits(bits, s);
                                c += 1;
                            }
                        }
                        if let Some(cnt) = count {
                            cnt.fetch_add(c, Ordering::Relaxed);
                        }
                    });
                }
            });
        }
        let lb: Vec<u64> = lbits.into_iter().map(|x| x.into_inner()).collect();
        let rb: Vec<u64> = rbits.into_iter().map(|x| x.into_inner()).collect();
        // bins over the even targets 2, 4, ..., below half
        // the lattice the offsets are measured from: multiples of L = C + shift (shift 0: the pair sum itself)
        let ll = cc + shift;
        if ll < 4 || ll % 2 != 0 {
            return Err(format!("C + shift = {ll} must be even and at least 4"));
        }
        if resm < 2 || resm % 2 != 0 || (shift == 0 && cc % resm != 0) {
            return Err(format!("--res must be even (and divide C = {cc} when --shift is 0)"));
        }
        let rc = (resm / 2) as usize; // even offsets: resm/2 classes mod resm
        let lagm = lagm.max(1);
        let nb = bins * rc * zbins * lagm;
        let chunk = (half / 2 / threads + 1) * 2;
        let parts: Vec<[Vec<u64>; 4]> = std::thread::scope(|sc| {
            let hs: Vec<_> = (0..threads)
                .map(|t| {
                    let (lb, rb) = (&lb, &rb);
                    sc.spawn(move || {
                        let mut acc = [vec![0u64; nb], vec![0u64; nb], vec![0u64; nb], vec![0u64; nb]];
                        let lo = (2 + t * chunk).max(2);
                        let hi = (2 + (t + 1) * chunk).min(half);
                        let mut x = lo;
                        while x < hi {
                            let off = ((x as i64 + ll / 2).rem_euclid(ll)) - ll / 2; // in [-L/2, L/2)
                            let ob = (((off + ll / 2) as u128 * bins as u128) / ll as u128) as usize;
                            let r = (off.rem_euclid(resm) / 2) as usize; // the offset mod resm (even: targets and L are even)
                            let z = x * zbins / half;
                            let dm = (((x as i64 + ll / 2).div_euclid(ll)) as usize) % lagm; // the nearest multiple of L, mod lagm
                            let k = ((ob.min(bins - 1) * rc + r.min(rc - 1)) * zbins + z.min(zbins - 1)) * lagm + dm;
                            let hole = !get_bit(lb, x);
                            let hit = get_bit(rb, x);
                            acc[0][k] += 1;
                            if hole {
                                acc[1][k] += 1;
                            }
                            if hit {
                                acc[2][k] += 1;
                            }
                            if hole && hit {
                                acc[3][k] += 1;
                            }
                            x += 2;
                        }
                        acc
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut tot = [vec![0u64; nb], vec![0u64; nb], vec![0u64; nb], vec![0u64; nb]];
        for p in &parts {
            for q in 0..4 {
                for k in 0..nb {
                    tot[q][k] += p[q][k];
                }
            }
        }
        let sum = |q: usize| tot[q].iter().sum::<u64>();
        let ps: Vec<String> = pair_sums.iter().take(6).map(|x| x.to_string()).collect();
        let eps_s: Vec<String> = eps.iter().take(8).map(|(s, c)| format!("[{s}, {c}]")).collect();
        let fmt = |q: usize| tot[q].iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
        println!(
            "{{\"design\": \"{}\", \"right\": \"{}\", \"m\": {}, \"n\": {}, \"C\": {}, \"pair_sums\": [{}], \"half\": {}, \"right_runs\": {}, \"targets\": {}, \"holes\": {}, \"right_distinct\": {}, \"fill\": {}, \"bins\": {}, \"res\": {}, \"zbins\": {}, \"lagmod\": {}, \"shift\": {}, \"even_pair_sums\": [{}], \"even_block\": \"{:016x}\", \"odd_block\": \"{:016x}\", \"seconds\": {:.2}, \"T\": [{}], \"H\": [{}], \"R\": [{}], \"F\": [{}]}}",
            src.replace('\\', "/"), right, m, n, cc, ps.join(", "), half, rruns.load(Ordering::Relaxed), sum(0), sum(1), sum(2), sum(3), bins, resm, zbins, lagm, shift, eps_s.join(", "), even_hash, odd_hash,
            t0.elapsed().as_secs_f64(), fmt(0), fmt(1), fmt(2), fmt(3)
        );
    }
    Ok(())
}
