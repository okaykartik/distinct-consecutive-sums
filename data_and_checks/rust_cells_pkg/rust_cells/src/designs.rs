//! Lane design loaders, embedded built-in designs (`cells_lanes_run.py` + `t4g8`),
//! open-chain lane builders (`lane_chain.py`), and digit-additive lane designs (`digit_lanes.py`).

use std::fs;
use std::path::Path;

use crate::bigint::{gcd_i128, BigRat};
use crate::lattice::{build_perm, evaluate_design, Block, BlockLen, Design, Lane};

/// Embedded lane text files so `e34cells` runs standalone anywhere (e.g. copied onto an EPYC VPS).
const TXT_4717: &str = include_str!("../../search/design_4717_13824.txt");
const TXT_523: &str = include_str!("../../search/design_523_1536.txt");
const TXT_6277: &str = include_str!("../../search/design_6277.txt");
const TXT_BEST1: &str = include_str!("../../search/stair/best1.txt");
const TXT_SELF_FLAT: &str = include_str!("../../search/stair/self_flat.txt");
const TXT_SELF_K4: &str = include_str!("../../search/stair/self_k4.txt");
const TXT_SELF_K8: &str = include_str!("../../search/stair/self_k8.txt");
const TXT_SELF_K16: &str = include_str!("../../search/stair/self_k16.txt");
const TXT_SELF_THEN_FLAT: &str = include_str!("../../search/stair/self_then_flat.txt");
const TXT_RECORD_2PHASE: &str = include_str!("../../search/stair/record_2phase.txt");
const TXT_RECORD_3PHASE: &str = include_str!("../../search/stair/record_3phase.txt");
const TXT_TWO_CUT: &str = include_str!("../../search/stair/two_cut.txt");
const TXT_TAIL_TWO_CUT: &str = include_str!("../../search/stair/tail_two_cut.txt");
// FAM-174 (synthesis/flat_cuts.md): flat designs alive an extra level, one constant at every size
const TXT_FLAT_ALIVE_RIGHT: &str = include_str!("../../search/flat_alive_right.txt");
const TXT_FLAT_ALIVE_BOTH: &str = include_str!("../../search/flat_alive_both.txt");
const TXT_T4G8: &str = include_str!("../../search/stair/cells_t4_g8.txt");
const TXT_AGENT16: &str = include_str!("../../search/agent16.txt");
const TXT_MIN53_8: &str = include_str!("../../search/min/min53_8.txt");
const TXT_MIN53_16: &str = include_str!("../../search/min/min53_16.txt");
const TXT_MIN53_8_BEST1: &str = include_str!("../../search/min/min53_8_best1layout.txt");
const TXT_MINODD_8: &str = include_str!("../../search/min/minodd_8.txt");
const TXT_MINODD_8_523: &str = include_str!("../../search/min/minodd_8_523layout.txt");
const TXT_MINODD_16_4717: &str = include_str!("../../search/min/minodd_16_4717layout.txt");
const TXT_SELF_K2: &str = include_str!("../../search/stair/self_k2.txt");
const TXT_CELLS_T8_G12: &str = include_str!("../../search/stair/cells_t8_g12.txt");
const TXT_CELLS_T8_G12_COLOUR: &str = include_str!("../../search/stair/cells_t8_g12_colour.txt");
const TXT_PHASE2_BEST: &str = include_str!("../../search/stair/phase2_best.txt");
const TXT_PHASE3_BEST: &str = include_str!("../../search/stair/phase3_best.txt");
const TXT_PHASE4_BEST: &str = include_str!("../../search/stair/phase4_best.txt");
const TXT_PHASE8_BEST: &str = include_str!("../../search/stair/phase8_best.txt");
const TXT_PHASE16_BEST: &str = include_str!("../../search/stair/phase16_best.txt");
const TXT_FLAT_CUT_G2_75665: &str = include_str!("../../search/flat/flat_cut_g2_75665.txt");
const TXT_FLAT_CUT_G4_11225: &str = include_str!("../../search/flat/flat_cut_g4_11225.txt");
const TXT_FLAT_CUT_G4_75889: &str = include_str!("../../search/flat/flat_cut_g4_75889.txt");
const TXT_FLAT_CUT_G8_50641: &str = include_str!("../../search/flat/flat_cut_g8_50641.txt");
const TXT_FLAT_CUT_G16_1620533: &str = include_str!("../../search/flat/flat_cut_g16_1620533.txt");
const TXT_FLAT_CUT_ODD_589: &str = include_str!("../../search/flat/flat_cut_odd_589.txt");
const TXT_FLAT_CUT_ODD_474541: &str = include_str!("../../search/flat/flat_cut_odd_474541.txt");
const TXT_FLAT_CUT_MOD3_185317: &str = include_str!("../../search/flat/flat_cut_mod3_185317.txt");
const TXT_FLAT_CUT_MOD6_1861: &str = include_str!("../../search/flat/flat_cut_mod6_1861.txt");

/// Parse standard `search/*.txt` lane format: `N nblocks (k a b c ...)+`.
pub fn parse_lane_text(text: &str) -> Result<Vec<Block>, String> {
    let toks: Vec<&str> = text.split_whitespace().collect();
    if toks.len() < 2 {
        return Err("lane file too short".into());
    }
    let _n_header: usize = toks[0]
        .parse()
        .map_err(|_| format!("invalid lane count {:?}", toks[0]))?;
    let nb: usize = toks[1]
        .parse()
        .map_err(|_| format!("invalid block count {:?}", toks[1]))?;
    let mut p = 2usize;
    let mut blocks = Vec::with_capacity(nb);
    for b_idx in 0..nb {
        if p >= toks.len() {
            return Err(format!("unexpected EOF before block {b_idx}"));
        }
        let k: usize = toks[p]
            .parse()
            .map_err(|_| format!("invalid block size {:?}", toks[p]))?;
        p += 1;
        if p + 3 * k > toks.len() {
            return Err(format!("unexpected EOF inside block {b_idx}"));
        }
        let mut bl = Vec::with_capacity(k);
        for _ in 0..k {
            let a: i64 = toks[p].parse().map_err(|_| format!("bad int {:?}", toks[p]))?;
            let b: i64 = toks[p + 1]
                .parse()
                .map_err(|_| format!("bad int {:?}", toks[p + 1]))?;
            let c: i64 = toks[p + 2]
                .parse()
                .map_err(|_| format!("bad int {:?}", toks[p + 2]))?;
            p += 3;
            bl.push((a, b, c));
        }
        blocks.push(bl);
    }
    Ok(blocks)
}

pub fn load_lane_file(path: &Path) -> Result<Vec<Block>, String> {
    let text = fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    parse_lane_text(&text)
}

/// Format blocks into the repository's standard `search/*.txt` lane file format.
pub fn format_lane_text(blocks: &[Block]) -> String {
    let total_lanes: usize = blocks.iter().map(|b| b.len()).sum();
    let mut out = format!("{total_lanes} {}\n", blocks.len());
    for bl in blocks {
        out.push_str(&format!("{}\n", bl.len()));
        for &(a, b, c) in bl {
            out.push_str(&format!("{a} {b} {c}\n"));
        }
    }
    out
}

pub const BUILTIN_DESIGN_NAMES: &[&str] = &[
    "snake",
    "two_snakes",
    "agent03",
    "agent16",
    "4717",
    "523",
    "6277",
    "best1",
    "self_flat",
    "self_k2",
    "self_k4",
    "self_k8",
    "self_k16",
    "self_then_flat",
    "record_2phase",
    "record_3phase",
    "two_cut",
    "tail_two_cut",
    "flat_alive_right",
    "flat_alive_both",
    "t4g8",
    "cells_t8_g12",
    "cells_t8_g12_colour",
    "phase2_best",
    "phase3_best",
    "phase4_best",
    "phase8_best",
    "phase16_best",
    "min53_8",
    "min53_16",
    "min53_8_best1layout",
    "minodd_8",
    "minodd_8_523layout",
    "minodd_16_4717layout",
    "flat_cut_g2_75665",
    "flat_cut_g4_11225",
    "flat_cut_g4_75889",
    "flat_cut_g8_50641",
    "flat_cut_g16_1620533",
    "flat_cut_odd_589",
    "flat_cut_odd_474541",
    "flat_cut_mod3_185317",
    "flat_cut_mod6_1861",
];

pub fn builtin_blocks(name: &str) -> Result<Vec<Block>, String> {
    match name {
        "snake" => Ok(vec![vec![(0, 1, 1), (2, 0, -1)]]),
        "two_snakes" => Ok(vec![
            vec![(4, -1, -2), (0, 1, 2)],
            vec![(0, 2, 2), (4, 0, -2)],
        ]),
        "agent03" => Ok(vec![
            vec![(4, 0, -1), (0, 1, 1)],
            vec![(3, 0, -1), (1, 1, 1)],
            vec![(4, 1, 1), (6, 0, -1)],
        ]),
        "agent16" => parse_lane_text(TXT_AGENT16),
        "4717" => parse_lane_text(TXT_4717),
        "523" => parse_lane_text(TXT_523),
        "6277" => parse_lane_text(TXT_6277),
        "best1" => parse_lane_text(TXT_BEST1),
        "self_flat" => parse_lane_text(TXT_SELF_FLAT),
        "self_k2" => parse_lane_text(TXT_SELF_K2),
        "self_k4" => parse_lane_text(TXT_SELF_K4),
        "self_k8" => parse_lane_text(TXT_SELF_K8),
        "self_k16" => parse_lane_text(TXT_SELF_K16),
        "self_then_flat" => parse_lane_text(TXT_SELF_THEN_FLAT),
        "record_2phase" => parse_lane_text(TXT_RECORD_2PHASE),
        "record_3phase" => parse_lane_text(TXT_RECORD_3PHASE),
        "two_cut" => parse_lane_text(TXT_TWO_CUT),
        "tail_two_cut" => parse_lane_text(TXT_TAIL_TWO_CUT),
        "flat_alive_right" => parse_lane_text(TXT_FLAT_ALIVE_RIGHT),
        "flat_alive_both" => parse_lane_text(TXT_FLAT_ALIVE_BOTH),
        "t4g8" => parse_lane_text(TXT_T4G8),
        "cells_t8_g12" => parse_lane_text(TXT_CELLS_T8_G12),
        "cells_t8_g12_colour" => parse_lane_text(TXT_CELLS_T8_G12_COLOUR),
        "phase2_best" => parse_lane_text(TXT_PHASE2_BEST),
        "phase3_best" => parse_lane_text(TXT_PHASE3_BEST),
        "phase4_best" => parse_lane_text(TXT_PHASE4_BEST),
        "phase8_best" => parse_lane_text(TXT_PHASE8_BEST),
        "phase16_best" => parse_lane_text(TXT_PHASE16_BEST),
        "min53_8" => parse_lane_text(TXT_MIN53_8),
        "min53_16" => parse_lane_text(TXT_MIN53_16),
        "min53_8_best1layout" => parse_lane_text(TXT_MIN53_8_BEST1),
        "minodd_8" => parse_lane_text(TXT_MINODD_8),
        "minodd_8_523layout" => parse_lane_text(TXT_MINODD_8_523),
        "minodd_16_4717layout" => parse_lane_text(TXT_MINODD_16_4717),
        "flat_cut_g2_75665" => parse_lane_text(TXT_FLAT_CUT_G2_75665),
        "flat_cut_g4_11225" => parse_lane_text(TXT_FLAT_CUT_G4_11225),
        "flat_cut_g4_75889" => parse_lane_text(TXT_FLAT_CUT_G4_75889),
        "flat_cut_g8_50641" => parse_lane_text(TXT_FLAT_CUT_G8_50641),
        "flat_cut_g16_1620533" => parse_lane_text(TXT_FLAT_CUT_G16_1620533),
        "flat_cut_odd_589" => parse_lane_text(TXT_FLAT_CUT_ODD_589),
        "flat_cut_odd_474541" => parse_lane_text(TXT_FLAT_CUT_ODD_474541),
        "flat_cut_mod3_185317" => parse_lane_text(TXT_FLAT_CUT_MOD3_185317),
        "flat_cut_mod6_1861" => parse_lane_text(TXT_FLAT_CUT_MOD6_1861),
        _ => Err(format!("unknown built-in design {name:?}")),
    }
}

/// Build the `cells_lanes_run.py:class_design` object (`L = 3 * probe.L`, `m0 = r + 3*L` if `r != 0` else `3*L`).
pub fn class_design_mod3(
    blocks: &[Block],
    r_mod3: i128,
    odd: bool,
    name: &str,
) -> Result<Design, String> {
    class_design_mod3_reading(blocks, r_mod3, if odd { (2, 1) } else { (1, 0) }, name)
}

pub fn class_design_mod3_reading(
    blocks: &[Block],
    r_mod3: i128,
    reading: (i64, i64),
    name: &str,
) -> Result<Design, String> {
    let probe = Design::new_with_reading(blocks, 1, None, reading, 1, name.into(), true, None)?;
    let l = probe.step_l * 3;
    let m0 = if r_mod3 != 0 { r_mod3 + 3 * l } else { 3 * l };
    Design::new_with_reading(
        blocks,
        m0,
        Some(l),
        reading,
        1,
        format!("{name}, m = {r_mod3} (mod {l})"),
        true,
        None,
    )
}

/// Build FAM-104's `t4g8` design on `m = 9 (mod 15)` matching `engine_tests.py:t4g8_constant`.
pub fn t4g8_design(odd: bool) -> Result<Design, String> {
    t4g8_design_reading(if odd { (2, 1) } else { (1, 0) })
}

pub fn t4g8_design_reading(reading: (i64, i64)) -> Result<Design, String> {
    let blocks = builtin_blocks("t4g8")?;
    let probe = Design::new_with_reading(&blocks, 1, None, reading, 1, "cells_t4_g8".into(), true, None)?;
    let g = gcd_i128(probe.step_l, 15);
    let l = (probe.step_l / g) * 15;
    Design::new_with_reading(
        &blocks,
        2 * l + 9,
        Some(l),
        reading,
        1,
        "cells_t4_g8".into(),
        true,
        None,
    )
}

/// Exact constant for a built-in design (using `t4g8` special class `m = 9 mod 15` if `name == "t4g8"`).
pub fn builtin_constant(
    name: &str,
    r_mod3: i128,
    odd: bool,
    nthreads: usize,
) -> Result<BigRat, String> {
    let d = if name == "t4g8" {
        t4g8_design(odd)?
    } else {
        let blocks = builtin_blocks(name)?;
        class_design_mod3(&blocks, r_mod3, odd, name)?
    };
    let (c, _, _) = evaluate_design(&d, 0, nthreads)?;
    Ok(c)
}

/// Orientation-matched permutation generator for polar records (`cells_record.py` + `check_sequences.py`).
pub fn record_perm(name: &str, m: i64) -> Result<Vec<i64>, String> {
    let blocks = builtin_blocks(name)?;
    let mut p = build_perm(&blocks, m, None);
    if matches!(name, "4717" | "523" | "6277") && !p.is_empty() && p[0] % 2 == 0 {
        p.reverse();
    }
    Ok(p)
}

// ---- Open-chain lanes (`lane_chain.py`) ----

pub fn parse_lanes(spec: &str) -> Result<Vec<Lane>, String> {
    let mut out = Vec::new();
    for part in spec.split(';') {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        let nums: Vec<i64> = p
            .split(',')
            .map(|s| {
                s.trim()
                    .parse::<i64>()
                    .map_err(|_| format!("invalid integer in --lanes: {s:?}"))
            })
            .collect::<Result<_, _>>()?;
        if nums.len() != 3 {
            return Err(format!("expected A,B,beta triple, got {p:?}"));
        }
        out.push((nums[0], nums[1], nums[2]));
    }
    if out.is_empty() {
        return Err("empty --lanes specification".into());
    }
    Ok(out)
}

pub fn format_lanes(ilanes: &[Lane]) -> String {
    ilanes
        .iter()
        .map(|&(a, b, beta)| format!("{a},{b},{beta}"))
        .collect::<Vec<_>>()
        .join(";")
}

pub fn window_walk(order: &[usize], dirs: &[i64]) -> Vec<Lane> {
    order
        .iter()
        .zip(dirs.iter())
        .map(|(&w, &d)| {
            if d > 0 {
                (w as i64, 1, 1)
            } else {
                ((w + 1) as i64, 0, -1)
            }
        })
        .collect()
}

#[allow(dead_code)]
pub fn interleaved(sigma: &[i64]) -> Vec<Lane> {
    let r = sigma.len() as i64;
    sigma.iter().map(|&s| (0, s, r)).collect()
}

pub fn ilanes_partition(ilanes: &[Lane]) -> bool {
    let r = ilanes.len() as i64;
    if r == 0 {
        return false;
    }
    for m in [5i64, 7, 12] {
        let mut vals = Vec::with_capacity((r * m) as usize);
        for &(a, b, beta) in ilanes {
            for k in 0..m {
                vals.push(a * m + b + beta * k);
            }
        }
        vals.sort_unstable();
        for (idx, &v) in vals.iter().enumerate() {
            if v != (idx + 1) as i64 {
                return false;
            }
        }
    }
    true
}

pub fn chain_blocks(ilanes: &[Lane], delay: i64) -> Vec<Block> {
    let r = ilanes.len() as i64;
    let mut bl = Vec::with_capacity((2 * r) as usize);
    for j in 0..r {
        let idx_sum = j + delay;
        let q = idx_sum.div_euclid(r);
        let jj = idx_sum.rem_euclid(r) as usize;
        let (a1, b1, beta1) = ilanes[jj];
        bl.push((r + a1, b1 + q * beta1, beta1));
        let (a0, b0, beta0) = ilanes[j as usize];
        bl.push((r - a0, 1 - b0, -beta0));
    }
    vec![bl]
}

pub fn chain_design(ilanes: &[Lane], delay: i64, odd: bool) -> Result<Design, String> {
    chain_design_reading(ilanes, delay, if odd { (2, 1) } else { (1, 0) })
}

pub fn chain_design_reading(
    ilanes: &[Lane],
    delay: i64,
    reading: (i64, i64),
) -> Result<Design, String> {
    let bl = chain_blocks(ilanes, delay);
    let d0 = Design::new_with_reading(&bl, 0, None, reading, 2, String::new(), false, None)?;
    Design::new_with_reading(
        &bl,
        2 * d0.step_l,
        Some(d0.step_l),
        reading,
        1,
        format!("chain {}, delay {delay}", format_lanes(ilanes)),
        false,
        None,
    )
}

pub fn chain_constant(
    ilanes: &[Lane],
    delay: i64,
    odd: bool,
    nthreads: usize,
) -> Result<BigRat, String> {
    let d = chain_design(ilanes, delay, odd)?;
    let (c, _, _) = evaluate_design(&d, 0, nthreads)?;
    Ok(c)
}

pub fn chain_perm(ilanes: &[Lane], delay: i64, m: i64) -> Vec<i64> {
    let r = ilanes.len() as i64;
    let big_m = (r * m) as usize;
    let mut iv = Vec::with_capacity(big_m);
    for k in 0..m {
        for &(a, b, beta) in ilanes {
            iv.push(a * m + b + beta * k);
        }
    }
    let mut out = Vec::with_capacity(2 * big_m);
    let m_i64 = big_m as i64;
    for t in 0..big_m {
        let next_t = ((t as i64 + delay).rem_euclid(m_i64)) as usize;
        out.push(m_i64 + iv[next_t]);
        out.push(m_i64 + 1 - iv[t]);
    }
    out
}

/// True prime multiplicative-orbit open chain (`odd_open_chain.py`):
/// `p` odd prime, `g_signed` primitive root mod `p` (default `-2`), `shift` antipode delay (default `1`).
pub fn prime_open_chain_perm(p: i64, g_signed: i64, shift: i64) -> Result<Vec<i64>, String> {
    if p < 5 || p % 2 == 0 {
        return Err(format!("open-chain modulus p must be an odd prime >= 5, got {p}"));
    }
    if shift < 0 {
        return Err(format!("open-chain shift must be >= 0, got {shift}"));
    }
    let g = g_signed.rem_euclid(p);
    if g == 0 {
        return Err(format!("invalid open-chain multiplier {g_signed} mod {p}"));
    }
    let n = (2 * p) as usize;
    let mut i_t = Vec::with_capacity((p - 1) as usize);
    let mut seen_res = vec![false; p as usize];
    let mut x: i64 = 1;
    for _ in 0..(p - 1) {
        x = (x * g) % p;
        if x <= 0 || seen_res[x as usize] {
            return Err(format!(
                "{g_signed} is not a primitive root modulo {p} (orbit repeated before p-1)"
            ));
        }
        seen_res[x as usize] = true;
        i_t.push(x);
    }
    let mut seq = Vec::with_capacity(n);
    let mut used = vec![false; n + 2];
    for t in 0..(p - 1) as usize {
        let v = p + 1 + i_t[t];
        seq.push(v);
        used[v as usize] = true;
        if (t as i64) >= shift {
            let a = p - i_t[t - shift as usize];
            seq.push(a);
            used[a as usize] = true;
        }
    }
    for v in 1..=(n as i64) {
        if !used[v as usize] {
            seq.push(v);
        }
    }
    Ok(seq)
}

// ---- Digit-additive lanes (`min_digit.py` + `digit_lanes.py`) ----

pub fn digit_pattern(b: usize) -> Result<(&'static [usize], &'static [usize]), String> {
    match b {
        3 => Ok((&[2, 0, 1], &[1, 2])),
        4 => Ok((&[2, 0, 1, 3], &[2, 3, 1])),
        5 => Ok((&[2, 1, 0, 3, 4], &[3, 4, 2, 1])),
        6 => Ok((&[0, 1, 5, 4, 3, 2], &[5, 4, 1, 2, 3])),
        7 => Ok((&[0, 1, 2, 3, 6, 5, 4], &[6, 5, 4, 3, 1, 2])),
        8 => Ok((&[0, 1, 5, 4, 6, 7, 3, 2], &[7, 6, 3, 2, 1, 4, 5])),
        10 => Ok((&[8, 9, 7, 6, 1, 0, 2, 3, 5, 4], &[1, 2, 3, 4, 9, 8, 7, 6, 5])),
        12 => Ok((
            &[9, 10, 11, 8, 7, 1, 0, 2, 3, 6, 5, 4],
            &[2, 1, 3, 4, 5, 11, 10, 9, 8, 6, 7],
        )),
        14 => Ok((
            &[8, 7, 6, 9, 10, 11, 13, 12, 5, 4, 3, 0, 1, 2],
            &[6, 7, 5, 4, 3, 2, 1, 8, 9, 10, 11, 13, 12],
        )),
        _ => Err(format!(
            "unsupported digit base {b} (supported: 3, 4, 5, 6, 7, 8, 10, 12, 14)"
        )),
    }
}

pub fn digit_lane_design(b: usize, kp: usize) -> Result<(Vec<Block>, Vec<BlockLen>), String> {
    let (pi, e) = digit_pattern(b)?;
    let big_b = (b as i64).pow(kp as u32);
    let mut blocks = Vec::with_capacity((2 * big_b) as usize);
    let mut lengths = Vec::with_capacity((2 * big_b) as usize);
    let mut u = vec![0usize; kp];
    for idx in 0..(big_b as usize) {
        let mut tmp = idx;
        for t in (0..kp).rev() {
            u[t] = tmp % b;
            tmp /= b;
        }
        let mut v: i64 = 0;
        for t in 0..kp {
            v = v * (b as i64) + pi[u[t]] as i64;
        }
        blocks.push(vec![(v, v + 1, 1), (2 * big_b - v, 2 * big_b - 1 - v, -1)]);
        lengths.push((1, 0));

        let mut s = kp as isize - 1;
        while s >= 0 && u[s as usize] == b - 1 {
            s -= 1;
        }
        let y = if s < 0 {
            2 * big_b
        } else {
            let su = s as usize;
            let pow_s = (b as i64).pow((kp - 1 - su) as u32);
            let mut prefix_sum: i64 = 0;
            for t in 0..su {
                prefix_sum += (b as i64).pow((kp - 1 - t) as u32) * pi[u[t]] as i64;
            }
            2 * big_b - pow_s * (b as i64 - e[u[su]] as i64) - prefix_sum
        };
        blocks.push(vec![(v + 1, v + 1, 0), (y, y, 0)]);
        lengths.push((0, 1));
    }
    Ok((blocks, lengths))
}

pub fn digit_design(b: usize, kp: usize, odd: bool) -> Result<Design, String> {
    digit_design_reading(b, kp, if odd { (2, 1) } else { (1, 0) })
}

pub fn digit_design_reading(b: usize, kp: usize, reading: (i64, i64)) -> Result<Design, String> {
    let (bl, ln) = digit_lane_design(b, kp)?;
    let d0 = Design::new_with_reading(&bl, 1, None, reading, 1, String::new(), true, Some(&ln))?;
    Design::new_with_reading(
        &bl,
        2 * d0.step_l,
        Some(d0.step_l),
        reading,
        1,
        format!("digit lanes b = {b}, {kp} upper level{}", if kp > 1 { "s" } else { "" }),
        true,
        Some(&ln),
    )
}

pub fn digit_constant(b: usize, kp: usize, odd: bool, nthreads: usize) -> Result<BigRat, String> {
    let d = digit_design(b, kp, odd)?;
    let (c, _, _) = evaluate_design(&d, 0, nthreads)?;
    Ok(c)
}

/// Built-in `cells_record.py` catalog entries.
pub struct RecordEntry {
    pub name: &'static str,
    pub kind: RecordKind,
    pub polar_m0: i64,
}

pub enum RecordKind {
    Design(&'static str),
    Chain(&'static [usize], &'static [i64], i64),
    Digit(usize, usize),
}

pub const RECORD_CATALOG: &[RecordEntry] = &[
    RecordEntry { name: "snake", kind: RecordKind::Design("snake"), polar_m0: 100 },
    RecordEntry { name: "two_snakes", kind: RecordKind::Design("two_snakes"), polar_m0: 60 },
    RecordEntry { name: "4717", kind: RecordKind::Design("4717"), polar_m0: 30 },
    RecordEntry { name: "523", kind: RecordKind::Design("523"), polar_m0: 50 },
    RecordEntry { name: "best1", kind: RecordKind::Design("best1"), polar_m0: 50 },
    RecordEntry {
        name: "chain r=4 windows 0 3 2 1 (best, odd problem)",
        kind: RecordKind::Chain(&[0, 3, 2, 1], &[1, 1, -1, -1], 1),
        polar_m0: 40,
    },
    RecordEntry {
        name: "chain mod 7, -2 order, alternating",
        kind: RecordKind::Chain(&[0, 1, 5, 4, 6, 2, 3], &[1, -1, 1, -1, 1, -1, 1], 1),
        polar_m0: 40,
    },
    RecordEntry {
        name: "chain mod 7, -2 order, all up",
        kind: RecordKind::Chain(&[0, 1, 5, 4, 6, 2, 3], &[1, 1, 1, 1, 1, 1, 1], 1),
        polar_m0: 40,
    },
    RecordEntry {
        name: "chain all up r=6 (lowest)",
        kind: RecordKind::Chain(&[0, 3, 1, 2, 4, 5], &[1, 1, 1, 1, 1, 1], 1),
        polar_m0: 40,
    },
    RecordEntry {
        name: "chain all up r=7 (lowest)",
        kind: RecordKind::Chain(&[0, 1, 3, 5, 4, 2, 6], &[1, 1, 1, 1, 1, 1, 1], 1),
        polar_m0: 40,
    },
    RecordEntry { name: "digit lanes b=3 Kp=1", kind: RecordKind::Digit(3, 1), polar_m0: 30 },
    RecordEntry { name: "digit lanes b=3 Kp=2", kind: RecordKind::Digit(3, 2), polar_m0: 30 },
    RecordEntry { name: "digit lanes b=4 Kp=2", kind: RecordKind::Digit(4, 2), polar_m0: 30 },
];
