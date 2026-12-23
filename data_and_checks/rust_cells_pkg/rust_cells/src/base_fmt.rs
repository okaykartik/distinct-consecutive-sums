//! Stage J of `ENGINE_SPEC.md`: exact `--base` formatting for rational constants,
//! denominator prime-factor level (`COLLABORATING.md`), sample permutation display,
//! and all 26 golden verification vectors (`cells_record.py --test-base`).

use std::collections::HashMap;

use crate::bigint::{factor_biguint, mod_inv_biguint, BigInt, BigRat, BigUint};

const DIGITS_36: &[u8] = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BaseSpec {
    Radix(u32),
    Prime,
}

pub fn parse_bases(spec: &str) -> Result<Vec<BaseSpec>, String> {
    let mut out = Vec::new();
    for raw in spec.split(',') {
        let tok = raw.trim().to_ascii_lowercase();
        if tok.is_empty() {
            return Err("empty entry in --base specification".into());
        }
        if tok == "prime" {
            out.push(BaseSpec::Prime);
        } else {
            let b: i64 = tok.parse().map_err(|_| {
                format!("invalid --base token {raw:?} (expected integer >= 2 or 'prime')")
            })?;
            if b < 2 {
                return Err(format!("base must be >= 2, got {b}"));
            }
            if b > u32::MAX as i64 {
                return Err(format!("base too large: {b}"));
            }
            out.push(BaseSpec::Radix(b as u32));
        }
    }
    if out.is_empty() {
        return Err("empty --base specification".into());
    }
    Ok(out)
}

pub fn biguint_to_base(n: &BigUint, base: u32, width: usize) -> String {
    assert!(base >= 2);
    let mut digs: Vec<u32> = Vec::new();
    if n.is_zero() {
        digs.push(0);
    } else {
        let mut v = n.clone();
        while !v.is_zero() {
            let (q, r) = v.div_rem_u32(base);
            digs.push(r);
            v = q;
        }
        digs.reverse();
    }
    if base <= 36 {
        let mut s: String = digs
            .into_iter()
            .map(|d| DIGITS_36[d as usize] as char)
            .collect();
        if width > s.len() {
            let pad = "0".repeat(width - s.len());
            s.insert_str(0, &pad);
        }
        s
    } else {
        digs.into_iter()
            .map(|d| d.to_string())
            .collect::<Vec<_>>()
            .join(":")
    }
}

pub fn u128_to_base(n: u128, base: u32, width: usize) -> String {
    biguint_to_base(&BigUint::from_u128(n), base, width)
}

fn join_digs(ds: &[u32], base: u32) -> String {
    if base <= 36 {
        ds.iter().map(|&d| DIGITS_36[d as usize] as char).collect()
    } else {
        ds.iter()
            .map(|d| d.to_string())
            .collect::<Vec<_>>()
            .join(":")
    }
}

/// Exact positional base-B expansion via integer long division (`ENGINE_SPEC.md` Stage J).
pub fn format_fraction_base(x: &BigRat, base: u32, max_digits: usize) -> String {
    assert!(base >= 2 && max_digits >= 1);
    let sign = if x.is_negative() { "-" } else { "" };
    let (ip, mut rem) = x.num.mag.div_rem(&x.den);
    let int_s = biguint_to_base(&ip, base, 0);
    if rem.is_zero() {
        return format!("{sign}{int_s}_{base}");
    }
    let mut seen: HashMap<BigUint, usize> = HashMap::new();
    let mut digs: Vec<u32> = Vec::new();
    while !rem.is_zero() && digs.len() < max_digits {
        if seen.contains_key(&rem) {
            break;
        }
        seen.insert(rem.clone(), digs.len());
        let scaled = rem.mul_u32(base);
        let (d_big, next_rem) = scaled.div_rem(&x.den);
        let d = d_big.to_u64().expect("digit fits in u32") as u32;
        digs.push(d);
        rem = next_rem;
    }
    let rad = if base <= 36 { "." } else { ";" };
    let frac = if rem.is_zero() {
        join_digs(&digs, base)
    } else if let Some(&idx) = seen.get(&rem) {
        let pre = join_digs(&digs[..idx], base);
        let rep = join_digs(&digs[idx..], base);
        if base <= 36 {
            format!("{pre}({rep})")
        } else if pre.is_empty() {
            format!("({rep})")
        } else {
            format!("{pre}:({rep})")
        }
    } else {
        format!("{}...", join_digs(&digs, base))
    };
    format!("{sign}{int_s}{rad}{frac}_{base}")
}

/// Exact METH-83 prime-power partial-fraction expansion (`ENGINE_SPEC.md` Stage J).
pub fn format_fraction_prime(x: &BigRat) -> String {
    if x.den.is_one() {
        return x.num.to_string();
    }
    let fac = factor_biguint(&x.den);
    let mut rest = x.clone();
    let mut parts: Vec<(BigUint, Vec<BigUint>)> = Vec::with_capacity(fac.len());
    for (p, e) in &fac {
        let pk = p.pow_u32(*e);
        let (m, _) = x.den.div_rem(&pk);
        let m_inv = mod_inv_biguint(&m, &pk).expect("coprime prime-power complement");
        let num_mod = x.num.rem_euclid_uint(&pk);
        let (_, c) = num_mod.mul_ref(&m_inv).div_rem(&pk);
        let term = BigRat::new(BigInt::from_biguint(c.clone(), false), pk.clone());
        rest = rest.sub_ref(&term);
        let mut ds = Vec::with_capacity(*e as usize);
        for k in 1..=*e {
            let pe_k = p.pow_u32(e - k);
            let (q, _) = c.div_rem(&pe_k);
            let (_, d) = q.div_rem(p);
            ds.push(d);
        }
        parts.push((p.clone(), ds));
    }
    assert!(rest.den.is_one(), "prime partial-fraction residual must be integral");
    // Algebraic invariant check: rest + sum(d_k / p^k) == x
    let mut recon = rest.clone();
    for (p, ds) in &parts {
        for (k, d) in ds.iter().enumerate() {
            if !d.is_zero() {
                recon = recon.add_ref(&BigRat::new(
                    BigInt::from_biguint(d.clone(), false),
                    p.pow_u32((k + 1) as u32),
                ));
            }
        }
    }
    assert_eq!(&recon, x, "prime partial-fraction reconstruction mismatch");

    let mut terms = Vec::with_capacity(parts.len());
    for (p, ds) in &parts {
        let mut sub = Vec::new();
        for (k, d) in ds.iter().enumerate() {
            if !d.is_zero() {
                sub.push(format!("{d}/{p}^{}", k + 1));
            }
        }
        if sub.is_empty() {
            terms.push("[0]".to_string());
        } else {
            terms.push(format!("[{}]", sub.join(" + ")));
        }
    }
    if rest.num.is_zero() {
        terms.join(" + ")
    } else {
        format!("{} + {}", rest.num, terms.join(" + "))
    }
}

pub fn level_str(x: &BigRat) -> String {
    let fac = factor_biguint(&x.den);
    let ps: Vec<String> = fac.into_iter().map(|(p, _)| p.to_string()).collect();
    format!("level {{{}}}", ps.join(","))
}

pub fn format_constant(x: &BigRat, bases: Option<&[BaseSpec]>, max_digits: usize) -> String {
    match bases {
        None => format!("{x} = {:.6}", x.to_f64()),
        Some(bs) => {
            let parts: Vec<String> = bs
                .iter()
                .map(|b| match b {
                    BaseSpec::Prime => format_fraction_prime(x),
                    BaseSpec::Radix(r) => format_fraction_base(x, *r, max_digits),
                })
                .collect();
            format!("{x} = {} ({})", parts.join(" = "), level_str(x))
        }
    }
}

pub fn format_perm_report(
    vals: &[i64],
    m: i64,
    bases: Option<&[BaseSpec]>,
    tag: &str,
) -> Vec<String> {
    let n = vals.len();
    let mut int_bases: Vec<u32> = bases
        .unwrap_or(&[])
        .iter()
        .filter_map(|b| match b {
            BaseSpec::Radix(r) => Some(*r),
            BaseSpec::Prime => None,
        })
        .collect();
    if int_bases.is_empty() {
        int_bases.push(10);
    }
    let odd_vals: Vec<i64> = vals.iter().map(|&x| 2 * x + 1).collect();
    let mut lines = Vec::new();
    for (label, seq) in [("v (#34)", vals), ("2v+1 (odd)", &odd_vals[..])] {
        let mut pref = Vec::with_capacity(n + 1);
        let mut s = 0i128;
        pref.push(0i128);
        for &x in seq {
            s += x as i128;
            pref.push(s);
        }
        let max_v = seq.iter().copied().max().unwrap_or(0) as u128;
        let max_p = *pref.last().unwrap_or(&0) as u128;
        for &b in &int_bases {
            let wv = if b <= 36 {
                u128_to_base(max_v, b, 0).len()
            } else {
                0
            };
            let wp = if b <= 36 {
                u128_to_base(max_p, b, 0).len()
            } else {
                0
            };
            let es: Vec<String> = seq
                .iter()
                .map(|&x| u128_to_base(x as u128, b, wv))
                .collect();
            let ps: Vec<String> = pref
                .iter()
                .map(|&x| u128_to_base(x as u128, b, wp))
                .collect();
            lines.push(format!(
                "{tag} perm m={m} (n={n}) {label:<10} base {b}  entries: {}",
                es.join(" ")
            ));
            lines.push(format!(
                "{tag} perm m={m} (n={n}) {label:<10} base {b}  prefix : {}",
                ps.join(" ")
            ));
        }
        let jr: Vec<String> = pref
            .iter()
            .map(|&x| format!("({},{})", x / (n as i128), x % (n as i128)))
            .collect();
        lines.push(format!(
            "{tag} perm m={m} (n={n}) {label:<10} base n={n} (J,R): {}",
            jr.join(" ")
        ));
    }
    lines
}

/// All 26 golden vectors from `ENGINE_SPEC.md` Stage J and `cells_record.py`.
pub const GOLDEN_BASE_VECTORS: &[(&str, &str, usize, &str)] = &[
    ("0", "2", 32, "0_2"),
    ("1", "2", 32, "1_2"),
    ("-5/12", "12", 32, "-0.5_12"),
    ("7/3", "10", 32, "2.(3)_10"),
    ("1/4", "2", 32, "0.01_2"),
    ("1/4", "12", 32, "0.3_12"),
    ("1/4", "60", 32, "0;15_60"),
    ("1/4", "prime", 32, "[1/2^2]"),
    ("19/48", "2", 32, "0.0110(01)_2"),
    ("19/48", "12", 32, "0.49_12"),
    ("19/48", "60", 32, "0;23:45_60"),
    ("19/48", "prime", 32, "[1/2^4] + [1/3^1]"),
    ("523/1536", "2", 32, "0.010101110(01)_2"),
    ("523/1536", "12", 32, "0.41046_12"),
    (
        "523/1536",
        "prime",
        32,
        "-1 + [1/2^1 + 1/2^3 + 1/2^5 + 1/2^6 + 1/2^9] + [2/3^1]",
    ),
    (
        "4717/13824",
        "2",
        32,
        "0.010101110(101101000010010111)_2",
    ),
    ("4717/13824", "12", 32, "0.41176_12"),
    ("4717/13824", "10", 8, "0.34121817..._10"),
    ("4717/13824", "10", 32, "0.341218171(296)_10"),
    (
        "4717/13824",
        "prime",
        32,
        "[1/2^5 + 1/2^7 + 1/2^8 + 1/2^9] + [2/3^2 + 2/3^3]",
    ),
    ("503/1440", "12", 32, "0.423(7249)_12"),
    ("503/1440", "60", 32, "0;20:57:30_60"),
    (
        "503/1440",
        "prime",
        32,
        "-1 + [1/2^1 + 1/2^4 + 1/2^5] + [1/3^1 + 2/3^2] + [1/5^1]",
    ),
    ("1/7", "60", 32, "0;(8:34:17)_60"),
    ("13/420", "60", 32, "0;1:(51:25:42)_60"),
    ("13074379/36864000", "60", 32, "0;21:16:47:41:22:1:52:30_60"),
];

fn eval_formatted_base(s: &str, base: u32) -> BigRat {
    let suffix = format!("_{base}");
    let body = s.strip_suffix(&suffix).expect("matching base suffix");
    let (neg, body) = match body.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, body),
    };
    let rad = if base <= 36 { '.' } else { ';' };
    let (int_s, frac_s) = match body.split_once(rad) {
        Some((i, f)) => (i, f),
        None => (body, ""),
    };
    let parse_digs = |tok: &str| -> Vec<u32> {
        if tok.is_empty() {
            return Vec::new();
        }
        if base <= 36 {
            tok.bytes()
                .map(|ch| {
                    DIGITS_36
                        .iter()
                        .position(|&x| x == ch)
                        .expect("valid base-36 digit") as u32
                })
                .collect()
        } else {
            tok.split(':')
                .map(|t| t.parse::<u32>().expect("valid decimal digit"))
                .collect()
        }
    };
    let mut ip = BigUint::zero();
    for d in parse_digs(int_s) {
        ip = ip.mul_u32(base).add_ref(&BigUint::from_u64(d as u64));
    }
    let mut val = BigRat::from_int(BigInt::from_biguint(ip, false));
    if !frac_s.is_empty() {
        let (pre_d, rep_d) = if let Some((mut pre_s, rest)) = frac_s.split_once('(') {
            let rep_s = rest.strip_suffix(')').expect("closing paren");
            if base > 36 {
                if let Some(stripped) = pre_s.strip_suffix(':') {
                    pre_s = stripped;
                }
            }
            (parse_digs(pre_s), parse_digs(rep_s))
        } else {
            (parse_digs(frac_s), Vec::new())
        };
        let b_big = BigUint::from_u64(base as u64);
        let mut a = BigUint::zero();
        for &d in &pre_d {
            a = a.mul_u32(base).add_ref(&BigUint::from_u64(d as u64));
        }
        let bk = b_big.pow_u32(pre_d.len() as u32);
        val = val.add_ref(&BigRat::new(BigInt::from_biguint(a, false), bk.clone()));
        if !rep_d.is_empty() {
            let mut c = BigUint::zero();
            for &d in &rep_d {
                c = c.mul_u32(base).add_ref(&BigUint::from_u64(d as u64));
            }
            let bm1 = b_big.pow_u32(rep_d.len() as u32).sub_ref(&BigUint::one());
            val = val.add_ref(&BigRat::new(
                BigInt::from_biguint(c, false),
                bk.mul_ref(&bm1),
            ));
        }
    }
    if neg {
        -val
    } else {
        val
    }
}

pub fn run_test_base_vectors(verbose: bool) -> Result<(), String> {
    for &(frac_s, b_str, md, want) in GOLDEN_BASE_VECTORS {
        let x = BigRat::parse_str(frac_s)?;
        let spec = parse_bases(b_str)?;
        let got = match spec[0] {
            BaseSpec::Prime => format_fraction_prime(&x),
            BaseSpec::Radix(r) => format_fraction_base(&x, r, md),
        };
        if got != want {
            return Err(format!(
                "MISMATCH {frac_s} base={b_str} digits={md}: got {got:?}, want {want:?}"
            ));
        }
        if let BaseSpec::Radix(r) = spec[0] {
            if !got.contains("...") {
                let rt = eval_formatted_base(&got, r);
                if rt != x {
                    return Err(format!("ROUND-TRIP FAIL {frac_s} -> {got} -> {rt}"));
                }
            }
        }
    }
    let parsed = parse_bases("2, 12, 60, prime")?;
    if parsed
        != vec![
            BaseSpec::Radix(2),
            BaseSpec::Radix(12),
            BaseSpec::Radix(60),
            BaseSpec::Prime,
        ]
    {
        return Err("parse_bases failed".into());
    }
    let c1 = format_constant(&BigRat::from_i128(1, 4), None, 32);
    if c1 != "1/4 = 0.250000" {
        return Err(format!("legacy format mismatch: {c1}"));
    }
    let c2 = format_constant(
        &BigRat::from_i128(4717, 13824),
        Some(&[BaseSpec::Radix(12)]),
        32,
    );
    if c2 != "4717/13824 = 0.41176_12 (level {2,3})" {
        return Err(format!("base format mismatch: {c2}"));
    }
    if verbose {
        println!(
            "ALL {} GOLDEN BASE VECTORS PASSED (exact match + rational round-trip).",
            GOLDEN_BASE_VECTORS.len()
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_26_golden_vectors() {
        run_test_base_vectors(false).unwrap();
    }
}
