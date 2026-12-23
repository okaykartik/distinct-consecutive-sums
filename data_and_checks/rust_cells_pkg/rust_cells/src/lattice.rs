//! Stages A–E, G, and H of `ENGINE_SPEC.md` (exact lattice-cell pipeline matching `cells_lanes.py`).
//! Zero floating-point arithmetic anywhere in this module.

use std::collections::HashSet;

use crate::area_engine::{build_poly, compute_all_classes, EngineError, Poly};
use crate::bigint::{
    div_floor_i128, div_mod_floor_i128, egcd_i128, gcd_i128, gcd_u128, BigInt, BigRat, BigUint,
};

/// A single lane `(a, b, c)` giving `a*m + b + c*i` in period `i`.
pub type Lane = (i64, i64, i64);
/// A block of lanes.
pub type Block = Vec<Lane>;
/// Block length `(c1, c0)` meaning `c1*m + c0` periods; must be `(1, 0)` or `(0, 1)`.
pub type BlockLen = (i64, i64);
/// Affine function of `tau`: `(c1, c0)` means `c1 * tau + c0`.
pub type Aff = (i128, i128);

#[inline]
pub(crate) fn ev(a: Aff, t: i128) -> i128 {
    a.0 * t + a.1
}

#[inline]
fn add2(a: Aff, b: Aff) -> Aff {
    (a.0 + b.0, a.1 + b.1)
}

#[inline]
fn add3(a: Aff, b: Aff, c: Aff) -> Aff {
    (a.0 + b.0 + c.0, a.1 + b.1 + c.1)
}

#[inline]
fn neg(a: Aff) -> Aff {
    (-a.0, -a.1)
}

fn amax(a: Aff, b: Aff, t0: i128) -> Result<Aff, String> {
    let (hi, lo) = if (a.0, ev(a, t0)) >= (b.0, ev(b, t0)) {
        (a, b)
    } else {
        (b, a)
    };
    if !(hi.0 >= lo.0 && ev(hi, t0) >= ev(lo, t0)) {
        return Err(format!(
            "order of affine functions changes between {a:?} and {b:?} at tau_min={t0}"
        ));
    }
    Ok(hi)
}

fn amin(a: Aff, b: Aff, t0: i128) -> Result<Aff, String> {
    Ok(neg(amax(neg(a), neg(b), t0)?))
}

/// Build the concrete permutation/sequence at period parameter `m`.
pub fn build_perm(blocks: &[Block], m: i64, lengths: Option<&[BlockLen]>) -> Vec<i64> {
    let mut out = Vec::new();
    for (idx, bl) in blocks.iter().enumerate() {
        let (c1, c0) = lengths.map(|ls| ls[idx]).unwrap_or((1, 0));
        let iters = c1 * m + c0;
        for i in 0..iters {
            for &(a, b, c) in bl {
                out.push(a * m + b + c * i);
            }
        }
    }
    out
}

/// Compact exact `i128` rational (`d > 0`, `gcd(|n|, d) == 1`) for Stage D polygons.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct Rat128 {
    pub n: i128,
    pub d: i128,
}

impl Rat128 {
    #[inline]
    pub fn new(n: i128, d: i128) -> Self {
        debug_assert!(d != 0);
        if n == 0 {
            return Self { n: 0, d: 1 };
        }
        let (nn, dd) = if d < 0 { (-n, -d) } else { (n, d) };
        let g = gcd_u128(nn.unsigned_abs(), dd.unsigned_abs()) as i128;
        Self { n: nn / g, d: dd / g }
    }

    #[inline]
    pub fn from_int(n: i128) -> Self {
        Self { n, d: 1 }
    }

    #[inline]
    pub fn add(self, o: Self) -> Self {
        if self.d == o.d {
            Self::new(self.n + o.n, self.d)
        } else {
            let g = gcd_i128(self.d, o.d);
            let d1 = self.d / g;
            let d2 = o.d / g;
            Self::new(self.n * d2 + o.n * d1, self.d * d2)
        }
    }

    #[inline]
    pub fn sub(self, o: Self) -> Self {
        self.add(Self { n: -o.n, d: o.d })
    }

    #[inline]
    pub fn mul(self, o: Self) -> Self {
        if self.n == 0 || o.n == 0 {
            return Self { n: 0, d: 1 };
        }
        let g1 = gcd_i128(self.n, o.d);
        let g2 = gcd_i128(o.n, self.d);
        Self {
            n: (self.n / g1) * (o.n / g2),
            d: (self.d / g2) * (o.d / g1),
        }
    }

    #[inline]
    pub fn mul_int(self, k: i128) -> Self {
        if k == 0 || self.n == 0 {
            return Self { n: 0, d: 1 };
        }
        let g = gcd_i128(k, self.d);
        Self {
            n: self.n * (k / g),
            d: self.d / g,
        }
    }
}

/// Evaluate `a*x + b*y - c` as exact signed rational `(num, den)` with `den > 0`.
#[inline]
fn eval_halfplane(a: i128, b: i128, c: i128, p: (Rat128, Rat128)) -> Rat128 {
    let t1 = p.0.mul_int(a);
    let t2 = p.1.mul_int(b);
    t1.add(t2).sub(Rat128::from_int(c))
}

/// Clip a CCW convex polygon by `a*x + b*y <= c` using exact rational Sutherland-Hodgman.
fn clip_poly_halfplane(poly: &[(Rat128, Rat128)], a: i128, b: i128, c: i128) -> Vec<(Rat128, Rat128)> {
    let n = poly.len();
    if n < 3 {
        return Vec::new();
    }
    let vals: Vec<Rat128> = poly.iter().map(|&p| eval_halfplane(a, b, c, p)).collect();
    let mut out = Vec::with_capacity(n + 1);
    for i in 0..n {
        let j = (i + 1) % n;
        let p = poly[i];
        let q = poly[j];
        let vp = vals[i];
        let vq = vals[j];
        let in_p = vp.n <= 0;
        let in_q = vq.n <= 0;
        if in_p && in_q {
            out.push(q);
        } else if in_p && !in_q {
            // Crossing p -> q: t = -vp / (vq - vp) = vp / (vp - vq)
            let denom = vp.sub(vq); // < 0
            // inter = p + (q - p) * (vp / (vp - vq))
            let t = Rat128::new(vp.n * denom.d, vp.d * denom.n);
            let ix = p.0.add(q.0.sub(p.0).mul(t));
            let iy = p.1.add(q.1.sub(p.1).mul(t));
            if out.last() != Some(&(ix, iy)) {
                out.push((ix, iy));
            }
        } else if !in_p && in_q {
            let denom = vp.sub(vq); // > 0
            let t = Rat128::new(vp.n * denom.d, vp.d * denom.n);
            let ix = p.0.add(q.0.sub(p.0).mul(t));
            let iy = p.1.add(q.1.sub(p.1).mul(t));
            if out.last() != Some(&(ix, iy)) {
                out.push((ix, iy));
            }
            if out.last() != Some(&q) {
                out.push(q);
            }
        }
    }
    if out.len() >= 2 && out.first() == out.last() {
        out.pop();
    }
    out
}

/// Exact area test (`2 * signed_area > 0`) for a CCW polygon in `Rat128`.
fn poly_has_positive_area(pts: &[(Rat128, Rat128)]) -> bool {
    let n = pts.len();
    if n < 3 {
        return false;
    }
    let mut acc = Rat128::from_int(0);
    for i in 0..n {
        let j = (i + 1) % n;
        let cross = pts[i].0.mul(pts[j].1).sub(pts[j].0.mul(pts[i].1));
        acc = acc.add(cross);
    }
    acc.n != 0
}

/// Hermite Normal Form `(a, b, c)` of 2D lattice spanned by columns `(m00, m10)` and `(m01, m11)`
/// with nonzero determinant: `{ k*(a, b) + l*(0, c) }`, `a > 0`, `c > 0`, `0 <= b < c`.
#[inline]
pub fn hnf2_cols(m00: i128, m10: i128, m01: i128, m11: i128) -> (i128, i128, i128) {
    let det = (m00 * m11 - m01 * m10).abs();
    debug_assert!(det > 0);
    let (g, s, t) = egcd_i128(m00, m01);
    debug_assert!(g > 0 && det % g == 0);
    let a = g;
    let c = det / g;
    let b = (s * m10 + t * m11).rem_euclid(c);
    (a, b, c)
}

/// Exact `O(log c)` intersection of two 2D HNF lattices `L1 = (a1, b1, c1)` and `L2 = (a2, b2, c2)`.
pub fn lat_intersect(l1: (i128, i128, i128), l2: (i128, i128, i128)) -> (i128, i128, i128) {
    let (a1, b1, c1) = l1;
    let (a2, b2, c2) = l2;
    let g_a = gcd_i128(a1, a2);
    let big_a = (a1 / g_a) * a2;
    let (g_c, s, _) = egcd_i128(c1, c2);
    let c = (c1 / g_c) * c2;

    let delta = ((big_a / a1) * b1 - (big_a / a2) * b2).rem_euclid(g_c);
    let k_min = if delta == 0 {
        1
    } else {
        g_c / gcd_i128(delta, g_c)
    };
    let x = big_a * k_min;
    let r1 = ((x / a1) * b1).rem_euclid(c1);
    let r2 = ((x / a2) * b2).rem_euclid(c2);
    debug_assert_eq!((r2 - r1).rem_euclid(g_c), 0);
    let step = (r2 - r1) / g_c;
    // Use BigInt for intermediate CRT product so huge c1*c2 never overflows i128
    let y = if let Some(prod) = c1.checked_mul(step).and_then(|v| v.checked_mul(s)) {
        (r1 + prod).rem_euclid(c)
    } else {
        let b_r1 = BigInt::from_i128(r1);
        let b_prod = BigInt::from_i128(c1)
            .mul_ref(&BigInt::from_i128(step))
            .mul_ref(&BigInt::from_i128(s));
        let b_c = BigUint::from_u128(c as u128);
        b_r1.add_ref(&b_prod)
            .rem_euclid_uint(&b_c)
            .to_u128()
            .expect("y < c fits in i128") as i128
    };
    debug_assert_eq!((y - (x / a1) * b1).rem_euclid(c1), 0);
    debug_assert_eq!((y - (x / a2) * b2).rem_euclid(c2), 0);
    (x, y, c)
}

#[allow(dead_code)]
#[inline]
pub fn reduce_lat(x: i128, y: i128, lat: (i128, i128, i128)) -> usize {
    let (a, b, c) = lat;
    let x0 = x.rem_euclid(a);
    let k = (x - x0) / a;
    let y0 = (y - k * b).rem_euclid(c);
    (x0 * c + y0) as usize
}

#[derive(Clone, Debug)]
pub struct Segment {
    pub name: String,
    pub beta: usize,
    #[allow(dead_code)]
    pub lane: usize,
    pub j0: Aff,
    pub r0: Aff,
    pub dj: i128,
    pub dr: i128,
    pub x0: Aff,
    pub dx: i128,
    pub lo: Aff,
    pub hi: Aff,
}

#[derive(Clone, Debug)]
pub struct Family {
    pub cons: [(i128, i128, Aff); 6],
    pub v: (Aff, Aff),
    pub m: [[i128; 2]; 2],
    pub det: i128,
}

#[derive(Clone, Debug)]
pub struct ScaledFamily {
    pub poly: Vec<(Rat128, Rat128)>,
    pub lat: (i128, i128, i128),
    pub m: [[i128; 2]; 2],
    pub v: (Aff, Aff),
    pub grp: Option<i8>,
    pub s_seg: usize,
    pub t_seg: usize,
    pub borrow: i8,
    pub det: i128,
}

/// One family of Stages C+D, borrowed from `Design::for_each_family_in_row` (the fields of `ScaledFamily`).
pub struct FamView<'a> {
    pub poly: &'a [(Rat128, Rat128)],
    pub lat: (i128, i128, i128),
    pub m: [[i128; 2]; 2],
    pub v: (Aff, Aff),
    pub grp: Option<i8>,
    pub s_seg: usize,
    pub t_seg: usize,
    pub borrow: i8,
    pub det: i128,
}

/// Run `f(row, acc)` for every row in `0..n_rows` on up to `nthreads` threads, one accumulator per thread
/// (rows are handed out in increasing order; one thread below 48 rows, as Stage C+D always did).
pub fn rows_parallel<A, I, F>(n_rows: usize, nthreads: usize, init: I, f: F) -> Vec<A>
where
    A: Send,
    I: Fn() -> A + Sync,
    F: Fn(usize, &mut A) + Sync,
{
    if nthreads <= 1 || n_rows < 48 {
        let mut acc = init();
        for r in 0..n_rows {
            f(r, &mut acc);
        }
        return vec![acc];
    }
    let t = nthreads.min(n_rows);
    let mut accs: Vec<A> = (0..t).map(|_| init()).collect();
    let nxt = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|sc| {
        for slot in &mut accs {
            let nxt_ref = &nxt;
            let f_ref = &f;
            sc.spawn(move || loop {
                let r = nxt_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if r >= n_rows {
                    break;
                }
                f_ref(r, slot);
            });
        }
    });
    accs
}

#[derive(Clone, Debug)]
pub struct GroupInfo {
    pub key: i8,
    pub num_families: usize,
    pub lat: (i128, i128, i128),
    pub num_classes: usize,
}

#[derive(Clone, Debug)]
pub struct VerifyReport {
    pub tau: i128,
    pub m: i64,
    pub n: usize,
    pub num_families: usize,
    pub s_brute: usize,
    pub s_2d: usize,
}

/// Parse a single affine reading specification `A*v + B` into `(label, A, B)`.
/// Accepts `v`, `2v+1`, `3v+1`, `6v+5`, `Av+B`, `Av`, or `A,B` with `A >= 1, B >= 0`.
pub fn parse_reading(spec: &str) -> Result<(String, i64, i64), String> {
    let s = spec.trim().replace(' ', "");
    if s.is_empty() {
        return Err("empty reading specification".into());
    }
    if s == "v" || s == "1v" || s == "1v+0" {
        return Ok(("v".into(), 1, 0));
    }
    if let Some((a_s, b_s)) = s.split_once(',') {
        let a: i64 = a_s.parse().map_err(|_| format!("bad reading multiplier {a_s:?}"))?;
        let b: i64 = b_s.parse().map_err(|_| format!("bad reading shift {b_s:?}"))?;
        if a < 1 || b < 0 {
            return Err(format!("reading requires A >= 1, B >= 0, got ({a}, {b})"));
        }
        let lbl = if a == 1 && b == 0 {
            "v".into()
        } else if b == 0 {
            format!("{a}v")
        } else {
            format!("{a}v+{b}")
        };
        return Ok((lbl, a, b));
    }
    if let Some((lhs, rhs)) = s.split_once('v') {
        let a: i64 = if lhs.is_empty() {
            1
        } else {
            lhs.parse().map_err(|_| format!("bad reading multiplier in {spec:?}"))?
        };
        let b: i64 = if rhs.is_empty() {
            0
        } else if let Some(rest) = rhs.strip_prefix('+') {
            rest.parse().map_err(|_| format!("bad reading shift in {spec:?}"))?
        } else {
            return Err(format!("bad reading format {spec:?} (expected Av+B, Av, v, or A,B)"));
        };
        if a < 1 || b < 0 {
            return Err(format!("reading requires A >= 1, B >= 0, got ({a}, {b})"));
        }
        let lbl = if a == 1 && b == 0 {
            "v".into()
        } else if b == 0 {
            format!("{a}v")
        } else {
            format!("{a}v+{b}")
        };
        return Ok((lbl, a, b));
    }
    Err(format!("unknown reading {spec:?} (expected v, 2v+1, 3v+1, 6v+5, Av+B, A,B, mod6, or all)"))
}

/// Parse a comma-separated list of readings (also expanding presets `mod6` and `all`).
/// Note: single `A,B` pairs are supported when passed alone without other tokens if both sides are integers.
pub fn parse_readings(spec: &str) -> Result<Vec<(String, i64, i64)>, String> {
    let trimmed = spec.trim();
    if let Some((a_s, b_s)) = trimmed.split_once(',') {
        if a_s.trim().parse::<i64>().is_ok() && b_s.trim().parse::<i64>().is_ok() {
            return Ok(vec![parse_reading(trimmed)?]);
        }
    }
    let mut out = Vec::new();
    for tok in trimmed.split(',') {
        let t = tok.trim();
        if t.is_empty() {
            continue;
        }
        match t {
            "mod6" => {
                for r in ["v", "2v+1", "3v+1", "3v+2", "6v+1", "6v+5"] {
                    out.push(parse_reading(r)?);
                }
            }
            "all" => {
                for r in ["v", "2v+1", "3v+1", "3v+2", "4v+3", "6v+1", "6v+5"] {
                    out.push(parse_reading(r)?);
                }
            }
            other => out.push(parse_reading(other)?),
        }
    }
    if out.is_empty() {
        return Err("empty readings list".into());
    }
    Ok(out)
}

#[derive(Clone, Debug)]
pub struct Design {
    pub blocks: Vec<Block>,
    pub lengths: Vec<BlockLen>,
    pub odd: bool,
    pub reading: (i64, i64),
    pub name: String,
    pub check_perm: bool,
    pub n_lanes: i128,
    pub w: i128,
    pub step_l: i128,
    pub m0: i128,
    pub tau_min: i128,
    pub block_a: Vec<i128>,
    pub block_b: Vec<i128>,
}

impl Design {
    pub fn new(
        raw_blocks: &[Block],
        m0: i128,
        step_l: Option<i128>,
        odd: bool,
        tau_min: i128,
        name: String,
        check_perm: bool,
        lengths: Option<&[BlockLen]>,
    ) -> Result<Self, String> {
        let reading = if odd { (2, 1) } else { (1, 0) };
        Self::new_with_reading(raw_blocks, m0, step_l, reading, tau_min, name, check_perm, lengths)
    }

    pub fn new_with_reading(
        raw_blocks: &[Block],
        m0: i128,
        step_l: Option<i128>,
        reading: (i64, i64),
        tau_min: i128,
        name: String,
        check_perm: bool,
        lengths: Option<&[BlockLen]>,
    ) -> Result<Self, String> {
        let (ra, rb) = reading;
        if ra < 1 || rb < 0 {
            return Err(format!("invalid affine reading ({ra}, {rb}): require A >= 1, B >= 0"));
        }
        let odd = ra == 2 && rb == 1;
        let blocks: Vec<Block> = if ra == 1 && rb == 0 {
            raw_blocks.to_vec()
        } else {
            raw_blocks
                .iter()
                .map(|bl| bl.iter().map(|&(a, b, c)| (ra * a, ra * b + rb, ra * c)).collect())
                .collect()
        };
        let lengths: Vec<BlockLen> = match lengths {
            Some(ls) => {
                if ls.len() != blocks.len() {
                    return Err("lengths count does not match blocks count".into());
                }
                ls.to_vec()
            }
            None => vec![(1, 0); blocks.len()],
        };
        for &ln in &lengths {
            if ln != (1, 0) && ln != (0, 1) {
                return Err(format!("invalid block length {ln:?}; must be (1,0) or (0,1)"));
            }
        }
        let mut n_lanes: i128 = 0;
        let mut block_a = Vec::with_capacity(blocks.len());
        let mut block_b = Vec::with_capacity(blocks.len());
        let mut w: i128 = 0;
        let mut lmin: i128 = 1;

        for (bl, &ln) in blocks.iter().zip(lengths.iter()) {
            let a_sum: i128 = bl.iter().map(|&(a, _, _)| a as i128).sum();
            let b_sum: i128 = bl.iter().map(|&(_, b, _)| b as i128).sum();
            block_a.push(a_sum);
            block_b.push(b_sum);
            if ln == (1, 0) {
                let c_sum: i128 = bl.iter().map(|&(_, _, c)| c as i128).sum();
                if c_sum != 0 {
                    return Err(format!("long block has sum(c) = {c_sum} != 0"));
                }
                n_lanes += bl.len() as i128;
                w = gcd_i128(w, a_sum);
                let mut c_acc: i128 = 0;
                for &(_, _, c) in bl {
                    let e = (b_sum + c_acc).abs();
                    if e != 0 {
                        let g = gcd_i128(lmin, e);
                        lmin = (lmin / g) * e;
                    }
                    c_acc += c as i128;
                }
            }
        }
        if w <= 0 {
            return Err("design has no long blocks or zero A_beta gcd".into());
        }
        let l_val = step_l.unwrap_or(lmin);
        if l_val <= 0 || l_val % lmin != 0 {
            return Err(format!("L = {l_val} must be a positive multiple of Lmin = {lmin}"));
        }

        Ok(Self {
            blocks,
            lengths,
            odd,
            reading,
            name,
            check_perm,
            n_lanes,
            w,
            step_l: l_val,
            m0,
            tau_min,
            block_a,
            block_b,
        })
    }

    #[inline]
    pub fn m_of(&self, tau: i128) -> i128 {
        self.m0 + self.step_l * tau
    }

    #[inline]
    fn m_aff(&self, c1: i128, c0: i128) -> Aff {
        (c1 * self.step_l, c1 * self.m0 + c0)
    }

    #[inline]
    fn keep_sheet(&self, lo: Aff, hi: Aff) -> bool {
        if hi.0 > lo.0 {
            true
        } else if hi.0 < lo.0 {
            false
        } else {
            hi.1 >= lo.1
        }
    }

    /// Stage B (`Design.segments`).
    pub fn segments(&self) -> Result<(Vec<Segment>, Aff), String> {
        let mut segs = Vec::new();
        let l_step = self.step_l;
        let mut pos: Aff = (0, 0);
        let mut alpha2: i128 = 0;
        let mut alpha1_base: i128 = 0;
        let mut alpha0_base: i128 = 0;
        let wt = self.m_aff(self.w, 0);

        for (beta, bl) in self.blocks.iter().enumerate() {
            let lb = bl.len() as i128;
            let ab = self.block_a[beta];
            let bb = self.block_b[beta];
            let (c1, c0) = (self.lengths[beta].0 as i128, self.lengths[beta].1 as i128);
            let mut a1 = alpha1_base;
            let mut a0 = alpha0_base;
            let mut c_acc: i128 = 0;

            for (l_idx, &(a, b, c)) in bl.iter().enumerate() {
                let e = bb + c_acc;
                let (q, r) = div_mod_floor_i128(a1, self.w);
                if alpha2 % self.w != 0 {
                    return Err("alpha2 not divisible by w".into());
                }
                let jbase = add2(self.m_aff(alpha2 / self.w, 0), (0, q));
                let x0 = add2(pos, (0, l_idx as i128));
                let dx = lb;

                if c1 == 0 {
                    let s: i128 = if r > 0 || a0 >= 0 { 0 } else { -1 };
                    let mm = self.m_of(self.tau_min);
                    let rv = r * mm + a0 - s * self.w * mm;
                    if !(0 <= rv && rv < self.w * mm) {
                        return Err("a single point leaves its sheet".into());
                    }
                    let j0 = add2(jbase, (0, s));
                    let r0 = add2(self.m_aff(r - s * self.w, 0), (0, a0));
                    segs.push(Segment {
                        name: format!("P{beta}.{l_idx}"),
                        beta,
                        lane: l_idx,
                        j0,
                        r0,
                        dj: 0,
                        dr: 0,
                        x0,
                        dx: 0,
                        lo: (0, 0),
                        hi: (0, 0),
                    });
                    a1 += a as i128;
                    a0 += b as i128;
                    c_acc += c as i128;
                    continue;
                }

                if ab % self.w != 0 {
                    return Err("A_beta not divisible by w".into());
                }
                let dj = ab / self.w;
                if e == 0 {
                    let s: i128 = if r > 0 || a0 >= 0 { 0 } else { -1 };
                    let mm = self.m_of(self.tau_min);
                    let rv = r * mm + a0 - s * self.w * mm;
                    if !(0 <= rv && rv < self.w * mm && r <= self.w) {
                        return Err("constant track leaves its sheet".into());
                    }
                    let j0 = add2(jbase, (0, s));
                    let r0 = add2(self.m_aff(r - s * self.w, 0), (0, a0));
                    segs.push(Segment {
                        name: format!("T{beta}.{l_idx}.{s}"),
                        beta,
                        lane: l_idx,
                        j0,
                        r0,
                        dj,
                        dr: 0,
                        x0,
                        dx,
                        lo: (0, 0),
                        hi: self.m_aff(1, -1),
                    });
                } else {
                    let smin = div_floor_i128(r.min(r + e), self.w) - 1;
                    let smax = div_floor_i128(r.max(r + e), self.w) + 1;
                    for s in smin..=smax {
                        let p1 = (s * self.w - r) * l_step;
                        let q1 = (s * self.w - r) * self.m0 - a0;
                        let p2 = ((s + 1) * self.w - r) * l_step;
                        let q2 = ((s + 1) * self.w - r) * self.m0 - a0;
                        if p1 % e != 0 || p2 % e != 0 {
                            return Err("sheet boundary slope not divisible by e".into());
                        }
                        let (lo_raw, hi_raw) = if e > 0 {
                            (
                                (p1 / e, -div_floor_i128(-q1, e)),
                                (p2 / e, div_floor_i128(q2 - 1, e)),
                            )
                        } else {
                            let ee = -e;
                            (
                                (-(p2 / ee), -div_floor_i128(q2 - 1, ee)),
                                (-(p1 / ee), div_floor_i128(-q1, ee)),
                            )
                        };
                        let lo = amax(lo_raw, (0, 0), self.tau_min)?;
                        let hi = amin(hi_raw, self.m_aff(1, -1), self.tau_min)?;
                        if !self.keep_sheet(lo, hi) {
                            continue;
                        }
                        let j0 = add2(jbase, (0, s));
                        let r0 = add2(self.m_aff(r - s * self.w, 0), (0, a0));
                        segs.push(Segment {
                            name: format!("T{beta}.{l_idx}.{s}"),
                            beta,
                            lane: l_idx,
                            j0,
                            r0,
                            dj,
                            dr: e,
                            x0,
                            dx,
                            lo,
                            hi,
                        });
                    }
                }
                a1 += a as i128;
                a0 += b as i128;
                c_acc += c as i128;
            }
            alpha2 += c1 * ab;
            alpha1_base += c1 * bb + c0 * ab;
            alpha0_base += c0 * bb;
            pos = add2(pos, self.m_aff(c1 * lb, c0 * lb));
        }

        Ok((segs, wt))
    }

    /// Stage C (`Design.families`): full list including degenerate families (needed for Stage H `verify`).
    pub fn families(&self, segs: &[Segment], wt: Aff) -> Vec<Family> {
        let mut out = Vec::with_capacity(segs.len() * segs.len() * 2);
        for s in segs {
            for t in segs {
                for b in 0..=1i128 {
                    let c5 = if b == 0 {
                        (s.dr, -t.dr, add2(t.r0, neg(s.r0)))
                    } else {
                        (-s.dr, t.dr, add3(s.r0, neg(t.r0), (0, -1)))
                    };
                    let cons = [
                        (-1, 0, neg(s.lo)),
                        (1, 0, s.hi),
                        (0, -1, neg(t.lo)),
                        (0, 1, t.hi),
                        (s.dx, -t.dx, add3(t.x0, neg(s.x0), (0, -1))),
                        c5,
                    ];
                    let v0 = add3(t.r0, neg(s.r0), (wt.0 * b, wt.1 * b));
                    let v1 = add3(t.j0, neg(s.j0), (0, -b));
                    let m = [[-s.dr, t.dr], [-s.dj, t.dj]];
                    let det = m[0][0] * m[1][1] - m[0][1] * m[1][0];
                    out.push(Family {
                        cons,
                        v: (v0, v1),
                        m,
                        det,
                    });
                }
            }
        }
        out
    }

    /// Stages C+D for one row `s_idx` of segment pairs: calls `f` once per family with positive area (`det != 0`,
    /// non-empty box), borrowing its scaled polygon (rectangle clipped by 2 half-planes, exact rational
    /// Sutherland-Hodgman, then mapped by `v + M (i, j)`).  `buf` is scratch for the polygon.
    pub fn for_each_family_in_row<F: FnMut(FamView)>(
        &self,
        segs: &[Segment],
        wt: Aff,
        s_idx: usize,
        buf: &mut Vec<(Rat128, Rat128)>,
        mut f: F,
    ) {
        let s = &segs[s_idx];
        let ilo = s.lo.0;
        let ihi = s.hi.0;
        if ilo >= ihi {
            return;
        }
        for (t_idx, t) in segs.iter().enumerate() {
            let jlo = t.lo.0;
            let jhi = t.hi.0;
            if jlo >= jhi {
                continue;
            }
            let m00 = -s.dr;
            let m01 = t.dr;
            let m10 = -s.dj;
            let m11 = t.dj;
            let det = m00 * m11 - m01 * m10;
            if det == 0 {
                continue;
            }
            // Constraint 4: s.dx * i - t.dx * j <= t.x0.0 - s.x0.0
            let c4_rhs = t.x0.0 - s.x0.0;
            if s.dx * ilo - t.dx * jhi >= c4_rhs {
                continue;
            }
            // Build rectangle clipped by constraint 4 once for both b=0 and b=1
            let rect = [
                (Rat128::from_int(ilo), Rat128::from_int(jlo)),
                (Rat128::from_int(ihi), Rat128::from_int(jlo)),
                (Rat128::from_int(ihi), Rat128::from_int(jhi)),
                (Rat128::from_int(ilo), Rat128::from_int(jhi)),
            ];
            let after_c4 = clip_poly_halfplane(&rect, s.dx, -t.dx, c4_rhs);
            if after_c4.len() < 3 {
                continue;
            }
            let lat = hnf2_cols(m00, m10, m01, m11);
            let even_row0 = (m00 & 1) == 0 && (m01 & 1) == 0;

            for b in 0..=1i128 {
                let (a5, b5, c5) = if b == 0 {
                    (s.dr, -t.dr, t.r0.0 - s.r0.0)
                } else {
                    (-s.dr, t.dr, s.r0.0 - t.r0.0)
                };
                // Fast box rejection for constraint 5
                let min_lhs = (if a5 >= 0 { a5 * ilo } else { a5 * ihi })
                    + (if b5 >= 0 { b5 * jlo } else { b5 * jhi });
                if min_lhs >= c5 {
                    continue;
                }
                let k_poly = clip_poly_halfplane(&after_c4, a5, b5, c5);
                if !poly_has_positive_area(&k_poly) {
                    continue;
                }
                let v0 = add3(t.r0, neg(s.r0), (wt.0 * b, wt.1 * b));
                let v1 = add3(t.j0, neg(s.j0), (0, -b));
                let v1_x = Rat128::from_int(v0.0);
                let v1_y = Rat128::from_int(v1.0);
                buf.clear();
                for &(x, y) in &k_poly {
                    let px = v1_x.add(x.mul_int(m00)).add(y.mul_int(m01));
                    let py = v1_y.add(x.mul_int(m10)).add(y.mul_int(m11));
                    buf.push((px, py));
                }
                let grp = if even_row0 && (v0.0 & 1) == 0 {
                    Some(v0.1.rem_euclid(2) as i8)
                } else {
                    None
                };
                f(FamView {
                    poly: buf.as_slice(),
                    lat,
                    m: [[m00, m01], [m10, m11]],
                    v: (v0, v1),
                    grp,
                    s_seg: s_idx,
                    t_seg: t_idx,
                    borrow: b as i8,
                    det,
                });
            }
        }
    }

    /// Combined Stages C+D: every family with positive area, as owned `ScaledFamily` values (see
    /// `for_each_family_in_row`; `leading_constant` streams the families instead of keeping them).
    pub fn scaled_direct(&self, segs: &[Segment], wt: Aff, nthreads: usize) -> Vec<ScaledFamily> {
        let chunks = rows_parallel(segs.len(), nthreads, Vec::new, |s_idx, out: &mut Vec<ScaledFamily>| {
            let mut buf = Vec::with_capacity(8);
            self.for_each_family_in_row(segs, wt, s_idx, &mut buf, |fv| {
                out.push(ScaledFamily {
                    poly: fv.poly.to_vec(),
                    lat: fv.lat,
                    m: fv.m,
                    v: fv.v,
                    grp: fv.grp,
                    s_seg: fv.s_seg,
                    t_seg: fv.t_seg,
                    borrow: fv.borrow,
                    det: fv.det,
                })
            });
        });
        let total_len: usize = chunks.iter().map(|c| c.len()).sum();
        let mut out = Vec::with_capacity(total_len);
        for c in chunks {
            out.extend(c);
        }
        out
    }

    /// Stage H (`verify`): check every run at `tau` matches brute force exactly.
    pub fn verify(&self, segs: &[Segment], wt: Aff, fams: &[Family], tau: i128) -> Result<VerifyReport, String> {
        let m = self.m_of(tau) as i64;
        let p = build_perm(&self.blocks, m, Some(&self.lengths));
        let n = p.len();
        if self.check_perm {
            let mut sp = p.clone();
            sp.sort_unstable();
            let (ra, rb) = self.reading;
            for (i, &val) in sp.iter().enumerate() {
                let want = ra * (i as i64 + 1) + rb;
                if val != want {
                    return Err(format!(
                        "not the affine values {ra}*v+{rb} (v=1..{n}) at m={m}: got {val} != {want}"
                    ));
                }
            }
        }
        let mut pref = Vec::with_capacity(n + 1);
        pref.push(0i128);
        for &v in &p {
            pref.push(*pref.last().unwrap() + v as i128);
        }
        let w_val = ev(wt, tau);
        let mut seen = vec![false; n];
        let mut seen_cnt = 0usize;
        for sg in segs {
            let lo = ev(sg.lo, tau);
            let hi = ev(sg.hi, tau);
            for i in lo..=hi {
                let x = ev(sg.x0, tau) + sg.dx * i;
                let j = ev(sg.j0, tau) + sg.dj * i;
                let r = ev(sg.r0, tau) + sg.dr * i;
                if !(0 <= r && r < w_val && x >= 0 && (x as usize) < n && pref[x as usize] == j * w_val + r) {
                    return Err(format!("segment {} mismatch at tau={tau}, x={x}", sg.name));
                }
                if seen[x as usize] {
                    return Err(format!("duplicate point x={x} in segment {}", sg.name));
                }
                seen[x as usize] = true;
                seen_cnt += 1;
            }
        }
        if seen_cnt != n {
            return Err(format!("segments covered {seen_cnt}/{n} points"));
        }

        let tot = *pref.last().unwrap() as usize;
        let mut brute = vec![0u8; tot + 1];
        for x in 0..=n {
            let px = pref[x];
            for y in (x + 1)..=n {
                brute[(pref[y] - px) as usize] = 1;
            }
        }
        let mut got = vec![0u8; tot + 1];
        let mut got2 = vec![0u8; tot + 1];
        let mut runs: usize = 0;

        for f in fams {
            let ilo = -ev(f.cons[0].2, tau);
            let ihi = ev(f.cons[1].2, tau);
            let jlo = -ev(f.cons[2].2, tau);
            let jhi = ev(f.cons[3].2, tau);
            let c4 = (f.cons[4].0, f.cons[4].1, ev(f.cons[4].2, tau));
            let c5 = (f.cons[5].0, f.cons[5].1, ev(f.cons[5].2, tau));
            let v0 = ev(f.v.0, tau);
            let v1 = ev(f.v.1, tau);
            let [[m00, m01], [m10, m11]] = f.m;

            for i in ilo..=ihi {
                let mut jl = jlo;
                let mut jh = jhi;
                for &(a, bb, g) in &[c4, c5] {
                    let r = g - a * i;
                    if bb > 0 {
                        jh = jh.min(div_floor_i128(r, bb));
                    } else if bb < 0 {
                        jl = jl.max(-div_floor_i128(-r, bb));
                    } else if r < 0 {
                        jl = 1;
                        jh = 0;
                    }
                }
                for j in jl..=jh {
                    let rho = v0 + m00 * i + m01 * j;
                    let jj = v1 + m10 * i + m11 * j;
                    if !(0 <= rho && rho < w_val && jj >= 0) {
                        return Err(format!("family point out of range: rho={rho}, J={jj}"));
                    }
                    let d = (jj * w_val + rho) as usize;
                    got[d] = 1;
                    runs += 1;
                    if f.det != 0 {
                        got2[d] = 1;
                    }
                }
            }
        }
        for x in 0..n {
            got[(pref[n] - pref[x]) as usize] = 1;
            runs += 1;
        }
        let s_brute: usize = brute.iter().map(|&x| x as usize).sum();
        let s_2d: usize = got2.iter().map(|&x| x as usize).sum();
        if runs != n * (n + 1) / 2 || got != brute {
            return Err(format!(
                "families do not match brute force: runs={runs}, expected={}",
                n * (n + 1) / 2
            ));
        }
        Ok(VerifyReport {
            tau,
            m,
            n,
            num_families: fams.len(),
            s_brute,
            s_2d,
        })
    }
}

/// Stage E helper: compute the subgroup `M * Z^2 mod lat` once per distinct matrix `M`.
pub(crate) fn matrix_subgroup(
    m: [[i128; 2]; 2],
    lat: (i128, i128, i128),
    stamp: &mut [u32],
    cur_stamp: u32,
) -> Vec<(i128, i128)> {
    let (a, b, c) = lat;
    if a * c == 1 {
        return vec![(0, 0)];
    }
    let [[m00, m01], [m10, m11]] = m;
    let canon = |x: i128, y: i128| -> (i128, i128, usize) {
        let x0 = x.rem_euclid(a);
        let k = (x - x0) / a;
        let y0 = (y - k * b).rem_euclid(c);
        (x0, y0, (x0 * c + y0) as usize)
    };
    let mut subgroup = Vec::new();
    stamp[0] = cur_stamp;
    subgroup.push((0, 0));
    let mut head = 0usize;
    while head < subgroup.len() {
        let (x, y) = subgroup[head];
        head += 1;
        for &(dx, dy) in &[(m00, m10), (m01, m11)] {
            let (nx, ny, idx) = canon(x + dx, y + dy);
            if stamp[idx] != cur_stamp {
                stamp[idx] = cur_stamp;
                subgroup.push((nx, ny));
            }
        }
    }
    subgroup
}

/// Stages D+E+F+G: compute the exact leading `n^2` constant for `design` at `tau = tstar`.
pub fn compute_leading(
    design: &Design,
    scaled: &[ScaledFamily],
    tstar: i128,
    nthreads: usize,
) -> Result<(BigRat, Vec<GroupInfo>), String> {
    if scaled.is_empty() {
        return Ok((BigRat::zero(), Vec::new()));
    }
    let all_fixed_parity = scaled.iter().all(|g| g.grp.is_some());
    let mut groups: Vec<(i8, Vec<&ScaledFamily>)> = Vec::new();
    if all_fixed_parity {
        let mut g0 = Vec::new();
        let mut g1 = Vec::new();
        for g in scaled {
            if g.grp == Some(0) {
                g0.push(g);
            } else {
                g1.push(g);
            }
        }
        if !g0.is_empty() {
            groups.push((0, g0));
        }
        if !g1.is_empty() {
            groups.push((1, g1));
        }
    } else {
        groups.push((0, scaled.iter().collect()));
    }

    let mut total = BigRat::zero();
    let mut infos = Vec::with_capacity(groups.len());

    for (key, fs) in groups {
        let mut lt = fs[0].lat;
        for g in &fs[1..] {
            lt = lat_intersect(lt, g.lat);
        }
        let (a, b_lat, c) = lt;
        let ac = (a * c) as usize;

        // Deduplicate identical scaled polygons early (before Dv/dirs/build_poly/Stage E)
        let mut poly_intern: std::collections::HashMap<&[(Rat128, Rat128)], usize> =
            std::collections::HashMap::with_capacity(fs.len());
        let mut uniq_rat_polys: Vec<&[(Rat128, Rat128)]> = Vec::new();
        let mut fam_to_upoly: Vec<usize> = Vec::with_capacity(fs.len());
        for g in &fs {
            let upid = match poly_intern.get(g.poly.as_slice()) {
                Some(&id) => id,
                None => {
                    let id = uniq_rat_polys.len();
                    poly_intern.insert(g.poly.as_slice(), id);
                    uniq_rat_polys.push(g.poly.as_slice());
                    id
                }
            };
            fam_to_upoly.push(upid);
        }

        let non_empty_cov: Vec<Vec<usize>> = if ac == 1 {
            vec![(0..uniq_rat_polys.len()).collect()]
        } else {
            let mut cov: Vec<Vec<usize>> = vec![Vec::new(); ac];
            let mut stamp = vec![0u32; ac];
            let mut cur_stamp = 0u32;
            let mut sub_cache: std::collections::HashMap<[[i128; 2]; 2], Vec<(i128, i128)>> =
                std::collections::HashMap::new();

            for (idx, g) in fs.iter().enumerate() {
                let upid = fam_to_upoly[idx];
                let sub = sub_cache.entry(g.m).or_insert_with(|| {
                    cur_stamp += 1;
                    matrix_subgroup(g.m, lt, &mut stamp, cur_stamp)
                });
                let vx = ev(g.v.0, tstar);
                let vy = ev(g.v.1, tstar);
                for &(hx, hy) in sub.iter() {
                    let x = vx + hx;
                    let y = vy + hy;
                    let x0 = x.rem_euclid(a);
                    let k = (x - x0) / a;
                    let y0 = (y - k * b_lat).rem_euclid(c);
                    cov[(x0 * c + y0) as usize].push(upid);
                }
            }
            cov.into_iter().filter(|v| !v.is_empty()).collect()
        };

        let num_classes = non_empty_cov.len();
        infos.push(GroupInfo {
            key,
            num_families: fs.len(),
            lat: lt,
            num_classes,
        });
        if non_empty_cov.is_empty() {
            continue;
        }

        // Exact common denominator Dv of all unique polygon vertices
        let mut dv = BigUint::one();
        for poly in &uniq_rat_polys {
            for &(x, y) in *poly {
                let dx = BigUint::from_u128(x.d as u128);
                let dy = BigUint::from_u128(y.d as u128);
                dv = BigUint::lcm(&dv, &dx);
                dv = BigUint::lcm(&dv, &dy);
            }
        }
        let dv_i128 = dv
            .to_u128()
            .and_then(|u| i128::try_from(u).ok())
            .ok_or_else(|| format!("Dv overflowed i128: {dv}"))?;

        let mut int_polys: Vec<Vec<(i128, i128)>> = Vec::with_capacity(uniq_rat_polys.len());
        let mut dir_set: HashSet<(i128, i128)> = HashSet::new();

        for poly in &uniq_rat_polys {
            let mut pts = Vec::with_capacity(poly.len());
            for &(x, y) in *poly {
                let ix = x.n * (dv_i128 / x.d);
                let iy = y.n * (dv_i128 / y.d);
                pts.push((ix, iy));
            }
            let k = pts.len();
            for i in 0..k {
                let j = (i + 1) % k;
                let dx = pts[j].0 - pts[i].0;
                let dy = pts[j].1 - pts[i].1;
                if dx == 0 && dy == 0 {
                    continue;
                }
                let gg = gcd_i128(dx, dy);
                let mut d = (dx / gg, dy / gg);
                if d.0 < 0 || (d.0 == 0 && d.1 < 0) {
                    d = (-d.0, -d.1);
                }
                dir_set.insert(d);
            }
            int_polys.push(pts);
        }

        let mut dirs: Vec<(i128, i128)> = dir_set.into_iter().collect();
        dirs.sort_unstable();
        let mut sc_big = BigUint::one();
        let mut q_big = BigUint::one();
        for i in 0..dirs.len() {
            let a_d = dirs[i];
            if a_d.0 != 0 {
                q_big = BigUint::lcm(&q_big, &BigUint::from_u128(a_d.0.unsigned_abs()));
            }
            for &b_d in &dirs[(i + 1)..] {
                let dt = (a_d.0 * b_d.1 - a_d.1 * b_d.0).unsigned_abs();
                if dt != 0 {
                    sc_big = BigUint::lcm(&sc_big, &BigUint::from_u128(dt));
                }
            }
        }

        let sc_i128 = sc_big
            .to_u128()
            .and_then(|u| i128::try_from(u).ok())
            .ok_or_else(|| format!("SC overflowed i128: {sc_big}"))?;
        let q_i64 = q_big
            .to_u64()
            .and_then(|u| i64::try_from(u).ok())
            .ok_or_else(|| format!("Q overflowed i64: {q_big}"))?;

        let mut polys: Vec<Poly> = Vec::with_capacity(int_polys.len());
        let mut vbuf: Vec<(i64, i64)> = Vec::with_capacity(8);
        for pts in &int_polys {
            vbuf.clear();
            for &(ix, iy) in pts {
                let sx = ix
                    .checked_mul(sc_i128)
                    .and_then(|v| i64::try_from(v).ok())
                    .ok_or_else(|| format!("scaled x overflowed i64: {ix} * {sc_i128}"))?;
                let sy = iy
                    .checked_mul(sc_i128)
                    .and_then(|v| i64::try_from(v).ok())
                    .ok_or_else(|| format!("scaled y overflowed i64: {iy} * {sc_i128}"))?;
                vbuf.push((sx, sy));
            }
            polys.push(build_poly(&vbuf, q_i64));
        }

        let areas = compute_all_classes(&polys, &non_empty_cov, q_i64, nthreads)
            .map_err(|e: EngineError| e.message())?;

        let mut sum_areas = BigInt::zero();
        for ar in areas {
            sum_areas = sum_areas.add_ref(&BigInt::from_i128(ar));
        }
        // area_sum / (2 * Q * (Dv * SC)^2 * (a * c))
        let dv_sc = dv.mul_ref(&sc_big);
        let den = BigUint::from_u64(2)
            .mul_ref(&q_big)
            .mul_ref(&dv_sc.mul_ref(&dv_sc))
            .mul_ref(&BigUint::from_u128((a * c) as u128));
        total = total.add_ref(&BigRat::new(sum_areas, den));
    }

    let nl = BigUint::from_u128((design.n_lanes * design.step_l) as u128);
    let nl2 = BigRat::new(BigInt::one(), nl.mul_ref(&nl));
    Ok((total.mul_ref(&nl2), infos))
}

#[inline]
fn checked_lcm_i128(a: i128, b: i128) -> Option<i128> {
    let g = gcd_i128(a, b);
    if g == 0 {
        return Some(0);
    }
    (a / g).checked_mul(b).map(|v| v.abs())
}

#[inline]
fn grp_index(g: Option<i8>) -> usize {
    match g {
        None => 0,
        Some(0) => 1,
        Some(_) => 2,
    }
}

/// Pass 1 of the lean pipeline, per group kind (no parity, even, odd).
struct LeanPass1 {
    cnt: [usize; 3],
    lt: [Option<(i128, i128, i128)>; 3],
    dv: [i128; 3],
    dirs: [HashSet<(i128, i128)>; 3],
    overflow: bool,
}

/// Pass 2 of the lean pipeline: one thread's polygons as sorted, deduplicated scaled vertex lists.
struct LeanPass2 {
    verts: Vec<(i64, i64)>,
    rec: Vec<(u32, u8)>,
    hash: Vec<u64>,
    cls: Vec<(u32, u32)>,
    sub_cache: std::collections::HashMap<[[i128; 2]; 2], Vec<(i128, i128)>>,
    stamp: Vec<u32>,
    cur_stamp: u32,
    overflow: bool,
}

#[inline]
fn hash_verts(v: &[(i64, i64)]) -> u64 {
    let mut h: u64 = 0x243F_6A88_85A3_08D3 ^ v.len() as u64;
    for &(x, y) in v {
        for w in [x as u64, y as u64] {
            h ^= w;
            h = h.wrapping_mul(0x9E37_79B9_7F4A_7C15);
            h ^= h >> 29;
        }
    }
    h
}

/// Lean Stages D+E+F+G (2026-12-16): the constant of `scaled_direct` + `compute_leading` without keeping the families.
/// Pass 1 streams them for each group's lattice, common denominator Dv and edge directions (an edge's primitive
/// direction is the same from the rational vertices as from the vertices times Dv).  Pass 2 streams them again into
/// scaled integer vertices, sorted and deduplicated per polygon (`build_poly` depends on the vertex set only), and
/// removes repeated polygons by sorting.  The union runs on `LeanStore` (`area_engine.rs`).  The memory is about
/// 160 bytes a distinct polygon for the store, about 100 bytes a family while pass 2's vertex lists are sorted, and
/// the sweep's active sets (`E34_SWEEP_MB`, default 3072, caps the sweep threads).  `Ok(None)` when a value does not
/// fit the lean form (then `leading_constant` uses the full pipeline, which reports any overflow itself).
pub fn compute_leading_lean(
    design: &Design,
    segs: &[Segment],
    wt: Aff,
    tstar: i128,
    nthreads: usize,
) -> Result<Option<(BigRat, Vec<GroupInfo>)>, String> {
    let log = std::env::var_os("E34_AREA_LOG").is_some();
    let t0 = std::time::Instant::now();
    let sweep_budget: usize = std::env::var("E34_SWEEP_MB")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or(3072)
        << 20;

    // ---- pass 1
    let p1s = rows_parallel(
        segs.len(),
        nthreads,
        || LeanPass1 {
            cnt: [0; 3],
            lt: [None; 3],
            dv: [1; 3],
            dirs: [HashSet::new(), HashSet::new(), HashSet::new()],
            overflow: false,
        },
        |s_idx, acc: &mut LeanPass1| {
            if acc.overflow {
                return;
            }
            let mut buf = Vec::with_capacity(8);
            lean_pass1_row(design, segs, wt, s_idx, &mut buf, acc);
        },
    );
    let mut cnt = [0usize; 3];
    let mut lt: [Option<(i128, i128, i128)>; 3] = [None; 3];
    let mut dv = [1i128; 3];
    let mut dirs: [HashSet<(i128, i128)>; 3] = [HashSet::new(), HashSet::new(), HashSet::new()];
    for a in p1s {
        if a.overflow {
            return Ok(None);
        }
        for k in 0..3 {
            cnt[k] += a.cnt[k];
            if let Some(l) = a.lt[k] {
                lt[k] = Some(match lt[k] {
                    None => l,
                    Some(c) => lat_intersect(c, l),
                });
            }
            dv[k] = match checked_lcm_i128(dv[k], a.dv[k]) {
                Some(v) => v,
                None => return Ok(None),
            };
            dirs[k].extend(a.dirs[k].iter().copied());
        }
    }
    if cnt.iter().sum::<usize>() == 0 {
        return Ok(Some((BigRat::zero(), Vec::new())));
    }
    let groups: Vec<(i8, Vec<usize>)> = if cnt[0] == 0 {
        let mut g = Vec::new();
        if cnt[1] > 0 {
            g.push((0i8, vec![1usize]));
        }
        if cnt[2] > 0 {
            g.push((1i8, vec![2usize]));
        }
        g
    } else {
        vec![(0i8, vec![0usize, 1, 2])]
    };
    if log {
        eprintln!("[area] pass 1: {} families in {:.1} s", cnt.iter().sum::<usize>(), t0.elapsed().as_secs_f64());
    }

    let mut total = BigRat::zero();
    let mut infos = Vec::with_capacity(groups.len());
    for (key, kinds) in groups {
        let num_families: usize = kinds.iter().map(|&k| cnt[k]).sum();
        let mut glt: Option<(i128, i128, i128)> = None;
        let mut gdv: i128 = 1;
        let mut gdirs: HashSet<(i128, i128)> = HashSet::new();
        for &k in &kinds {
            if let Some(l) = lt[k] {
                glt = Some(match glt {
                    None => l,
                    Some(c) => lat_intersect(c, l),
                });
            }
            gdv = match checked_lcm_i128(gdv, dv[k]) {
                Some(v) => v,
                None => return Ok(None),
            };
            gdirs.extend(dirs[k].iter().copied());
        }
        let lt_g = match glt {
            Some(l) => l,
            None => continue,
        };
        let (a, b_lat, c) = lt_g;
        let ac = a * c;
        if ac <= 0 || ac > u32::MAX as i128 {
            return Ok(None);
        }
        let ac = ac as usize;

        // Q and SC from the edge directions, as `compute_leading`
        let mut dirs_v: Vec<(i128, i128)> = gdirs.into_iter().collect();
        dirs_v.sort_unstable();
        let mut sc_big = BigUint::one();
        let mut q_big = BigUint::one();
        for i in 0..dirs_v.len() {
            let a_d = dirs_v[i];
            if a_d.0 != 0 {
                q_big = BigUint::lcm(&q_big, &BigUint::from_u128(a_d.0.unsigned_abs()));
            }
            for &b_d in &dirs_v[(i + 1)..] {
                let dt = (a_d.0 * b_d.1 - a_d.1 * b_d.0).unsigned_abs();
                if dt != 0 {
                    sc_big = BigUint::lcm(&sc_big, &BigUint::from_u128(dt));
                }
            }
        }
        let sc_i128 = match sc_big.to_u128().and_then(|u| i128::try_from(u).ok()) {
            Some(v) => v,
            None => return Ok(None),
        };
        let q_i64 = match q_big.to_u64().and_then(|u| i64::try_from(u).ok()) {
            Some(v) => v,
            None => return Ok(None),
        };

        if log {
            eprintln!("[area] group {key}: Dv = {gdv}, SC = {sc_i128}, Q = {q_i64}, {} directions, lattice {:?}", dirs_v.len(), lt_g);
        }
        // ---- pass 2
        let kind_in = [kinds.contains(&0), kinds.contains(&1), kinds.contains(&2)];
        let p2s = rows_parallel(
            segs.len(),
            nthreads,
            || LeanPass2 {
                verts: Vec::new(),
                rec: Vec::new(),
                hash: Vec::new(),
                cls: Vec::new(),
                sub_cache: std::collections::HashMap::new(),
                stamp: if ac > 1 { vec![0u32; ac] } else { Vec::new() },
                cur_stamp: 0,
                overflow: false,
            },
            |s_idx, acc: &mut LeanPass2| {
                if acc.overflow {
                    return;
                }
                let mut buf = Vec::with_capacity(8);
                let mut tmp: Vec<(i64, i64)> = Vec::with_capacity(8);
                design.for_each_family_in_row(segs, wt, s_idx, &mut buf, |fv| {
                    if acc.overflow || !kind_in[grp_index(fv.grp)] {
                        return;
                    }
                    tmp.clear();
                    for &(x, y) in fv.poly {
                        let ix = x.n * (gdv / x.d);
                        let iy = y.n * (gdv / y.d);
                        let sx = ix.checked_mul(sc_i128).and_then(|v| i64::try_from(v).ok());
                        let sy = iy.checked_mul(sc_i128).and_then(|v| i64::try_from(v).ok());
                        match (sx, sy) {
                            (Some(sx), Some(sy)) => tmp.push((sx, sy)),
                            _ => {
                                acc.overflow = true;
                                return;
                            }
                        }
                    }
                    tmp.sort_unstable();
                    tmp.dedup();
                    let off = acc.verts.len();
                    if off > u32::MAX as usize - 16 || acc.rec.len() >= u32::MAX as usize {
                        acc.overflow = true;
                        return;
                    }
                    let li = acc.rec.len() as u32;
                    acc.verts.extend_from_slice(&tmp);
                    acc.rec.push((off as u32, tmp.len() as u8));
                    acc.hash.push(hash_verts(&tmp));
                    if ac > 1 {
                        let LeanPass2 { sub_cache, stamp, cur_stamp, cls, .. } = acc;
                        let sub = sub_cache.entry(fv.m).or_insert_with(|| {
                            *cur_stamp += 1;
                            matrix_subgroup(fv.m, lt_g, stamp, *cur_stamp)
                        });
                        let vx = ev(fv.v.0, tstar);
                        let vy = ev(fv.v.1, tstar);
                        for &(hx, hy) in sub.iter() {
                            let x = vx + hx;
                            let y = vy + hy;
                            let x0 = x.rem_euclid(a);
                            let k = (x - x0) / a;
                            let y0 = (y - k * b_lat).rem_euclid(c);
                            cls.push(((x0 * c + y0) as u32, li));
                        }
                    }
                });
            },
        );
        if p2s.iter().any(|p| p.overflow) {
            return Ok(None);
        }
        let n_rec: usize = p2s.iter().map(|p| p.rec.len()).sum();
        if log {
            let b: usize = p2s.iter().map(|p| p.verts.capacity() * 16 + p.rec.capacity() * 8 + p.hash.capacity() * 8 + p.cls.capacity() * 8).sum();
            eprintln!("[area] group {key}: pass 2, {n_rec} polygons, {:.0} MB of vertex lists; {:.1} s", b as f64 / 1e6, t0.elapsed().as_secs_f64());
        }

        // distinct polygons: sort by (hash, vertex list)
        let mut idx: Vec<(u64, u32, u32)> = Vec::with_capacity(n_rec);
        for (t, p) in p2s.iter().enumerate() {
            for (li, &h) in p.hash.iter().enumerate() {
                idx.push((h, t as u32, li as u32));
            }
        }
        let slice_of = |t: u32, li: u32| -> &[(i64, i64)] {
            let p = &p2s[t as usize];
            let (o, l) = p.rec[li as usize];
            &p.verts[o as usize..o as usize + l as usize]
        };
        idx.sort_unstable_by(|x, y| x.0.cmp(&y.0).then_with(|| slice_of(x.1, x.2).cmp(slice_of(y.1, y.2))));
        const NONE: u32 = u32::MAX;
        let mut uid_of: Vec<Vec<u32>> = if ac > 1 { p2s.iter().map(|p| vec![NONE; p.rec.len()]).collect() } else { Vec::new() };
        let mut store = crate::area_engine::LeanStore::default();
        let mut prev: Option<(u64, u32, u32)> = None;
        let mut cur_id: u32 = NONE;
        for &(h, t, li) in &idx {
            let same = match prev {
                Some((ph, pt, pl)) => ph == h && slice_of(pt, pl) == slice_of(t, li),
                None => false,
            };
            if !same {
                cur_id = match store.push(slice_of(t, li), q_i64) {
                    Ok(Some(id)) => id,
                    Ok(None) => NONE,
                    Err(()) => return Ok(None),
                };
                prev = Some((h, t, li));
            }
            if ac > 1 {
                uid_of[t as usize][li as usize] = cur_id;
            }
        }
        drop(idx);
        store.shrink_to_fit();

        // classes
        let (cov, num_classes): (Vec<Vec<u32>>, usize) = if ac == 1 {
            (vec![(0..store.len() as u32).collect()], 1)
        } else {
            let mut cov: Vec<Vec<u32>> = vec![Vec::new(); ac];
            let mut has_any = vec![false; ac];
            for (t, p) in p2s.iter().enumerate() {
                for &(cl, li) in &p.cls {
                    has_any[cl as usize] = true;
                    let u = uid_of[t][li as usize];
                    if u != NONE {
                        cov[cl as usize].push(u);
                    }
                }
            }
            let num = has_any.iter().filter(|&&h| h).count();
            let mut out = Vec::with_capacity(num);
            for (cl, mut v) in cov.into_iter().enumerate() {
                if has_any[cl] {
                    v.sort_unstable();
                    v.dedup();
                    out.push(v);
                }
            }
            (out, num)
        };
        drop(uid_of);
        drop(p2s);
        if log {
            eprintln!(
                "[area] group {key}: {} distinct polygons of {num_families} families, {} segments, {:.0} MB; {num_classes} classes; {:.1} s",
                store.len(),
                store.num_segs(),
                store.bytes() as f64 / 1e6,
                t0.elapsed().as_secs_f64()
            );
        }
        infos.push(GroupInfo {
            key,
            num_families,
            lat: lt_g,
            num_classes,
        });
        if cov.is_empty() {
            continue;
        }
        let areas = crate::area_engine::lean_all_classes(&store, &cov, q_i64, nthreads, sweep_budget)
            .map_err(|e| e.message())?;
        let mut sum_areas = BigInt::zero();
        for ar in &areas {
            sum_areas = sum_areas.add_ref(ar);
        }
        let dv_sc = BigUint::from_u128(gdv as u128).mul_ref(&sc_big);
        let den = BigUint::from_u64(2)
            .mul_ref(&q_big)
            .mul_ref(&dv_sc.mul_ref(&dv_sc))
            .mul_ref(&BigUint::from_u128((a * c) as u128));
        total = total.add_ref(&BigRat::new(sum_areas, den));
    }
    let nl = BigUint::from_u128((design.n_lanes * design.step_l) as u128);
    let nl2 = BigRat::new(BigInt::one(), nl.mul_ref(&nl));
    Ok(Some((total.mul_ref(&nl2), infos)))
}

/// Pass 1 for one row: counts, lattice intersection, common denominator and edge directions per group kind.
fn lean_pass1_row(design: &Design, segs: &[Segment], wt: Aff, s_idx: usize, buf: &mut Vec<(Rat128, Rat128)>, acc: &mut LeanPass1) {
    design.for_each_family_in_row(segs, wt, s_idx, buf, |fv| {
        if acc.overflow {
            return;
        }
        let k = grp_index(fv.grp);
        acc.cnt[k] += 1;
        acc.lt[k] = Some(match acc.lt[k] {
            None => fv.lat,
            Some(c) if c == fv.lat => c,
            Some(c) => lat_intersect(c, fv.lat),
        });
        let n = fv.poly.len();
        for i in 0..n {
            let (x, y) = fv.poly[i];
            match checked_lcm_i128(acc.dv[k], x.d).and_then(|v| checked_lcm_i128(v, y.d)) {
                Some(v) => acc.dv[k] = v,
                None => {
                    acc.overflow = true;
                    return;
                }
            }
            let j = (i + 1) % n;
            let dx = fv.poly[j].0.sub(x);
            let dy = fv.poly[j].1.sub(y);
            if dx.n == 0 && dy.n == 0 {
                continue;
            }
            let l = match checked_lcm_i128(dx.d, dy.d) {
                Some(l) => l,
                None => {
                    acc.overflow = true;
                    return;
                }
            };
            let (ix, iy) = match (dx.n.checked_mul(l / dx.d), dy.n.checked_mul(l / dy.d)) {
                (Some(a), Some(b)) => (a, b),
                _ => {
                    acc.overflow = true;
                    return;
                }
            };
            let g = gcd_i128(ix, iy);
            let mut d = (ix / g, iy / g);
            if d.0 < 0 || (d.0 == 0 && d.1 < 0) {
                d = (-d.0, -d.1);
            }
            acc.dirs[k].insert(d);
        }
    });
}

/// The exact leading constant: the lean pipeline, or the full one (`scaled_direct` + `compute_leading`) when a value
/// does not fit the lean form or `E34_AREA_LEGACY` is set (a cross-check).
pub fn leading_constant(
    design: &Design,
    segs: &[Segment],
    wt: Aff,
    tstar: i128,
    nthreads: usize,
) -> Result<(BigRat, Vec<GroupInfo>), String> {
    if std::env::var_os("E34_AREA_LEGACY").is_none() {
        if let Some(r) = compute_leading_lean(design, segs, wt, tstar, nthreads)? {
            return Ok(r);
        }
        if std::env::var_os("E34_AREA_LOG").is_some() {
            eprintln!("[area] a value does not fit the lean form: the full pipeline");
        }
    }
    let scaled = design.scaled_direct(segs, wt, nthreads);
    compute_leading(design, &scaled, tstar, nthreads)
}

/// One-shot exact lattice-cell constant for a `Design` at `tau = tstar`.
pub fn evaluate_design(
    design: &Design,
    tstar: i128,
    nthreads: usize,
) -> Result<(BigRat, Vec<GroupInfo>, usize), String> {
    let (segs, wt) = design.segments()?;
    let n_segs = segs.len();
    let (c, info) = leading_constant(design, &segs, wt, tstar, nthreads)?;
    Ok((c, info, n_segs))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lat_intersect_vs_bruteforce() {
        let cases = [
            ((2, 1, 6), (3, 0, 4)),
            ((4, 2, 8), (6, 4, 12)),
            ((5, 3, 15), (7, 2, 10)),
            ((8, 4, 16), (12, 8, 24)),
            ((1, 0, 1), (4, 3, 5)),
        ];
        for (l1, l2) in cases {
            let (x, y, c) = lat_intersect(l1, l2);
            // Compare with brute force from cells_exact.py
            let (a1, b1, c1) = l1;
            let (a2, b2, c2) = l2;
            let c_exp = (c1 / gcd_i128(c1, c2)) * c2;
            let big_a = (a1 / gcd_i128(a1, a2)) * a2;
            let mut found = None;
            'outer: for k in 1..10000i128 {
                let xx = big_a * k;
                for yy in 0..c_exp {
                    if (yy - (xx / a1) * b1).rem_euclid(c1) == 0
                        && (yy - (xx / a2) * b2).rem_euclid(c2) == 0
                    {
                        found = Some((xx, yy, c_exp));
                        break 'outer;
                    }
                }
            }
            assert_eq!(Some((x, y, c)), found, "mismatch for {l1:?} cap {l2:?}");
        }
    }

    #[test]
    fn test_snake_exact_and_verify() {
        let blocks = vec![vec![(0, 1, 1), (2, 0, -1)]];
        let d0 = Design::new(&blocks, 1, None, false, 1, "snake".into(), true, None).unwrap();
        let l = d0.step_l * 3;
        let d = Design::new(&blocks, 1 + 3 * l, Some(l), false, 1, "snake".into(), true, None).unwrap();
        let (segs, wt) = d.segments().unwrap();
        let fams = d.families(&segs, wt);
        let vr = d.verify(&segs, wt, &fams, 1).unwrap();
        assert_eq!(vr.s_brute, vr.n * vr.n / 4 + 3 * vr.n / 2 - 1);
        let scaled = d.scaled_direct(&segs, wt, 1);
        let (c, _) = compute_leading(&d, &scaled, 0, 1).unwrap();
        assert_eq!(c, BigRat::from_i128(1, 4));
    }

    /// The lean pipeline against the full one, exactly (constant, groups, lattices, classes): parity groups, many
    /// lattice classes, the odd problem, digit designs; one and four threads.
    #[test]
    fn test_lean_matches_full_pipeline() {
        use crate::designs::{builtin_blocks, class_design_mod3, digit_design, t4g8_design};
        let mut ds: Vec<Design> = Vec::new();
        for name in ["snake", "4717", "523", "best1", "agent03", "two_cut"] {
            let blocks = builtin_blocks(name).unwrap();
            for r in 0..3 {
                for odd in [false, true] {
                    ds.push(class_design_mod3(&blocks, r, odd, name).unwrap());
                }
            }
        }
        ds.push(t4g8_design(false).unwrap());
        for (b, k) in [(3usize, 1usize), (3, 2), (3, 3), (4, 2), (5, 2)] {
            for odd in [false, true] {
                ds.push(digit_design(b, k, odd).unwrap());
            }
        }
        let (mut two_groups, mut many_classes) = (false, false);
        for d in &ds {
            let (segs, wt) = d.segments().unwrap();
            for t in [1usize, 4] {
                let (c1, g1) = compute_leading_lean(d, &segs, wt, 0, t).unwrap().expect("fits the lean form");
                let scaled = d.scaled_direct(&segs, wt, t);
                let (c0, g0) = compute_leading(d, &scaled, 0, t).unwrap();
                assert_eq!(c1, c0, "{} (odd {}), {t} threads", d.name, d.odd);
                assert_eq!(g1.len(), g0.len(), "{}", d.name);
                for (a, b) in g1.iter().zip(&g0) {
                    assert_eq!((a.key, a.num_families, a.lat, a.num_classes), (b.key, b.num_families, b.lat, b.num_classes), "{}", d.name);
                }
                two_groups |= g1.len() > 1;
                many_classes |= g1.iter().any(|g| g.num_classes > 1);
            }
        }
        assert!(two_groups && many_classes, "cases with two parity groups and with many lattice classes");
    }

    #[test]
    fn test_affine_readings_open_chains() {
        use crate::designs::{chain_design_reading, prime_open_chain_perm, window_walk};
        // Parse readings & presets
        let mod6 = parse_readings("mod6").unwrap();
        assert_eq!(mod6.len(), 6);
        assert_eq!(parse_reading("3v+1").unwrap().1, 3);
        assert_eq!(parse_reading("6,5").unwrap(), ("6v+5".into(), 6, 5));

        // Exact rational constants for chain mod 3 [0,2,1] +-+ across mod 6
        let il3 = window_walk(&[0, 2, 1], &[1, -1, 1]);
        let expected3 = [
            ((1, 0), BigRat::from_i128(421, 1728)),
            ((2, 1), BigRat::from_i128(97, 324)),
            ((3, 1), BigRat::from_i128(53, 162)),
            ((3, 2), BigRat::from_i128(53, 162)),
            ((6, 1), BigRat::from_i128(53, 162)),
            ((6, 5), BigRat::from_i128(53, 162)),
        ];
        for (rd, want) in expected3 {
            let d = chain_design_reading(&il3, 1, rd).unwrap();
            let (segs, wt) = d.segments().unwrap();
            let (c, _) = leading_constant(&d, &segs, wt, 0, 2).unwrap();
            assert_eq!(c, want, "chain mod 3 reading {rd:?}");
        }

        // Exact rational constants for chain r=4 [0,3,2,1] ++-- (best odd) in v, 2v+1, 3v+1, 6v+1
        let il4 = window_walk(&[0, 3, 2, 1], &[1, 1, -1, -1]);
        for (rd, want) in [
            ((1, 0), BigRat::from_i128(1207, 4608)),
            ((2, 1), BigRat::from_i128(523, 1536)),
            ((3, 1), BigRat::from_i128(203, 576)),
            ((6, 1), BigRat::from_i128(203, 576)),
        ] {
            let d = chain_design_reading(&il4, 1, rd).unwrap();
            let (segs, wt) = d.segments().unwrap();
            let (c, _) = leading_constant(&d, &segs, wt, 0, 2).unwrap();
            assert_eq!(c, want, "chain r=4 reading {rd:?}");
        }

        // True prime open chain permutation check & exact A>=3 freeze at p=47
        let oc = prime_open_chain_perm(47, -2, 1).unwrap();
        assert_eq!(oc.len(), 94);
        let mut sorted = oc.clone();
        sorted.sort_unstable();
        assert_eq!(sorted, (1..=94).collect::<Vec<i64>>());
    }
}
