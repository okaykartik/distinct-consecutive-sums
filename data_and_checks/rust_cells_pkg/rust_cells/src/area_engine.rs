//! Exact Stage-F union-area engine (`ENGINE_SPEC.md` §3).
//!
//! Drop-in compatible with `synthesis/union_area2.cpp` (stdin/stdout/exit-code contract)
//! and directly callable in-process from `lattice.rs` with zero serialization overhead.
//!
//! Key optimizations for 64-128 core AMD EPYC hosts:
//! 1. Division-free integer-slope evaluation (`slope_q = (Q / pe) * qe`, 1 mul-add vs `i128` div).
//! 2. Polygon & collinear overlapping edge deduplication/merging (exact for interior crossings).
//! 3. Exact output-sensitive vertical-slab merge-sort inversion crossing finder (`O(E log E + K)`)
//!    that parallelizes cleanly across slabs with zero Bentley-Ottmann degeneracy bugs.
//! 4. Incremental chunk active-polygon sweep with monotone chain cursors and `i64` fast path.
//! 5. Cache-line aligned (`#[repr(align(64))]`) per-thread accumulators + adaptive class/slab
//!    parallelism.

use std::io::{self, BufWriter, Read, Write};
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::bigint::{gcd_i64, BigInt};

#[derive(Debug, Clone)]
pub enum EngineError {
    NonIntegerQy(i64),
    OffGridCrossing,
    ParseError(String),
    /// `2*Q*area` (or a term of it) passed the 128-bit range of the stdio engine's sweep
    AreaOverflow,
}

impl EngineError {
    pub fn exit_code(&self) -> i32 {
        match self {
            EngineError::NonIntegerQy(_) => 1,
            EngineError::OffGridCrossing => 2,
            EngineError::ParseError(_) => 1,
            EngineError::AreaOverflow => 3,
        }
    }

    pub fn message(&self) -> String {
        match self {
            EngineError::NonIntegerQy(x) => format!("Q*y is not an integer at x = {x}"),
            EngineError::OffGridCrossing => "a crossing is off the integer grid".to_string(),
            EngineError::ParseError(s) => s.clone(),
            EngineError::AreaOverflow => "2*Q*area passed the 128-bit range (the lean path of `eval` sums it exactly)".to_string(),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct ChainSeg {
    pub x1: i64,
    pub x2: i64,
    pub y1: i64,
    pub y2: i64,
    pub pe: i64,
    pub qe: i64,
    pub qy1: i128,
    pub slope_q: i128,
    pub exact_slope: bool,
}

impl ChainSeg {
    #[inline]
    fn new(x1: i64, y1: i64, x2: i64, y2: i64, q: i64) -> Self {
        debug_assert!(x1 < x2);
        let dx = x2 - x1;
        let dy = y2 - y1;
        let g = gcd_i64(dx, dy);
        let pe = dx / g;
        let qe = dy / g;
        let exact_slope = q % pe == 0;
        let slope_q = if exact_slope {
            (q / pe) as i128 * qe as i128
        } else {
            0
        };
        let qy1 = q as i128 * y1 as i128;
        Self {
            x1,
            x2,
            y1,
            y2,
            pe,
            qe,
            qy1,
            slope_q,
            exact_slope,
        }
    }

    #[inline(always)]
    fn eval_qy(&self, x: i64, q: i64) -> Result<i128, EngineError> {
        if self.exact_slope {
            Ok(self.qy1 + self.slope_q * (x - self.x1) as i128)
        } else if x == self.x1 {
            Ok(self.qy1)
        } else if x == self.x2 {
            Ok(q as i128 * self.y2 as i128)
        } else {
            let dx = (self.x2 - self.x1) as i128;
            let dy = (self.y2 - self.y1) as i128;
            let num = q as i128 * (self.y1 as i128 * dx + dy * (x - self.x1) as i128);
            if num % dx != 0 {
                return Err(EngineError::NonIntegerQy(x));
            }
            Ok(num / dx)
        }
    }
}

#[derive(Clone, Debug)]
pub struct Poly {
    pub xmin: i64,
    pub xmax: i64,
    pub lo: Vec<ChainSeg>,
    pub up: Vec<ChainSeg>,
    pub max_qy_abs: i128,
    pub all_exact: bool,
    pub canon_key: Vec<(i64, i64)>,
}

#[inline]
fn cross_pt(o: (i64, i64), a: (i64, i64), b: (i64, i64)) -> i128 {
    (a.0 - o.0) as i128 * (b.1 - o.1) as i128 - (a.1 - o.1) as i128 * (b.0 - o.0) as i128
}

/// Build lower and upper x-monotone convex chains matching `union_area2.cpp:build_chains`.
pub fn build_poly(verts: &[(i64, i64)], q: i64) -> Poly {
    if verts.is_empty() {
        return Poly {
            xmin: 0,
            xmax: 0,
            lo: Vec::new(),
            up: Vec::new(),
            max_qy_abs: 0,
            all_exact: true,
            canon_key: Vec::new(),
        };
    }
    let mut xmin = verts[0].0;
    let mut xmax = verts[0].0;
    for &(x, _) in verts {
        if x < xmin {
            xmin = x;
        }
        if x > xmax {
            xmax = x;
        }
    }
    if xmin == xmax {
        return Poly {
            xmin,
            xmax,
            lo: Vec::new(),
            up: Vec::new(),
            max_qy_abs: 0,
            all_exact: true,
            canon_key: Vec::new(),
        };
    }

    let mut s = verts.to_vec();
    s.sort_unstable();
    s.dedup();

    let mut l_hull: Vec<(i64, i64)> = Vec::with_capacity(s.len());
    for &pt in &s {
        while l_hull.len() >= 2 && cross_pt(l_hull[l_hull.len() - 2], *l_hull.last().unwrap(), pt) <= 0
        {
            l_hull.pop();
        }
        l_hull.push(pt);
    }
    let mut u_hull: Vec<(i64, i64)> = Vec::with_capacity(s.len());
    for &pt in s.iter().rev() {
        while u_hull.len() >= 2 && cross_pt(u_hull[u_hull.len() - 2], *u_hull.last().unwrap(), pt) <= 0
        {
            u_hull.pop();
        }
        u_hull.push(pt);
    }
    u_hull.reverse();

    let mut ylo_l = i64::MAX;
    let mut yhi_l = i64::MIN;
    let mut ylo_r = i64::MAX;
    let mut yhi_r = i64::MIN;
    for &(x, y) in verts {
        if x == xmin {
            ylo_l = ylo_l.min(y);
            yhi_l = yhi_l.max(y);
        }
        if x == xmax {
            ylo_r = ylo_r.min(y);
            yhi_r = yhi_r.max(y);
        }
    }

    let mut l2: Vec<(i64, i64)> = Vec::with_capacity(l_hull.len() + 2);
    for &pt in &l_hull {
        if (pt.0 == xmax && pt.1 != ylo_r) || (pt.0 == xmin && pt.1 != ylo_l) {
            continue;
        }
        if let Some(last) = l2.last_mut() {
            if last.0 == pt.0 {
                if pt.1 < last.1 {
                    last.1 = pt.1;
                }
                continue;
            }
        }
        l2.push(pt);
    }
    if l2.is_empty() || l2[0] != (xmin, ylo_l) {
        l2.insert(0, (xmin, ylo_l));
    }
    if *l2.last().unwrap() != (xmax, ylo_r) {
        l2.push((xmax, ylo_r));
    }

    let mut u2: Vec<(i64, i64)> = Vec::with_capacity(u_hull.len() + 2);
    for &pt in &u_hull {
        if (pt.0 == xmax && pt.1 != yhi_r) || (pt.0 == xmin && pt.1 != yhi_l) {
            continue;
        }
        if let Some(last) = u2.last_mut() {
            if last.0 == pt.0 {
                if pt.1 > last.1 {
                    last.1 = pt.1;
                }
                continue;
            }
        }
        u2.push(pt);
    }
    if u2.is_empty() || u2[0] != (xmin, yhi_l) {
        u2.insert(0, (xmin, yhi_l));
    }
    if *u2.last().unwrap() != (xmax, yhi_r) {
        u2.push((xmax, yhi_r));
    }

    let mut lo = Vec::with_capacity(l2.len().saturating_sub(1));
    let mut up = Vec::with_capacity(u2.len().saturating_sub(1));
    let mut all_exact = true;
    let mut max_qy_abs: i128 = 0;
    let q128 = q as i128;

    for &(x, y) in l2.iter().chain(u2.iter()) {
        let _ = x;
        let v = (q128 * y as i128).abs();
        if v > max_qy_abs {
            max_qy_abs = v;
        }
    }
    for w in l2.windows(2) {
        if w[0].0 < w[1].0 {
            let seg = ChainSeg::new(w[0].0, w[0].1, w[1].0, w[1].1, q);
            all_exact &= seg.exact_slope;
            lo.push(seg);
        }
    }
    for w in u2.windows(2) {
        if w[0].0 < w[1].0 {
            let seg = ChainSeg::new(w[0].0, w[0].1, w[1].0, w[1].1, q);
            all_exact &= seg.exact_slope;
            up.push(seg);
        }
    }

    let mut canon_key = Vec::with_capacity(l2.len() + u2.len() + 1);
    canon_key.extend_from_slice(&l2);
    canon_key.push((i64::MIN, i64::MIN));
    canon_key.extend_from_slice(&u2);

    Poly {
        xmin,
        xmax,
        lo,
        up,
        max_qy_abs,
        all_exact,
        canon_key,
    }
}

#[derive(Clone, Copy, Debug)]
struct FastEdge {
    x1: i64,
    x2: i64,
    y1: i64,
    y2: i64,
    ymin: i64,
    ymax: i64,
    pe: i64,
    qe: i64,
    qy1: i128,
    slope_q: i128,
    intercept: i128,
    exact_slope: bool,
}

impl FastEdge {
    #[inline]
    fn from_seg(s: &ChainSeg) -> Self {
        let intercept = s.pe as i128 * s.y1 as i128 - s.qe as i128 * s.x1 as i128;
        Self {
            x1: s.x1,
            x2: s.x2,
            y1: s.y1,
            y2: s.y2,
            ymin: s.y1.min(s.y2),
            ymax: s.y1.max(s.y2),
            pe: s.pe,
            qe: s.qe,
            qy1: s.qy1,
            slope_q: s.slope_q,
            intercept,
            exact_slope: s.exact_slope,
        }
    }

    #[inline(always)]
    fn eval_qy_exact(&self, x: i64) -> i128 {
        self.qy1 + self.slope_q * (x - self.x1) as i128
    }
}

#[inline(always)]
fn check_edge_crossing(e: &FastEdge, f: &FastEdge) -> Result<Option<i64>, EngineError> {
    if e.ymax < f.ymin || f.ymax < e.ymin {
        return Ok(None);
    }
    let lo = e.x1.max(f.x1);
    let hi = e.x2.min(f.x2);
    if lo >= hi {
        return Ok(None);
    }
    let d = e.pe as i128 * f.qe as i128 - e.qe as i128 * f.pe as i128;
    if d == 0 {
        return Ok(None);
    }
    let cr = (f.x1 - e.x1) as i128 * f.qe as i128 - (f.y1 - e.y1) as i128 * f.pe as i128;
    let (d_pos, cr_pos) = if d > 0 { (d, cr) } else { (-d, -cr) };
    let num = e.pe as i128 * cr_pos;
    if num <= (lo - e.x1) as i128 * d_pos || num >= (hi - e.x1) as i128 * d_pos {
        return Ok(None);
    }
    if cr % d != 0 {
        return Err(EngineError::OffGridCrossing);
    }
    let xs = (e.x1 as i128 + e.pe as i128 * (cr / d)) as i64;
    if xs > lo && xs < hi {
        Ok(Some(xs))
    } else {
        Ok(None)
    }
}

/// Exact crossing of two edges ALREADY known to strictly cross inside `(xa, xb)`.
#[inline(always)]
fn exact_known_crossing(e: &FastEdge, f: &FastEdge) -> Result<i64, EngineError> {
    let d = e.pe as i128 * f.qe as i128 - e.qe as i128 * f.pe as i128;
    debug_assert!(d != 0);
    let cr = (f.x1 - e.x1) as i128 * f.qe as i128 - (f.y1 - e.y1) as i128 * f.pe as i128;
    if cr % d != 0 {
        return Err(EngineError::OffGridCrossing);
    }
    Ok((e.x1 as i128 + e.pe as i128 * (cr / d)) as i64)
}

#[derive(Clone, Copy)]
struct SpanItem {
    yl: i128,
    yr: i128,
    idx: u32,
}

/// Bottom-up/recursive merge sort by `yr` that visits every strict `(yl_i < yl_j, yr_i > yr_j)`
/// inversion in `O(M log M + K_slab)` and emits exact crossing abscissas.
fn merge_sort_inversions(
    arr: &mut [SpanItem],
    tmp: &mut [SpanItem],
    edges: &[FastEdge],
    out_ev: &mut Vec<i64>,
) -> Result<(), EngineError> {
    let n = arr.len();
    if n <= 1 {
        return Ok(());
    }
    if n <= 24 {
        // Insertion sort fast path for small subarrays
        for j in 1..n {
            let key = arr[j];
            let mut i = j;
            while i > 0 && arr[i - 1].yr > key.yr {
                let xs = exact_known_crossing(&edges[arr[i - 1].idx as usize], &edges[key.idx as usize])?;
                out_ev.push(xs);
                arr[i] = arr[i - 1];
                i -= 1;
            }
            arr[i] = key;
        }
        return Ok(());
    }
    let mid = n / 2;
    merge_sort_inversions(&mut arr[..mid], &mut tmp[..mid], edges, out_ev)?;
    merge_sort_inversions(&mut arr[mid..], &mut tmp[mid..], edges, out_ev)?;
    if arr[mid - 1].yr <= arr[mid].yr {
        return Ok(());
    }
    let mut i = 0;
    let mut j = mid;
    let mut k = 0;
    while i < mid && j < n {
        if arr[i].yr <= arr[j].yr {
            tmp[k] = arr[i];
            i += 1;
        } else {
            let r_edge = &edges[arr[j].idx as usize];
            for item in &arr[i..mid] {
                let xs = exact_known_crossing(&edges[item.idx as usize], r_edge)?;
                out_ev.push(xs);
            }
            tmp[k] = arr[j];
            j += 1;
        }
        k += 1;
    }
    if i < mid {
        tmp[k..k + (mid - i)].copy_from_slice(&arr[i..mid]);
    } else if j < n {
        tmp[k..k + (n - j)].copy_from_slice(&arr[j..n]);
    }
    arr.copy_from_slice(&tmp[..n]);
    Ok(())
}

/// Deduplicate & merge overlapping collinear segments on identical lines `(pe, qe, intercept)`.
fn merge_collinear_edges(mut raw: Vec<FastEdge>) -> Vec<FastEdge> {
    if raw.len() <= 1 {
        return raw;
    }
    raw.sort_unstable_by(|a, b| {
        a.pe.cmp(&b.pe)
            .then(a.qe.cmp(&b.qe))
            .then(a.intercept.cmp(&b.intercept))
            .then(a.x1.cmp(&b.x1))
            .then(a.x2.cmp(&b.x2))
    });
    let mut out: Vec<FastEdge> = Vec::with_capacity(raw.len());
    for e in raw {
        if let Some(last) = out.last_mut() {
            if last.pe == e.pe
                && last.qe == e.qe
                && last.intercept == e.intercept
                && last.exact_slope == e.exact_slope
                && e.x1 <= last.x2
            {
                if e.x2 > last.x2 {
                    last.x2 = e.x2;
                    last.y2 = e.y2;
                    last.ymin = last.ymin.min(e.ymin);
                    last.ymax = last.ymax.max(e.ymax);
                }
                continue;
            }
        }
        out.push(e);
    }
    out
}

fn find_crossings_quadratic(
    edges: &[FastEdge],
    nthreads: usize,
) -> Result<Vec<i64>, EngineError> {
    let m = edges.len();
    if m < 2 {
        return Ok(Vec::new());
    }
    if nthreads <= 1 || m < 128 {
        let mut out = Vec::new();
        for a in 0..m {
            let e = &edges[a];
            for b in (a + 1)..m {
                let f = &edges[b];
                if f.x1 >= e.x2 {
                    break;
                }
                if let Some(xs) = check_edge_crossing(e, f)? {
                    out.push(xs);
                }
            }
        }
        return Ok(out);
    }

    let nxt = AtomicUsize::new(0);
    let mut per_t: Vec<Result<Vec<i64>, EngineError>> = (0..nthreads).map(|_| Ok(Vec::new())).collect();
    std::thread::scope(|s| {
        for slot in &mut per_t {
            let nxt_ref = &nxt;
            s.spawn(move || {
                let mut local = Vec::new();
                loop {
                    let a0 = nxt_ref.fetch_add(16, Ordering::Relaxed);
                    if a0 >= m {
                        break;
                    }
                    let a1 = (a0 + 16).min(m);
                    for a in a0..a1 {
                        let e = &edges[a];
                        for b in (a + 1)..m {
                            let f = &edges[b];
                            if f.x1 >= e.x2 {
                                break;
                            }
                            match check_edge_crossing(e, f) {
                                Ok(Some(xs)) => local.push(xs),
                                Ok(None) => {}
                                Err(err) => {
                                    *slot = Err(err);
                                    return;
                                }
                            }
                        }
                    }
                }
                *slot = Ok(local);
            });
        }
    });
    let mut out = Vec::new();
    for res in per_t {
        out.extend(res?);
    }
    Ok(out)
}

/// Exact output-sensitive vertical-slab inversion crossing finder (`O(E log E + K)`).
fn find_crossings_slab_sweep(edges: &[FastEdge], nthreads: usize) -> Result<Vec<i64>, EngineError> {
    find_crossings_slab_sweep_capped(edges, nthreads, usize::MAX)
}

/// `find_crossings_slab_sweep` on at most as many threads as fit `budget` bytes of per-slab lists (about 160 bytes
/// per edge spanning a slab and 48 per edge ending inside it, per thread); the crossings found are the same.
fn find_crossings_slab_sweep_capped(
    edges: &[FastEdge],
    nthreads: usize,
    budget: usize,
) -> Result<Vec<i64>, EngineError> {
    let m = edges.len();
    let mut pts: Vec<i64> = Vec::with_capacity(m * 2);
    for e in edges {
        pts.push(e.x1);
        pts.push(e.x2);
    }
    pts.sort_unstable();
    pts.dedup();
    if pts.len() < 2 {
        return Ok(Vec::new());
    }

    let num_intervals = pts.len() - 1;
    let target_slabs = (m / 8)
        .clamp(nthreads.max(1) * 4, 2048)
        .min(num_intervals);
    let mut cuts: Vec<i64> = Vec::with_capacity(target_slabs + 1);
    for s in 0..target_slabs {
        let idx = s * num_intervals / target_slabs;
        cuts.push(pts[idx]);
    }
    cuts.push(*pts.last().unwrap());
    cuts.dedup();
    let n_slabs = cuts.len() - 1;
    let nthreads = if budget == usize::MAX || nthreads <= 1 {
        nthreads
    } else {
        // edges spanning slab k (x1 <= cuts[k], x2 >= cuts[k+1]) and edges ending inside it
        let mut span_d = vec![0i64; n_slabs + 1];
        let mut short_d = vec![0i64; n_slabs + 1];
        for e in edges {
            let k_first = cuts.partition_point(|&c| c < e.x1); // first k with cuts[k] >= x1
            let k_end = cuts.partition_point(|&c| c <= e.x2).saturating_sub(1); // slabs k < k_end have cuts[k+1] <= x2
            if k_first < k_end {
                span_d[k_first] += 1;
                span_d[k_end] -= 1;
            }
            // the slabs holding its two ends
            for x in [e.x1, e.x2] {
                let k = cuts.partition_point(|&c| c <= x).saturating_sub(1).min(n_slabs - 1);
                short_d[k] += 1;
                short_d[k + 1] -= 1;
            }
        }
        let (mut cs, mut ch, mut ms, mut mh) = (0i64, 0i64, 0i64, 0i64);
        for k in 0..n_slabs {
            cs += span_d[k];
            ch += short_d[k];
            ms = ms.max(cs);
            mh = mh.max(ch);
        }
        let per_thread = ms as usize * 160 + mh as usize * 48 + (1 << 20);
        nthreads.min((budget / per_thread).max(1))
    };

    // Prefix max of x2 on `edges` (which is sorted by x1) for pruning
    let mut pref_max_x2: Vec<i64> = Vec::with_capacity(m);
    let mut cur_max = i64::MIN;
    for e in edges {
        if e.x2 > cur_max {
            cur_max = e.x2;
        }
        pref_max_x2.push(cur_max);
    }

    let process_slab = |slab_idx: usize,
                        span: &mut Vec<SpanItem>,
                        tmp: &mut Vec<SpanItem>,
                        short: &mut Vec<(i128, i128, u32)>,
                        span_y: &mut Vec<(i128, i128, u32)>,
                        pref_max_y: &mut Vec<i128>,
                        out_ev: &mut Vec<i64>|
     -> Result<(), EngineError> {
        let xa = cuts[slab_idx];
        let xb = cuts[slab_idx + 1];
        span.clear();
        short.clear();

        let hi_idx = edges.partition_point(|e| e.x1 < xb);
        let mut i = hi_idx;
        while i > 0 {
            i -= 1;
            if pref_max_x2[i] <= xa {
                break;
            }
            let e = &edges[i];
            if e.x2 <= xa {
                continue;
            }
            if e.x1 <= xa && e.x2 >= xb {
                let yl = e.eval_qy_exact(xa);
                let yr = e.eval_qy_exact(xb);
                span.push(SpanItem {
                    yl,
                    yr,
                    idx: i as u32,
                });
            } else {
                let sx1 = e.x1.max(xa);
                let sx2 = e.x2.min(xb);
                let y1 = e.eval_qy_exact(sx1);
                let y2 = e.eval_qy_exact(sx2);
                short.push((y1.min(y2), y1.max(y2), i as u32));
            }
        }

        // 1. Spanning vs Spanning via exact merge-sort inversion enumeration
        if span.len() >= 2 {
            let slen = span.len();
            span.sort_unstable_by(|a, b| a.yl.cmp(&b.yl).then(a.yr.cmp(&b.yr)));
            if tmp.len() < slen {
                tmp.resize(slen, SpanItem { yl: 0, yr: 0, idx: 0 });
            }
            merge_sort_inversions(span, &mut tmp[..slen], edges, out_ev)?;
        }

        if short.is_empty() {
            return Ok(());
        }

        // 2. Short vs Short
        for a in 0..short.len() {
            let (smin_a, smax_a, ia) = short[a];
            let ea = &edges[ia as usize];
            for &(smin_b, smax_b, ib) in &short[(a + 1)..] {
                if smax_a < smin_b || smax_b < smin_a {
                    continue;
                }
                if let Some(xs) = check_edge_crossing(ea, &edges[ib as usize])? {
                    if xs > xa && xs < xb {
                        out_ev.push(xs);
                    }
                }
            }
        }

        // 3. Short vs Spanning with y-interval pruning
        if !span.is_empty() {
            span_y.clear();
            span_y.reserve(span.len());
            for item in span.iter() {
                span_y.push((item.yl.min(item.yr), item.yl.max(item.yr), item.idx));
            }
            span_y.sort_unstable_by_key(|t| t.0);
            pref_max_y.clear();
            pref_max_y.reserve(span_y.len());
            let mut my = i128::MIN;
            for &(_, emax, _) in span_y.iter() {
                if emax > my {
                    my = emax;
                }
                pref_max_y.push(my);
            }

            for &(symin, symax, si) in short.iter() {
                let se = &edges[si as usize];
                let end = span_y.partition_point(|t| t.0 <= symax);
                let mut p = end;
                while p > 0 {
                    p -= 1;
                    if pref_max_y[p] < symin {
                        break;
                    }
                    if span_y[p].1 < symin {
                        continue;
                    }
                    if let Some(xs) = check_edge_crossing(se, &edges[span_y[p].2 as usize])? {
                        if xs > xa && xs < xb {
                            out_ev.push(xs);
                        }
                    }
                }
            }
        }
        Ok(())
    };

    if nthreads <= 1 || n_slabs < 4 {
        let mut span = Vec::new();
        let mut tmp = Vec::new();
        let mut short = Vec::new();
        let mut span_y = Vec::new();
        let mut pref_max_y = Vec::new();
        let mut out = Vec::new();
        for k in 0..n_slabs {
            process_slab(
                k,
                &mut span,
                &mut tmp,
                &mut short,
                &mut span_y,
                &mut pref_max_y,
                &mut out,
            )?;
        }
        return Ok(out);
    }

    let nxt = AtomicUsize::new(0);
    let mut per_t: Vec<Result<Vec<i64>, EngineError>> = (0..nthreads).map(|_| Ok(Vec::new())).collect();
    std::thread::scope(|s| {
        for slot in &mut per_t {
            let nxt_ref = &nxt;
            let ps_ref = &process_slab;
            s.spawn(move || {
                let mut span = Vec::new();
                let mut tmp = Vec::new();
                let mut short = Vec::new();
                let mut span_y = Vec::new();
                let mut pref_max_y = Vec::new();
                let mut local = Vec::new();
                loop {
                    let k = nxt_ref.fetch_add(1, Ordering::Relaxed);
                    if k >= n_slabs {
                        break;
                    }
                    if let Err(err) = ps_ref(
                        k,
                        &mut span,
                        &mut tmp,
                        &mut short,
                        &mut span_y,
                        &mut pref_max_y,
                        &mut local,
                    ) {
                        *slot = Err(err);
                        return;
                    }
                }
                *slot = Ok(local);
            });
        }
    });
    let mut out = Vec::new();
    for res in per_t {
        out.extend(res?);
    }
    Ok(out)
}

#[repr(align(64))]
struct AlignedI128(i128);

#[derive(Clone, Copy)]
struct ActivePoly {
    id: u32,
    xmax: i64,
    lo_idx: u16,
    up_idx: u16,
}

#[inline(always)]
fn union_len_i64(iv: &mut [(i64, i64)]) -> i128 {
    match iv.len() {
        0 => 0,
        1 => (iv[0].1 - iv[0].0) as i128,
        _ => {
            iv.sort_unstable_by_key(|p| p.0);
            let mut len: i128 = 0;
            let mut cs = iv[0].0;
            let mut ce = iv[0].1;
            for &(a, b) in &iv[1..] {
                if a > ce {
                    len += (ce - cs) as i128;
                    cs = a;
                    ce = b;
                } else if b > ce {
                    ce = b;
                }
            }
            len + (ce - cs) as i128
        }
    }
}

#[inline(always)]
fn union_len_i128(iv: &mut [(i128, i128)]) -> i128 {
    match iv.len() {
        0 => 0,
        1 => iv[0].1 - iv[0].0,
        _ => {
            iv.sort_unstable_by_key(|p| p.0);
            let mut len: i128 = 0;
            let mut cs = iv[0].0;
            let mut ce = iv[0].1;
            for &(a, b) in &iv[1..] {
                if a > ce {
                    len += ce - cs;
                    cs = a;
                    ce = b;
                } else if b > ce {
                    ce = b;
                }
            }
            len + (ce - cs)
        }
    }
}

/// Reusable thread-local scratch buffers for zero-allocation repeated `class_area` calls.
#[derive(Default)]
pub struct ClassScratch {
    iv64_l: Vec<(i64, i64)>,
    iv64_r: Vec<(i64, i64)>,
    iv128_l: Vec<(i128, i128)>,
    iv128_r: Vec<(i128, i128)>,
    act: Vec<ActivePoly>,
    cand: Vec<u32>,
}

fn sweep_chunk_i64(
    polys: &[Poly],
    byx: &[u32],
    ev: &[i64],
    k0: usize,
    k1: usize,
    q: i64,
    sc: &mut ClassScratch,
) -> Result<i128, EngineError> {
    let x_first_end = ev[k0 + 1];
    let x_last_start = ev[k1 - 1];
    sc.cand.clear();
    for &id in byx {
        let p = &polys[id as usize];
        if p.xmin > x_last_start {
            break;
        }
        if p.xmax >= x_first_end {
            sc.cand.push(id);
        }
    }
    if sc.cand.is_empty() {
        return Ok(0);
    }

    sc.act.clear();
    let mut next_cand = 0usize;
    let mut part: i128 = 0;

    for k in k0..k1 {
        let xa = ev[k];
        let xb = ev[k + 1];
        let dx = (xb - xa) as i128;

        // Swap-remove expired polygons
        let mut idx = 0;
        while idx < sc.act.len() {
            if sc.act[idx].xmax < xb {
                sc.act.swap_remove(idx);
            } else {
                idx += 1;
            }
        }
        // Admit newly starting polygons
        while next_cand < sc.cand.len() {
            let pid = sc.cand[next_cand];
            let p = &polys[pid as usize];
            if p.xmin > xa {
                break;
            }
            next_cand += 1;
            if p.xmax >= xb {
                let mut li = 0usize;
                while li + 1 < p.lo.len() && p.lo[li].x2 <= xa {
                    li += 1;
                }
                let mut ui = 0usize;
                while ui + 1 < p.up.len() && p.up[ui].x2 <= xa {
                    ui += 1;
                }
                sc.act.push(ActivePoly {
                    id: pid,
                    xmax: p.xmax,
                    lo_idx: li as u16,
                    up_idx: ui as u16,
                });
            }
        }

        sc.iv64_l.clear();
        sc.iv64_r.clear();
        for ap in &mut sc.act {
            let p = &polys[ap.id as usize];
            let mut li = ap.lo_idx as usize;
            while li + 1 < p.lo.len() && p.lo[li].x2 <= xa {
                li += 1;
            }
            ap.lo_idx = li as u16;
            let mut ui = ap.up_idx as usize;
            while ui + 1 < p.up.len() && p.up[ui].x2 <= xa {
                ui += 1;
            }
            ap.up_idx = ui as u16;

            let slo = &p.lo[li];
            let sup = &p.up[ui];
            let (la, lb) = if slo.exact_slope {
                let a = slo.qy1 + slo.slope_q * (xa - slo.x1) as i128;
                (a as i64, (a + slo.slope_q * dx) as i64)
            } else {
                (slo.eval_qy(xa, q)? as i64, slo.eval_qy(xb, q)? as i64)
            };
            let (ua, ub) = if sup.exact_slope {
                let a = sup.qy1 + sup.slope_q * (xa - sup.x1) as i128;
                (a as i64, (a + sup.slope_q * dx) as i64)
            } else {
                (sup.eval_qy(xa, q)? as i64, sup.eval_qy(xb, q)? as i64)
            };
            if ua > la {
                sc.iv64_l.push((la, ua));
            }
            if ub > lb {
                sc.iv64_r.push((lb, ub));
            }
        }
        let ls0 = union_len_i64(&mut sc.iv64_l);
        let ls1 = union_len_i64(&mut sc.iv64_r);
        part = ls0
            .checked_add(ls1)
            .and_then(|l| dx.checked_mul(l))
            .and_then(|t| part.checked_add(t))
            .ok_or(EngineError::AreaOverflow)?;
    }
    Ok(part)
}

fn sweep_chunk_i128(
    polys: &[Poly],
    byx: &[u32],
    ev: &[i64],
    k0: usize,
    k1: usize,
    q: i64,
    sc: &mut ClassScratch,
) -> Result<i128, EngineError> {
    let x_first_end = ev[k0 + 1];
    let x_last_start = ev[k1 - 1];
    sc.cand.clear();
    for &id in byx {
        let p = &polys[id as usize];
        if p.xmin > x_last_start {
            break;
        }
        if p.xmax >= x_first_end {
            sc.cand.push(id);
        }
    }
    if sc.cand.is_empty() {
        return Ok(0);
    }

    sc.act.clear();
    let mut next_cand = 0usize;
    let mut part: i128 = 0;

    for k in k0..k1 {
        let xa = ev[k];
        let xb = ev[k + 1];
        let dx = (xb - xa) as i128;

        let mut idx = 0;
        while idx < sc.act.len() {
            if sc.act[idx].xmax < xb {
                sc.act.swap_remove(idx);
            } else {
                idx += 1;
            }
        }
        while next_cand < sc.cand.len() {
            let pid = sc.cand[next_cand];
            let p = &polys[pid as usize];
            if p.xmin > xa {
                break;
            }
            next_cand += 1;
            if p.xmax >= xb {
                let mut li = 0usize;
                while li + 1 < p.lo.len() && p.lo[li].x2 <= xa {
                    li += 1;
                }
                let mut ui = 0usize;
                while ui + 1 < p.up.len() && p.up[ui].x2 <= xa {
                    ui += 1;
                }
                sc.act.push(ActivePoly {
                    id: pid,
                    xmax: p.xmax,
                    lo_idx: li as u16,
                    up_idx: ui as u16,
                });
            }
        }

        sc.iv128_l.clear();
        sc.iv128_r.clear();
        for ap in &mut sc.act {
            let p = &polys[ap.id as usize];
            let mut li = ap.lo_idx as usize;
            while li + 1 < p.lo.len() && p.lo[li].x2 <= xa {
                li += 1;
            }
            ap.lo_idx = li as u16;
            let mut ui = ap.up_idx as usize;
            while ui + 1 < p.up.len() && p.up[ui].x2 <= xa {
                ui += 1;
            }
            ap.up_idx = ui as u16;

            let slo = &p.lo[li];
            let sup = &p.up[ui];
            let (la, lb) = if slo.exact_slope {
                let a = slo.qy1 + slo.slope_q * (xa - slo.x1) as i128;
                (a, a + slo.slope_q * dx)
            } else {
                (slo.eval_qy(xa, q)?, slo.eval_qy(xb, q)?)
            };
            let (ua, ub) = if sup.exact_slope {
                let a = sup.qy1 + sup.slope_q * (xa - sup.x1) as i128;
                (a, a + sup.slope_q * dx)
            } else {
                (sup.eval_qy(xa, q)?, sup.eval_qy(xb, q)?)
            };
            if ua > la {
                sc.iv128_l.push((la, ua));
            }
            if ub > lb {
                sc.iv128_r.push((lb, ub));
            }
        }
        let ls0 = union_len_i128(&mut sc.iv128_l);
        let ls1 = union_len_i128(&mut sc.iv128_r);
        part = ls0
            .checked_add(ls1)
            .and_then(|l| dx.checked_mul(l))
            .and_then(|t| part.checked_add(t))
            .ok_or(EngineError::AreaOverflow)?;
    }
    Ok(part)
}

/// Exact `2 * Q * area` given already canonically deduplicated non-degenerate polygon IDs.
fn class_area_deduped(
    polys: &[Poly],
    dedup_ids: &[u32],
    q: i64,
    nthreads: usize,
    scratch: Option<&mut ClassScratch>,
) -> Result<i128, EngineError> {
    if dedup_ids.is_empty() {
        return Ok(0);
    }
    let mut uniq_ids: Vec<u32> = dedup_ids.to_vec();

    // Collect vertex x-events and edges
    let mut ev: Vec<i64> = Vec::with_capacity(uniq_ids.len() * 6);
    let mut raw_edges: Vec<FastEdge> = Vec::with_capacity(uniq_ids.len() * 6);
    let mut all_exact = true;
    let mut max_qy_abs: i128 = 0;

    for &id in &uniq_ids {
        let p = &polys[id as usize];
        all_exact &= p.all_exact;
        if p.max_qy_abs > max_qy_abs {
            max_qy_abs = p.max_qy_abs;
        }
        ev.push(p.xmin);
        ev.push(p.xmax);
        for seg in &p.lo {
            ev.push(seg.x1);
            ev.push(seg.x2);
            raw_edges.push(FastEdge::from_seg(seg));
        }
        for seg in &p.up {
            ev.push(seg.x1);
            ev.push(seg.x2);
            raw_edges.push(FastEdge::from_seg(seg));
        }
    }

    let mut edges = merge_collinear_edges(raw_edges);
    edges.sort_unstable_by_key(|e| e.x1);

    let crossings = if edges.len() <= 512 || !all_exact {
        find_crossings_quadratic(&edges, nthreads)?
    } else {
        find_crossings_slab_sweep(&edges, nthreads)?
    };
    ev.extend(crossings);
    ev.sort_unstable();
    ev.dedup();

    if ev.len() < 2 {
        return Ok(0);
    }
    let num_slabs = ev.len() - 1;
    uniq_ids.sort_unstable_by_key(|&id| polys[id as usize].xmin);

    let use_i64 = max_qy_abs <= (i64::MAX / 4) as i128;

    if nthreads <= 1 || num_slabs < 256 {
        let mut local_sc;
        let sc = match scratch {
            Some(s) => s,
            None => {
                local_sc = ClassScratch::default();
                &mut local_sc
            }
        };
        if use_i64 {
            return sweep_chunk_i64(polys, &uniq_ids, &ev, 0, num_slabs, q, sc);
        } else {
            return sweep_chunk_i128(polys, &uniq_ids, &ev, 0, num_slabs, q, sc);
        }
    }

    let ch = (num_slabs / (nthreads * 8)).clamp(64, 2048);
    let nk = AtomicUsize::new(0);
    let mut parts: Vec<Result<AlignedI128, EngineError>> =
        (0..nthreads).map(|_| Ok(AlignedI128(0))).collect();

    std::thread::scope(|s| {
        for slot in &mut parts {
            let nk_ref = &nk;
            let byx_ref = &uniq_ids;
            let ev_ref = &ev;
            s.spawn(move || {
                let mut sc = ClassScratch::default();
                let mut acc: i128 = 0;
                loop {
                    let k0 = nk_ref.fetch_add(ch, Ordering::Relaxed);
                    if k0 >= num_slabs {
                        break;
                    }
                    let k1 = (k0 + ch).min(num_slabs);
                    let res = if use_i64 {
                        sweep_chunk_i64(polys, byx_ref, ev_ref, k0, k1, q, &mut sc)
                    } else {
                        sweep_chunk_i128(polys, byx_ref, ev_ref, k0, k1, q, &mut sc)
                    };
                    match res {
                        Ok(v) => match acc.checked_add(v) {
                            Some(a) => acc = a,
                            None => {
                                *slot = Err(EngineError::AreaOverflow);
                                return;
                            }
                        },
                        Err(err) => {
                            *slot = Err(err);
                            return;
                        }
                    }
                }
                *slot = Ok(AlignedI128(acc));
            });
        }
    });

    let mut total: i128 = 0;
    for p in parts {
        total = total.checked_add(p?.0).ok_or(EngineError::AreaOverflow)?;
    }
    Ok(total)
}

/// Exact `2 * Q * area` for a single residue class covering polygon indices `ids`.
#[allow(dead_code)]
pub fn class_area(
    polys: &[Poly],
    ids: &[usize],
    q: i64,
    nthreads: usize,
    scratch: Option<&mut ClassScratch>,
) -> Result<i128, EngineError> {
    if ids.is_empty() {
        return Ok(0);
    }
    let mut uniq_ids: Vec<u32> = Vec::with_capacity(ids.len());
    for &id in ids {
        let p = &polys[id];
        if p.xmin < p.xmax && !p.lo.is_empty() && !p.up.is_empty() {
            uniq_ids.push(id as u32);
        }
    }
    if uniq_ids.is_empty() {
        return Ok(0);
    }
    uniq_ids.sort_unstable();
    uniq_ids.dedup();
    if uniq_ids.len() > 1 {
        let mut seen: std::collections::HashSet<&[(i64, i64)]> =
            std::collections::HashSet::with_capacity(uniq_ids.len());
        uniq_ids.retain(|&id| seen.insert(&polys[id as usize].canon_key));
    }
    class_area_deduped(polys, &uniq_ids, q, nthreads, scratch)
}

/// Compute `2 * Q * area` for all `R` classes with:
/// 1. Global polygon geometry interning (`canon_key`),
/// 2. Exact identical-class deduplication (classes with identical polygon sets are evaluated once),
/// 3. Adaptive parallelism over unique jobs (`U >= 2*T`) or inside each job (`U < 2*T`).
pub fn compute_all_classes(
    polys: &[Poly],
    cov: &[Vec<usize>],
    q: i64,
    nthreads: usize,
) -> Result<Vec<i128>, EngineError> {
    let r = cov.len();
    let t = nthreads.max(1);
    if r == 0 {
        return Ok(Vec::new());
    }

    // 1. Intern geometrically identical polygons once across all classes
    let mut canon_map: std::collections::HashMap<&[(i64, i64)], u32> =
        std::collections::HashMap::with_capacity(polys.len());
    let mut canon_of: Vec<Option<u32>> = Vec::with_capacity(polys.len());
    for (idx, p) in polys.iter().enumerate() {
        if p.xmin < p.xmax && !p.lo.is_empty() && !p.up.is_empty() {
            let rep = *canon_map.entry(&p.canon_key).or_insert(idx as u32);
            canon_of.push(Some(rep));
        } else {
            canon_of.push(None);
        }
    }

    // 2. Deduplicate classes sharing the exact same canonical polygon set
    let mut job_map: std::collections::HashMap<Vec<u32>, usize> =
        std::collections::HashMap::with_capacity(r.min(4096));
    let mut unique_jobs: Vec<(Vec<u32>, Vec<usize>)> = Vec::new();
    let mut out = vec![0i128; r];

    for (r_idx, ids) in cov.iter().enumerate() {
        if ids.is_empty() {
            continue;
        }
        let mut key: Vec<u32> = Vec::with_capacity(ids.len());
        for &id in ids {
            if let Some(cid) = canon_of[id] {
                key.push(cid);
            }
        }
        if key.is_empty() {
            continue;
        }
        key.sort_unstable();
        key.dedup();
        if let Some(&jid) = job_map.get(&key) {
            unique_jobs[jid].1.push(r_idx);
        } else {
            let jid = unique_jobs.len();
            job_map.insert(key.clone(), jid);
            unique_jobs.push((key, vec![r_idx]));
        }
    }

    let u = unique_jobs.len();
    if u == 0 {
        return Ok(out);
    }

    // 3. Adaptive parallelism over unique jobs vs inside each job
    if t == 1 {
        let mut sc = ClassScratch::default();
        for (key, owners) in &unique_jobs {
            let area = class_area_deduped(polys, key, q, 1, Some(&mut sc))?;
            for &r_idx in owners {
                out[r_idx] = area;
            }
        }
        return Ok(out);
    }

    if u >= 2 * t {
        let nxt = AtomicUsize::new(0);
        let mut per_t: Vec<Result<Vec<(usize, i128)>, EngineError>> =
            (0..t).map(|_| Ok(Vec::new())).collect();
        std::thread::scope(|s| {
            for slot in &mut per_t {
                let nxt_ref = &nxt;
                let jobs_ref = &unique_jobs;
                s.spawn(move || {
                    let mut sc = ClassScratch::default();
                    let mut local = Vec::new();
                    loop {
                        let jid = nxt_ref.fetch_add(1, Ordering::Relaxed);
                        if jid >= u {
                            break;
                        }
                        match class_area_deduped(polys, &jobs_ref[jid].0, q, 1, Some(&mut sc)) {
                            Ok(v) => local.push((jid, v)),
                            Err(err) => {
                                *slot = Err(err);
                                return;
                            }
                        }
                    }
                    *slot = Ok(local);
                });
            }
        });
        for res in per_t {
            for (jid, area) in res? {
                for &r_idx in &unique_jobs[jid].1 {
                    out[r_idx] = area;
                }
            }
        }
    } else {
        for (key, owners) in &unique_jobs {
            let area = class_area_deduped(polys, key, q, t, None)?;
            for &r_idx in owners {
                out[r_idx] = area;
            }
        }
    }
    Ok(out)
}

// ---------------------------------------------------------------------------------------------------------------
// Lean polygon store (2026-12-16).  The same union as `class_area_deduped` for the in-process path of
// `lattice::leading_constant`, with the chains of every polygon in one shared array of 32-byte segments instead of
// one `Poly` (about 500 bytes) each, the crossing search's edges merged in batches and freed before the sweep, and
// the sweep's threads capped so that their active sets fit a memory budget.  The events, the merged edges, the
// crossings and the sweep's arithmetic are those of `class_area_deduped` with its `i64` path, so the sum is the same.
// ---------------------------------------------------------------------------------------------------------------

/// A chain segment with an exact slope: `Q*y(x) = qy1 + slope_q*(x - x1)` on `[x1, x2]` (48 bytes).
#[derive(Clone, Copy, Debug)]
pub struct LeanSeg {
    pub x1: i64,
    pub x2: i64,
    pub qy1: i128,
    pub slope_q: i128,
}

/// Polygons as chains in one array: polygon `id` has its lower chain at `segs[off[id]..][..nlo[id]]`, then its
/// upper chain (`nup[id]` segments).
#[derive(Default)]
pub struct LeanStore {
    pub xmin: Vec<i64>,
    pub xmax: Vec<i64>,
    off: Vec<u32>,
    nlo: Vec<u8>,
    nup: Vec<u8>,
    segs: Vec<LeanSeg>,
    /// the largest |Q*y| at a vertex: the sweep uses `i64` intervals up to `i64::MAX / 4`, as `class_area_deduped`
    pub max_qy_abs: i128,
}

impl LeanStore {
    pub fn len(&self) -> usize {
        self.xmin.len()
    }

    pub fn num_segs(&self) -> usize {
        self.segs.len()
    }

    /// Bytes held (capacities).
    pub fn bytes(&self) -> usize {
        self.xmin.capacity() * 8
            + self.xmax.capacity() * 8
            + self.off.capacity() * 4
            + self.nlo.capacity()
            + self.nup.capacity()
            + self.segs.capacity() * std::mem::size_of::<LeanSeg>()
    }

    pub fn shrink_to_fit(&mut self) {
        self.xmin.shrink_to_fit();
        self.xmax.shrink_to_fit();
        self.off.shrink_to_fit();
        self.nlo.shrink_to_fit();
        self.nup.shrink_to_fit();
        self.segs.shrink_to_fit();
    }

    #[inline(always)]
    fn lo(&self, id: usize) -> &[LeanSeg] {
        let o = self.off[id] as usize;
        &self.segs[o..o + self.nlo[id] as usize]
    }

    #[inline(always)]
    fn up(&self, id: usize) -> &[LeanSeg] {
        let o = self.off[id] as usize + self.nlo[id] as usize;
        &self.segs[o..o + self.nup[id] as usize]
    }

    /// Add the polygon that `build_poly(verts, q)` builds.  `Ok(Some(id))`; `Ok(None)` for a polygon without area
    /// (skipped, as `compute_all_classes` skips it); `Err(())` when it does not fit the lean form (a slope that is
    /// not exact, or a chain of more than 255 segments): the caller then uses the full pipeline.
    pub fn push(&mut self, verts: &[(i64, i64)], q: i64) -> Result<Option<u32>, ()> {
        let p = build_poly(verts, q);
        if !(p.xmin < p.xmax && !p.lo.is_empty() && !p.up.is_empty()) {
            return Ok(None);
        }
        if !p.all_exact || p.lo.len() > 255 || p.up.len() > 255 {
            if std::env::var_os("E34_AREA_LOG").is_some() {
                eprintln!("[area] lean form: exact slopes {}, chains of {} and {} segments", p.all_exact, p.lo.len(), p.up.len());
            }
            return Err(());
        }
        let off = self.segs.len();
        if off + p.lo.len() + p.up.len() > u32::MAX as usize || self.xmin.len() >= u32::MAX as usize {
            return Err(());
        }
        for sg in p.lo.iter().chain(p.up.iter()) {
            self.segs.push(LeanSeg { x1: sg.x1, x2: sg.x2, qy1: sg.qy1, slope_q: sg.slope_q });
        }
        self.max_qy_abs = self.max_qy_abs.max(p.max_qy_abs);
        let id = self.xmin.len() as u32;
        self.xmin.push(p.xmin);
        self.xmax.push(p.xmax);
        self.off.push(off as u32);
        self.nlo.push(p.lo.len() as u8);
        self.nup.push(p.up.len() as u8);
        Ok(Some(id))
    }
}

/// The `ChainSeg` a lean segment was made from (`build_poly` made it by `ChainSeg::new` from integer end points).
#[inline]
fn chain_seg_of(sg: &LeanSeg, q: i64) -> ChainSeg {
    let q128 = q as i128;
    let qy2 = sg.qy1 + sg.slope_q * (sg.x2 - sg.x1) as i128;
    ChainSeg::new(sg.x1, (sg.qy1 / q128) as i64, sg.x2, (qy2 / q128) as i64, q)
}

/// A sum of `i128` terms that may pass the 128-bit range: kept in `small` while it fits, carried into `big`.
struct WideSum {
    small: i128,
    big: BigInt,
}

impl WideSum {
    fn new() -> Self {
        Self { small: 0, big: BigInt::zero() }
    }

    #[inline]
    fn add(&mut self, v: i128) {
        match self.small.checked_add(v) {
            Some(s) => self.small = s,
            None => {
                self.big = self.big.add_ref(&BigInt::from_i128(self.small));
                self.small = v;
            }
        }
    }

    /// add `a * b`
    #[inline]
    fn add_prod(&mut self, a: i128, b: i128) {
        match a.checked_mul(b) {
            Some(p) => self.add(p),
            None => self.big = self.big.add_ref(&BigInt::from_i128(a).mul_ref(&BigInt::from_i128(b))),
        }
    }

    fn into_big(self) -> BigInt {
        self.big.add_ref(&BigInt::from_i128(self.small))
    }
}

/// `sweep_chunk_i64` (`wide` false) or `sweep_chunk_i128` (`wide` true) on the lean store; the slopes are exact,
/// so there is no `eval_qy` fallback.  The sum is exact at any size (`WideSum`): at five levels of base 4 the total
/// 2*Q*area is about 2^131, past the 128 bits of `class_area_deduped`.
fn sweep_chunk_lean(
    store: &LeanStore,
    byx: &[u32],
    ev: &[i64],
    k0: usize,
    k1: usize,
    wide: bool,
    sc: &mut ClassScratch,
) -> WideSum {
    let x_first_end = ev[k0 + 1];
    let x_last_start = ev[k1 - 1];
    sc.cand.clear();
    for &id in byx {
        let i = id as usize;
        if store.xmin[i] > x_last_start {
            break;
        }
        if store.xmax[i] >= x_first_end {
            sc.cand.push(id);
        }
    }
    if sc.cand.is_empty() {
        return WideSum::new();
    }

    sc.act.clear();
    let mut next_cand = 0usize;
    let mut part = WideSum::new();

    for k in k0..k1 {
        let xa = ev[k];
        let xb = ev[k + 1];
        let dx = (xb - xa) as i128;

        // Swap-remove expired polygons
        let mut idx = 0;
        while idx < sc.act.len() {
            if sc.act[idx].xmax < xb {
                sc.act.swap_remove(idx);
            } else {
                idx += 1;
            }
        }
        // Admit newly starting polygons
        while next_cand < sc.cand.len() {
            let pid = sc.cand[next_cand];
            let i = pid as usize;
            if store.xmin[i] > xa {
                break;
            }
            next_cand += 1;
            if store.xmax[i] >= xb {
                let lo = store.lo(i);
                let up = store.up(i);
                let mut li = 0usize;
                while li + 1 < lo.len() && lo[li].x2 <= xa {
                    li += 1;
                }
                let mut ui = 0usize;
                while ui + 1 < up.len() && up[ui].x2 <= xa {
                    ui += 1;
                }
                sc.act.push(ActivePoly {
                    id: pid,
                    xmax: store.xmax[i],
                    lo_idx: li as u16,
                    up_idx: ui as u16,
                });
            }
        }

        sc.iv64_l.clear();
        sc.iv64_r.clear();
        sc.iv128_l.clear();
        sc.iv128_r.clear();
        for ap in &mut sc.act {
            let i = ap.id as usize;
            let lo = store.lo(i);
            let up = store.up(i);
            let mut li = ap.lo_idx as usize;
            while li + 1 < lo.len() && lo[li].x2 <= xa {
                li += 1;
            }
            ap.lo_idx = li as u16;
            let mut ui = ap.up_idx as usize;
            while ui + 1 < up.len() && up[ui].x2 <= xa {
                ui += 1;
            }
            ap.up_idx = ui as u16;

            let slo = &lo[li];
            let sup = &up[ui];
            let la = slo.qy1 + slo.slope_q * (xa - slo.x1) as i128;
            let lb = la + slo.slope_q * dx;
            let ua = sup.qy1 + sup.slope_q * (xa - sup.x1) as i128;
            let ub = ua + sup.slope_q * dx;
            if wide {
                if ua > la {
                    sc.iv128_l.push((la, ua));
                }
                if ub > lb {
                    sc.iv128_r.push((lb, ub));
                }
            } else {
                if ua > la {
                    sc.iv64_l.push((la as i64, ua as i64));
                }
                if ub > lb {
                    sc.iv64_r.push((lb as i64, ub as i64));
                }
            }
        }
        let (ls0, ls1) = if wide {
            (union_len_i128(&mut sc.iv128_l), union_len_i128(&mut sc.iv128_r))
        } else {
            (union_len_i64(&mut sc.iv64_l), union_len_i64(&mut sc.iv64_r))
        };
        part.add_prod(dx, ls0 + ls1);
    }
    part
}

/// `2 * Q * area` of the union of the store's polygons `ids` (distinct), as `class_area_deduped`.  Memory: the store,
/// the events, the merged edges during the crossing search, and per sweep thread its active set; the sweep runs
/// on as many of `nthreads` as fit `sweep_budget` bytes.
pub fn lean_class_area(
    store: &LeanStore,
    ids: &[u32],
    q: i64,
    nthreads: usize,
    sweep_budget: usize,
) -> Result<BigInt, EngineError> {
    lean_class_area_with(store, ids, q, nthreads, sweep_budget, 1 << 22)
}

/// `lean_class_area` with the size `buf_lim` of the event and edge buffers (small in the unit tests).
fn lean_class_area_with(
    store: &LeanStore,
    ids: &[u32],
    q: i64,
    nthreads: usize,
    sweep_budget: usize,
    buf_lim: usize,
) -> Result<BigInt, EngineError> {
    if ids.is_empty() {
        return Ok(BigInt::zero());
    }
    let log = std::env::var_os("E34_AREA_LOG").is_some();
    let t0 = std::time::Instant::now();
    // 1. Vertex x-events (sorted and deduplicated whenever the buffer fills)
    let mut ev: Vec<i64> = Vec::new();
    let mut ev_lim = buf_lim;
    for &id in ids {
        let i = id as usize;
        ev.push(store.xmin[i]);
        ev.push(store.xmax[i]);
        for sg in store.lo(i).iter().chain(store.up(i)) {
            ev.push(sg.x1);
            ev.push(sg.x2);
        }
        if ev.len() >= ev_lim {
            ev.sort_unstable();
            ev.dedup();
            ev_lim = ev_lim.max(2 * ev.len());
        }
    }
    // 2. Edges, merged in batches (merging collinear overlapping edges is a union of intervals per line, so the
    //    result does not depend on the batches), then the crossings
    let mut merged: Vec<FastEdge> = Vec::new();
    let mut batch: Vec<FastEdge> = Vec::new();
    let mut b_lim = buf_lim;
    let mut raw_count = 0usize;
    for &id in ids {
        let i = id as usize;
        for sg in store.lo(i).iter().chain(store.up(i)) {
            batch.push(FastEdge::from_seg(&chain_seg_of(sg, q)));
        }
        if batch.len() >= b_lim {
            raw_count += batch.len();
            merged.append(&mut batch);
            merged = merge_collinear_edges(std::mem::take(&mut merged));
            merged.shrink_to_fit();
            b_lim = b_lim.max(merged.len());
        }
    }
    raw_count += batch.len();
    merged.append(&mut batch);
    drop(batch);
    let mut edges = merge_collinear_edges(merged);
    edges.shrink_to_fit();
    edges.sort_unstable_by_key(|e| e.x1);
    let n_edges = edges.len();
    if log {
        let (mut mx, mut my, mut mp, mut mq) = (0i128, 0i128, 0i128, 0i128);
        for e in &edges {
            mx = mx.max((e.x1 as i128).abs()).max((e.x2 as i128).abs());
            my = my.max((e.y1 as i128).abs()).max((e.y2 as i128).abs());
            mp = mp.max((e.pe as i128).abs());
            mq = mq.max((e.qe as i128).abs());
        }
        let lg = |v: i128| (v.max(1) as f64).log2();
        eprintln!(
            "[area] ranges: |x| < 2^{:.1}, |y| < 2^{:.1}, |pe| < 2^{:.1}, |qe| < 2^{:.1}, Q = {q}, max |Qy| < 2^{:.1}; cross term |dx*qe| + |dy*pe| < 2^{:.1}, times pe < 2^{:.1} (i128 holds 2^127)",
            lg(mx), lg(my), lg(mp), lg(mq), lg(store.max_qy_abs),
            ((2 * mx) as f64 * mq as f64 + (2 * my) as f64 * mp as f64).log2(),
            ((2 * mx) as f64 * mq as f64 + (2 * my) as f64 * mp as f64).log2() + lg(mp)
        );
        if std::env::var_os("E34_AREA_STOP_AFTER_RANGES").is_some() {
            return Err(EngineError::ParseError("stopped after the range report (E34_AREA_STOP_AFTER_RANGES)".into()));
        }
    }
    let crossings = if edges.len() <= 512 {
        find_crossings_quadratic(&edges, nthreads)?
    } else {
        find_crossings_slab_sweep_capped(&edges, nthreads, sweep_budget)?
    };
    drop(edges);
    let n_cross = crossings.len();
    ev.extend(crossings);
    ev.sort_unstable();
    ev.dedup();
    ev.shrink_to_fit();
    if ev.len() < 2 {
        return Ok(BigInt::zero());
    }
    let num_slabs = ev.len() - 1;
    let mut byx: Vec<u32> = ids.to_vec();
    byx.sort_unstable_by_key(|&id| store.xmin[id as usize]);

    // 3. The largest active set (a polygon is active on the slabs from its xmin to its xmax), hence the threads
    let mut diff = vec![0i64; num_slabs + 1];
    for &id in &byx {
        let i = id as usize;
        diff[ev.partition_point(|&x| x < store.xmin[i])] += 1;
        diff[ev.partition_point(|&x| x < store.xmax[i])] -= 1;
    }
    let mut cur = 0i64;
    let mut act_max = 0i64;
    for d in &diff[..num_slabs] {
        cur += d;
        act_max = act_max.max(cur);
    }
    drop(diff);
    let wide = store.max_qy_abs > (i64::MAX / 4) as i128;
    let iv_bytes = if wide { 64 } else { 32 };
    let per_thread = act_max as usize * (std::mem::size_of::<ActivePoly>() + iv_bytes) + byx.len() * 4 + (1 << 20);
    let t = nthreads.max(1).min((sweep_budget / per_thread).max(1));
    if log {
        eprintln!(
            "[area] class: {} polygons ({:.0} MB store, {} intervals), {} raw edges merged to {}, {} crossings, {} slabs, largest active set {}, sweep on {} threads ({:.0} MB each); {:.1} s so far",
            ids.len(),
            store.bytes() as f64 / 1e6,
            if wide { "i128" } else { "i64" },
            raw_count,
            n_edges,
            n_cross,
            num_slabs,
            act_max,
            t,
            per_thread as f64 / 1e6,
            t0.elapsed().as_secs_f64()
        );
    }

    // 4. The sweep
    let total = if t <= 1 || num_slabs < 256 {
        let mut sc = ClassScratch::default();
        sweep_chunk_lean(store, &byx, &ev, 0, num_slabs, wide, &mut sc).into_big()
    } else {
        let ch = (num_slabs / (t * 8)).clamp(64, 2048);
        let nk = AtomicUsize::new(0);
        let mut parts: Vec<BigInt> = (0..t).map(|_| BigInt::zero()).collect();
        std::thread::scope(|s| {
            for slot in &mut parts {
                let nk_ref = &nk;
                let byx_ref = &byx;
                let ev_ref = &ev;
                s.spawn(move || {
                    let mut sc = ClassScratch::default();
                    let mut acc = BigInt::zero();
                    loop {
                        let k0 = nk_ref.fetch_add(ch, Ordering::Relaxed);
                        if k0 >= num_slabs {
                            break;
                        }
                        let k1 = (k0 + ch).min(num_slabs);
                        acc = acc.add_ref(&sweep_chunk_lean(store, byx_ref, ev_ref, k0, k1, wide, &mut sc).into_big());
                    }
                    *slot = acc;
                });
            }
        });
        parts.iter().fold(BigInt::zero(), |a, p| a.add_ref(p))
    };
    if log {
        eprintln!("[area] class: swept in {:.1} s in all", t0.elapsed().as_secs_f64());
    }
    Ok(total)
}

/// `compute_all_classes` on the lean store: classes with the same polygon set are evaluated once; parallel over
/// classes when there are many, inside each class otherwise.
pub fn lean_all_classes(
    store: &LeanStore,
    cov: &[Vec<u32>],
    q: i64,
    nthreads: usize,
    sweep_budget: usize,
) -> Result<Vec<BigInt>, EngineError> {
    let r = cov.len();
    let t = nthreads.max(1);
    let mut out = vec![BigInt::zero(); r];
    let mut job_map: std::collections::HashMap<&[u32], usize> = std::collections::HashMap::new();
    let mut unique_jobs: Vec<(&[u32], Vec<usize>)> = Vec::new();
    for (r_idx, ids) in cov.iter().enumerate() {
        if ids.is_empty() {
            continue;
        }
        if let Some(&jid) = job_map.get(ids.as_slice()) {
            unique_jobs[jid].1.push(r_idx);
        } else {
            job_map.insert(ids.as_slice(), unique_jobs.len());
            unique_jobs.push((ids.as_slice(), vec![r_idx]));
        }
    }
    let u = unique_jobs.len();
    if u == 0 {
        return Ok(out);
    }
    if t > 1 && u >= 2 * t {
        let nxt = AtomicUsize::new(0);
        let mut per_t: Vec<Result<Vec<(usize, BigInt)>, EngineError>> = (0..t).map(|_| Ok(Vec::new())).collect();
        std::thread::scope(|s| {
            for slot in &mut per_t {
                let nxt_ref = &nxt;
                let jobs_ref = &unique_jobs;
                s.spawn(move || {
                    let mut local = Vec::new();
                    loop {
                        let jid = nxt_ref.fetch_add(1, Ordering::Relaxed);
                        if jid >= u {
                            break;
                        }
                        match lean_class_area(store, jobs_ref[jid].0, q, 1, sweep_budget / t) {
                            Ok(v) => local.push((jid, v)),
                            Err(err) => {
                                *slot = Err(err);
                                return;
                            }
                        }
                    }
                    *slot = Ok(local);
                });
            }
        });
        for res in per_t {
            for (jid, area) in res? {
                for &r_idx in &unique_jobs[jid].1 {
                    out[r_idx] = area.clone();
                }
            }
        }
    } else {
        for (ids, owners) in &unique_jobs {
            let area = lean_class_area(store, ids, q, t, sweep_budget)?;
            for &r_idx in owners {
                out[r_idx] = area.clone();
            }
        }
    }
    Ok(out)
}

/// Fast byte-slice integer scanner (no UTF-8 / `scanf` overhead).
struct ByteScanner<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> ByteScanner<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    #[inline]
    fn skip_ws(&mut self) {
        while self.pos < self.buf.len() && self.buf[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    #[inline]
    fn next_i64(&mut self) -> Result<i64, EngineError> {
        self.skip_ws();
        if self.pos >= self.buf.len() {
            return Err(EngineError::ParseError("unexpected EOF".into()));
        }
        let mut neg = false;
        if self.buf[self.pos] == b'-' {
            neg = true;
            self.pos += 1;
        } else if self.buf[self.pos] == b'+' {
            self.pos += 1;
        }
        let start = self.pos;
        let mut val: i128 = 0;
        while self.pos < self.buf.len() {
            let b = self.buf[self.pos];
            if b.is_ascii_digit() {
                val = val * 10 + (b - b'0') as i128;
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err(EngineError::ParseError("expected integer".into()));
        }
        if neg {
            val = -val;
        }
        i64::try_from(val).map_err(|_| EngineError::ParseError(format!("i64 overflow: {val}")))
    }

    #[inline]
    fn next_usize(&mut self) -> Result<usize, EngineError> {
        let v = self.next_i64()?;
        if v < 0 {
            return Err(EngineError::ParseError(format!("negative count: {v}")));
        }
        Ok(v as usize)
    }
}

/// Drop-in `union_area2.cpp` stdio mode (`ENGINE_SPEC.md` §3).
pub fn run_engine_stdio(nthreads: usize) -> Result<(), EngineError> {
    let mut buf = Vec::new();
    io::stdin()
        .read_to_end(&mut buf)
        .map_err(|e| EngineError::ParseError(format!("stdin read failed: {e}")))?;
    let mut sc = ByteScanner::new(&buf);
    let p_count = sc.next_usize()?;
    let q = sc.next_i64()?;
    let mut polys = Vec::with_capacity(p_count);
    let mut verts = Vec::with_capacity(16);
    for _ in 0..p_count {
        let k = sc.next_usize()?;
        verts.clear();
        for _ in 0..k {
            let x = sc.next_i64()?;
            let y = sc.next_i64()?;
            verts.push((x, y));
        }
        polys.push(build_poly(&verts, q));
    }
    let r_count = sc.next_usize()?;
    let mut cov = Vec::with_capacity(r_count);
    for _ in 0..r_count {
        let c = sc.next_usize()?;
        let mut ids = Vec::with_capacity(c);
        for _ in 0..c {
            ids.push(sc.next_usize()?);
        }
        cov.push(ids);
    }

    let areas = compute_all_classes(&polys, &cov, q, nthreads)?;
    let stdout = io::stdout();
    let mut out = BufWriter::new(stdout.lock());
    for a in areas {
        writeln!(out, "{a}")
            .map_err(|e| EngineError::ParseError(format!("stdout write failed: {e}")))?;
    }
    out.flush()
        .map_err(|e| EngineError::ParseError(format!("stdout flush failed: {e}")))?;
    Ok(())
}

/// Exact `2 * Q * area` of a single convex polygon from its lower and upper chains.
pub fn poly_area_2q(p: &Poly, q: i64) -> i128 {
    let mut up_sum: i128 = 0;
    for seg in &p.up {
        let dx = (seg.x2 - seg.x1) as i128;
        let y1 = q as i128 * seg.y1 as i128;
        let y2 = q as i128 * seg.y2 as i128;
        up_sum += dx * (y1 + y2);
    }
    let mut lo_sum: i128 = 0;
    for seg in &p.lo {
        let dx = (seg.x2 - seg.x1) as i128;
        let y1 = q as i128 * seg.y1 as i128;
        let y2 = q as i128 * seg.y2 as i128;
        lo_sum += dx * (y1 + y2);
    }
    up_sum - lo_sum
}

/// Exact `2 * Q * area` overlap & layer decomposition accumulated across all classes of a group.
#[derive(Clone, Debug)]
pub struct OverlapStats {
    pub total_union: i128,
    pub depth_hist: Vec<i128>,
    pub fam_own: Vec<i128>,
    pub fam_excl: Vec<i128>,
    pub tag_sum_own: Vec<i128>,
    pub tag_solo: Vec<i128>,
    pub tag_seq_new: Vec<i128>,
    pub tag_excl: Vec<i128>,
}

impl OverlapStats {
    fn new(n_fams: usize, n_tags: usize) -> Self {
        Self {
            total_union: 0,
            depth_hist: Vec::new(),
            fam_own: vec![0; n_fams],
            fam_excl: vec![0; n_fams],
            tag_sum_own: vec![0; n_tags],
            tag_solo: vec![0; n_tags],
            tag_seq_new: vec![0; n_tags],
            tag_excl: vec![0; n_tags],
        }
    }

    fn merge(&mut self, other: &Self) {
        self.total_union += other.total_union;
        if self.depth_hist.len() < other.depth_hist.len() {
            self.depth_hist.resize(other.depth_hist.len(), 0);
        }
        for (a, &b) in self.depth_hist.iter_mut().zip(other.depth_hist.iter()) {
            *a += b;
        }
        for (a, &b) in self.fam_own.iter_mut().zip(other.fam_own.iter()) {
            *a += b;
        }
        for (a, &b) in self.fam_excl.iter_mut().zip(other.fam_excl.iter()) {
            *a += b;
        }
        for (a, &b) in self.tag_sum_own.iter_mut().zip(other.tag_sum_own.iter()) {
            *a += b;
        }
        for (a, &b) in self.tag_solo.iter_mut().zip(other.tag_solo.iter()) {
            *a += b;
        }
        for (a, &b) in self.tag_seq_new.iter_mut().zip(other.tag_seq_new.iter()) {
            *a += b;
        }
        for (a, &b) in self.tag_excl.iter_mut().zip(other.tag_excl.iter()) {
            *a += b;
        }
    }
}

#[derive(Clone, Copy)]
struct StripEdge {
    mid2: i128,
    ya: i128,
    yb: i128,
    delta: i8,
    fam: u32,
    tag: u32,
}

fn class_overlap_stats(
    polys: &[Poly],
    fam_to_poly: &[usize],
    fam_ids: &[u32],
    tag_of_fam: &[usize],
    n_tags: usize,
    q: i64,
    mult: i128,
    nthreads: usize,
    acc: &mut OverlapStats,
) -> Result<(), EngineError> {
    if fam_ids.is_empty() {
        return Ok(());
    }
    // 1. Collect unique polygon geometries for exact crossing abscissa computation
    let mut uniq_poly_ids: Vec<usize> = Vec::with_capacity(fam_ids.len());
    for &fid in fam_ids {
        let pid = fam_to_poly[fid as usize];
        let p = &polys[pid];
        if p.xmin < p.xmax && !p.lo.is_empty() && !p.up.is_empty() {
            uniq_poly_ids.push(pid);
        }
    }
    if uniq_poly_ids.is_empty() {
        return Ok(());
    }
    uniq_poly_ids.sort_unstable();
    uniq_poly_ids.dedup();

    let mut ev: Vec<i64> = Vec::with_capacity(uniq_poly_ids.len() * 6);
    let mut raw_edges: Vec<FastEdge> = Vec::with_capacity(uniq_poly_ids.len() * 6);
    let mut all_exact = true;
    for &pid in &uniq_poly_ids {
        let p = &polys[pid];
        all_exact &= p.all_exact;
        ev.push(p.xmin);
        ev.push(p.xmax);
        for seg in &p.lo {
            ev.push(seg.x1);
            ev.push(seg.x2);
            raw_edges.push(FastEdge::from_seg(seg));
        }
        for seg in &p.up {
            ev.push(seg.x1);
            ev.push(seg.x2);
            raw_edges.push(FastEdge::from_seg(seg));
        }
    }
    let mut edges = merge_collinear_edges(raw_edges);
    edges.sort_unstable_by_key(|e| e.x1);
    let crossings = if edges.len() <= 512 || !all_exact {
        find_crossings_quadratic(&edges, nthreads)?
    } else {
        find_crossings_slab_sweep(&edges, nthreads)?
    };
    ev.extend(crossings);
    ev.sort_unstable();
    ev.dedup();
    if ev.len() < 2 {
        return Ok(());
    }
    let num_slabs = ev.len() - 1;

    // 2. Active families sorted by xmin
    let mut fams_by_x: Vec<u32> = fam_ids
        .iter()
        .copied()
        .filter(|&fid| {
            let p = &polys[fam_to_poly[fid as usize]];
            p.xmin < p.xmax && !p.lo.is_empty() && !p.up.is_empty()
        })
        .collect();
    fams_by_x.sort_unstable_by_key(|&fid| polys[fam_to_poly[fid as usize]].xmin);

    let sweep_range = |k0: usize, k1: usize, out: &mut OverlapStats| -> Result<(), EngineError> {
        let x_first_end = ev[k0 + 1];
        let x_last_start = ev[k1 - 1];
        let mut cand: Vec<u32> = Vec::new();
        for &fid in &fams_by_x {
            let p = &polys[fam_to_poly[fid as usize]];
            if p.xmin > x_last_start {
                break;
            }
            if p.xmax >= x_first_end {
                cand.push(fid);
            }
        }
        if cand.is_empty() {
            return Ok(());
        }

        let mut act: Vec<ActivePoly> = Vec::new();
        let mut next_cand = 0usize;
        let mut strip_ev: Vec<StripEdge> = Vec::new();
        let mut tag_cnt = vec![0u32; n_tags];
        let mut tag_pos = vec![usize::MAX; n_tags];
        let mut active_tags: Vec<usize> = Vec::new();

        for k in k0..k1 {
            let xa = ev[k];
            let xb = ev[k + 1];
            let dx = (xb - xa) as i128;

            let mut idx = 0;
            while idx < act.len() {
                if act[idx].xmax < xb {
                    act.swap_remove(idx);
                } else {
                    idx += 1;
                }
            }
            while next_cand < cand.len() {
                let fid = cand[next_cand];
                let p = &polys[fam_to_poly[fid as usize]];
                if p.xmin > xa {
                    break;
                }
                next_cand += 1;
                if p.xmax >= xb {
                    let mut li = 0usize;
                    while li + 1 < p.lo.len() && p.lo[li].x2 <= xa {
                        li += 1;
                    }
                    let mut ui = 0usize;
                    while ui + 1 < p.up.len() && p.up[ui].x2 <= xa {
                        ui += 1;
                    }
                    act.push(ActivePoly {
                        id: fid,
                        xmax: p.xmax,
                        lo_idx: li as u16,
                        up_idx: ui as u16,
                    });
                }
            }

            strip_ev.clear();
            for ap in &mut act {
                let fid = ap.id as usize;
                let p = &polys[fam_to_poly[fid]];
                let mut li = ap.lo_idx as usize;
                while li + 1 < p.lo.len() && p.lo[li].x2 <= xa {
                    li += 1;
                }
                ap.lo_idx = li as u16;
                let mut ui = ap.up_idx as usize;
                while ui + 1 < p.up.len() && p.up[ui].x2 <= xa {
                    ui += 1;
                }
                ap.up_idx = ui as u16;

                let slo = &p.lo[li];
                let sup = &p.up[ui];
                let (la, lb) = if slo.exact_slope {
                    let a = slo.qy1 + slo.slope_q * (xa - slo.x1) as i128;
                    (a, a + slo.slope_q * dx)
                } else {
                    (slo.eval_qy(xa, q)?, slo.eval_qy(xb, q)?)
                };
                let (ua, ub) = if sup.exact_slope {
                    let a = sup.qy1 + sup.slope_q * (xa - sup.x1) as i128;
                    (a, a + sup.slope_q * dx)
                } else {
                    (sup.eval_qy(xa, q)?, sup.eval_qy(xb, q)?)
                };
                if ua == la && ub == lb {
                    continue;
                }
                let tg = tag_of_fam[fid] as u32;
                strip_ev.push(StripEdge {
                    mid2: la + lb,
                    ya: la,
                    yb: lb,
                    delta: 1,
                    fam: ap.id,
                    tag: tg,
                });
                strip_ev.push(StripEdge {
                    mid2: ua + ub,
                    ya: ua,
                    yb: ub,
                    delta: -1,
                    fam: ap.id,
                    tag: tg,
                });
            }
            if strip_ev.len() < 2 {
                continue;
            }
            strip_ev.sort_unstable_by(|a, b| {
                a.mid2
                    .cmp(&b.mid2)
                    .then(a.ya.cmp(&b.ya))
                    .then(a.delta.cmp(&b.delta))
            });

            let mut depth = 0usize;
            let mut fam_xor = 0usize;
            let mut distinct_tags = 0usize;
            let mut tag_xor = 0usize;
            active_tags.clear();

            for idx in 0..(strip_ev.len() - 1) {
                let e = strip_ev[idx];
                let f_id = e.fam as usize;
                let tg = e.tag as usize;
                if e.delta > 0 {
                    depth += 1;
                    fam_xor ^= f_id;
                    if tag_cnt[tg] == 0 {
                        tag_pos[tg] = active_tags.len();
                        active_tags.push(tg);
                        distinct_tags += 1;
                        tag_xor ^= tg;
                    }
                    tag_cnt[tg] += 1;
                } else {
                    depth -= 1;
                    fam_xor ^= f_id;
                    tag_cnt[tg] -= 1;
                    if tag_cnt[tg] == 0 {
                        let pos = tag_pos[tg];
                        let last = active_tags.pop().unwrap();
                        if pos < active_tags.len() {
                            active_tags[pos] = last;
                            tag_pos[last] = pos;
                        }
                        tag_pos[tg] = usize::MAX;
                        distinct_tags -= 1;
                        tag_xor ^= tg;
                    }
                }
                if depth == 0 {
                    continue;
                }
                let nxt_e = strip_ev[idx + 1];
                let dy_a = nxt_e.ya - e.ya;
                let dy_b = nxt_e.yb - e.yb;
                debug_assert!(dy_a >= 0 && dy_b >= 0);
                let area = dx * (dy_a + dy_b) * mult;
                if area == 0 {
                    continue;
                }
                out.total_union += area;
                if out.depth_hist.len() <= depth {
                    out.depth_hist.resize(depth + 1, 0);
                }
                out.depth_hist[depth] += area;
                if depth == 1 {
                    out.fam_excl[fam_xor] += area;
                }
                if distinct_tags == 1 {
                    out.tag_excl[tag_xor] += area;
                }
                let mut min_tg = usize::MAX;
                for &at in &active_tags {
                    out.tag_solo[at] += area;
                    if at < min_tg {
                        min_tg = at;
                    }
                }
                if min_tg != usize::MAX {
                    out.tag_seq_new[min_tg] += area;
                }
            }
            // Close final event so tag_cnt resets to zero
            let last_e = *strip_ev.last().unwrap();
            let last_tg = last_e.tag as usize;
            if last_e.delta < 0 && tag_cnt[last_tg] > 0 {
                tag_cnt[last_tg] -= 1;
                if tag_cnt[last_tg] == 0 {
                    let pos = tag_pos[last_tg];
                    let popped = active_tags.pop().unwrap();
                    if pos < active_tags.len() {
                        active_tags[pos] = popped;
                        tag_pos[popped] = pos;
                    }
                    tag_pos[last_tg] = usize::MAX;
                }
            }
            debug_assert!(active_tags.is_empty());
        }
        Ok(())
    };

    if nthreads <= 1 || num_slabs < 256 {
        sweep_range(0, num_slabs, acc)?;
        return Ok(());
    }

    let n_fams = acc.fam_own.len();
    let ch = (num_slabs / (nthreads * 8)).clamp(64, 2048);
    let nk = AtomicUsize::new(0);
    let mut parts: Vec<Result<OverlapStats, EngineError>> = (0..nthreads)
        .map(|_| Ok(OverlapStats::new(n_fams, n_tags)))
        .collect();
    std::thread::scope(|sc| {
        for slot in &mut parts {
            let nk_ref = &nk;
            let sr = &sweep_range;
            sc.spawn(move || {
                let mut local = OverlapStats::new(n_fams, n_tags);
                loop {
                    let k0 = nk_ref.fetch_add(ch, Ordering::Relaxed);
                    if k0 >= num_slabs {
                        break;
                    }
                    let k1 = (k0 + ch).min(num_slabs);
                    if let Err(err) = sr(k0, k1, &mut local) {
                        *slot = Err(err);
                        return;
                    }
                }
                *slot = Ok(local);
            });
        }
    });
    for p in parts {
        acc.merge(&p?);
    }
    Ok(())
}

/// Compute exact family-level, layer-level, and multiplicity overlap stats across all classes.
pub fn compute_overlap_stats(
    polys: &[Poly],
    fam_to_poly: &[usize],
    cov_fams: &[Vec<usize>],
    tag_of_fam: &[usize],
    n_tags: usize,
    q: i64,
    nthreads: usize,
) -> Result<OverlapStats, EngineError> {
    let n_fams = fam_to_poly.len();
    let mut total = OverlapStats::new(n_fams, n_tags);
    if cov_fams.is_empty() || n_fams == 0 {
        return Ok(total);
    }

    // Precompute exact 2*Q*area of each unique polygon
    let poly_areas: Vec<i128> = polys.iter().map(|p| poly_area_2q(p, q)).collect();

    // Deduplicate identical family-index classes while preserving multiplicity
    let mut job_map: std::collections::HashMap<Vec<u32>, usize> =
        std::collections::HashMap::with_capacity(cov_fams.len().min(4096));
    let mut unique_jobs: Vec<(Vec<u32>, i128)> = Vec::new();
    for fams in cov_fams {
        if fams.is_empty() {
            continue;
        }
        let mut key: Vec<u32> = fams.iter().map(|&f| f as u32).collect();
        key.sort_unstable();
        key.dedup();
        if let Some(&jid) = job_map.get(&key) {
            unique_jobs[jid].1 += 1;
        } else {
            let jid = unique_jobs.len();
            job_map.insert(key.clone(), jid);
            unique_jobs.push((key, 1));
        }
    }

    // Exact own area per family and per tag
    for (fams, mult) in &unique_jobs {
        for &fid in fams {
            let f = fid as usize;
            let pa = poly_areas[fam_to_poly[f]] * (*mult);
            total.fam_own[f] += pa;
            total.tag_sum_own[tag_of_fam[f]] += pa;
        }
    }

    let u = unique_jobs.len();
    let t = nthreads.max(1);
    if t == 1 || u < 2 * t {
        for (fams, mult) in &unique_jobs {
            class_overlap_stats(
                polys,
                fam_to_poly,
                fams,
                tag_of_fam,
                n_tags,
                q,
                *mult,
                t,
                &mut total,
            )?;
        }
    } else {
        let nxt = AtomicUsize::new(0);
        let mut per_t: Vec<Result<OverlapStats, EngineError>> = (0..t)
            .map(|_| Ok(OverlapStats::new(n_fams, n_tags)))
            .collect();
        std::thread::scope(|sc| {
            for slot in &mut per_t {
                let nxt_ref = &nxt;
                let jobs_ref = &unique_jobs;
                sc.spawn(move || {
                    let mut local = OverlapStats::new(n_fams, n_tags);
                    loop {
                        let jid = nxt_ref.fetch_add(1, Ordering::Relaxed);
                        if jid >= u {
                            break;
                        }
                        if let Err(err) = class_overlap_stats(
                            polys,
                            fam_to_poly,
                            &jobs_ref[jid].0,
                            tag_of_fam,
                            n_tags,
                            q,
                            jobs_ref[jid].1,
                            1,
                            &mut local,
                        ) {
                            *slot = Err(err);
                            return;
                        }
                    }
                    *slot = Ok(local);
                });
            }
        });
        for res in per_t {
            total.merge(&res?);
        }
    }
    Ok(total)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_slab_vs_quadratic_crossings_random() {
        let mut state: u64 = 0xdead_beef_cafe_babe;
        let mut rng = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 32) as i64
        };
        // Slopes in { -2, -1, 0, 1, 2 } -> all crossings lie on grid when scaled by SC = 12, Q = 1
        let sc_mult = 12i64;
        let q = 1i64;
        let mut polys = Vec::new();
        for _ in 0..250 {
            let x0 = (rng().rem_euclid(40) - 20) * sc_mult;
            let y0 = (rng().rem_euclid(40) - 20) * sc_mult;
            let w = (rng().rem_euclid(12) + 1) * sc_mult;
            let h = (rng().rem_euclid(12) + 1) * sc_mult;
            let s1 = rng().rem_euclid(5) - 2;
            let verts = vec![
                (x0, y0),
                (x0 + w, y0 + s1 * w),
                (x0 + w, y0 + s1 * w + h),
                (x0, y0 + h),
            ];
            polys.push(build_poly(&verts, q));
        }
        let mut raw = Vec::new();
        let mut ev_base = Vec::new();
        for p in &polys {
            ev_base.push(p.xmin);
            ev_base.push(p.xmax);
            for s in p.lo.iter().chain(p.up.iter()) {
                ev_base.push(s.x1);
                ev_base.push(s.x2);
                raw.push(FastEdge::from_seg(s));
            }
        }
        let mut edges = merge_collinear_edges(raw);
        edges.sort_unstable_by_key(|e| e.x1);

        let mut ev1 = ev_base.clone();
        ev1.extend(find_crossings_quadratic(&edges, 1).unwrap());
        ev1.sort_unstable();
        ev1.dedup();

        let mut ev2 = ev_base;
        ev2.extend(find_crossings_slab_sweep(&edges, 2).unwrap());
        ev2.sort_unstable();
        ev2.dedup();

        assert_eq!(ev1, ev2, "slab inversion sweep must match quadratic crossing set exactly");

        let ids: Vec<usize> = (0..polys.len()).collect();
        let a1 = class_area(&polys, &ids, q, 1, None).unwrap();
        let a2 = class_area(&polys, &ids, q, 4, None).unwrap();
        assert_eq!(a1, a2);
        assert!(a1 > 0);
    }

    /// The lean store's union against `class_area`: crossings, both sweeps (i64 and i128 intervals), one and four
    /// threads, a budget that caps the threads to one, and batches small enough that the edges are merged in many
    /// steps and the events deduplicated on the way.
    #[test]
    fn test_lean_union_matches_class_area() {
        let mut state: u64 = 0x0123_4567_89ab_cdef;
        let mut rng = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 32) as i64
        };
        let sc_mult = 12i64;
        let q = 1i64;
        for &count in &[3usize, 40, 250, 400] {
            let mut vs = Vec::new();
            for _ in 0..count {
                let x0 = (rng().rem_euclid(40) - 20) * sc_mult;
                let y0 = (rng().rem_euclid(40) - 20) * sc_mult;
                let w = (rng().rem_euclid(12) + 1) * sc_mult;
                let h = (rng().rem_euclid(12) + 1) * sc_mult;
                let s1 = rng().rem_euclid(5) - 2;
                vs.push(vec![(x0, y0), (x0 + w, y0 + s1 * w), (x0 + w, y0 + s1 * w + h), (x0, y0 + h)]);
            }
            let polys: Vec<Poly> = vs.iter().map(|v| build_poly(v, q)).collect();
            let ids: Vec<usize> = (0..polys.len()).collect();
            let want = class_area(&polys, &ids, q, 1, None).unwrap();
            let mut store = LeanStore::default();
            let mut lids = Vec::new();
            for v in &vs {
                if let Some(id) = store.push(v, q).unwrap() {
                    lids.push(id);
                }
            }
            for &(t, budget, lim) in &[(1usize, usize::MAX, 1usize << 22), (4, usize::MAX, 1 << 22), (4, 1, 7), (4, usize::MAX, 50)] {
                assert_eq!(lean_class_area_with(&store, &lids, q, t, budget, lim).unwrap(), BigInt::from_i128(want), "{count} polygons, {t} threads");
            }
            let narrow = store.max_qy_abs;
            store.max_qy_abs = i128::MAX / 2; // the i128 intervals
            assert_eq!(lean_class_area_with(&store, &lids, q, 4, usize::MAX, 13).unwrap(), BigInt::from_i128(want), "{count} polygons, wide");
            store.max_qy_abs = narrow;
        }
    }

    /// 2*Q*area past 2^127: the stdio engine's sweep refuses it (it used to wrap), the lean sweep sums it exactly.
    #[test]
    fn test_area_beyond_128_bits() {
        let side = 1i64 << 61;
        let q = 1i64 << 10;
        let sq = vec![(0, 0), (side, 0), (side, side), (0, side)];
        let polys = vec![build_poly(&sq, q)];
        assert!(matches!(class_area(&polys, &[0], q, 1, None), Err(EngineError::AreaOverflow)));
        let mut store = LeanStore::default();
        let id = store.push(&sq, q).unwrap().unwrap();
        let want = BigInt::from_i128(2 * (q as i128)).mul_ref(&BigInt::from_i128(side as i128)).mul_ref(&BigInt::from_i128(side as i128));
        assert_eq!(lean_class_area(&store, &[id], q, 1, usize::MAX).unwrap(), want);
    }
}
