//! Stage K — Exact polygon, overlap, multiplicity, and level-by-level new-area inspector
//! (`e34cells inspect`).
//!
//! For any lane design (built-in, file, `--lanes`, or `--digit`), computes without floating-point
//! approximation:
//! 1. Exact multiplicity spectrum (`depth = 1, 2, 3, ...`) with algebraic conservation checks:
//!      `sum_d area(depth = d) == c`  and  `sum_d d * area(depth = d) == sum_f own_area(f)`.
//! 2. Exact layer-by-layer decomposition (`--by level | shape | region | block-pair` or `--all-views`):
//!    for each layer `L_k`, prints exact `own` (sum of family areas), `solo_union` (exact union of
//!    `L_k` alone), `internal_ovl = own - solo_union`, `seq_new` (exact new area added on top of
//!    earlier layers `L_0..L_{k-1}`), `ovl_prev = solo_union - seq_new`, and `exclusive` (exact area
//!    covered ONLY by `L_k` and no other layer).
//! 3. Per-family exact geometry table: `s -> t (b)`, `shape` (`3-gon tri` / `4-gon quad` / ...),
//!    `intra` vs `cross`, matrix `M`, `|det M|`, `own`, `unique` (`depth == 1`), `overlap`, `% wasted`,
//!    and optional exact rational polygon vertices (`--show-verts`).

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::area_engine::{build_poly, compute_overlap_stats, EngineError, Poly};
use crate::base_fmt::{format_constant, BaseSpec};
use crate::bigint::{gcd_i128, BigInt, BigRat, BigUint};
use crate::lattice::{ev, lat_intersect, matrix_subgroup, Design, Rat128, ScaledFamily, Segment};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GroupBy {
    Level,
    BlockPair,
    Shape,
    Region,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FamilySort {
    Waste,
    Own,
    Unique,
    Det,
}

#[derive(Clone, Debug)]
pub struct InspectOptions {
    pub group_by: GroupBy,
    pub all_views: bool,
    pub top_families: usize,
    pub all_families: bool,
    pub sort_by: FamilySort,
    pub show_verts: bool,
    pub bases: Option<Vec<BaseSpec>>,
    pub digits: usize,
    pub threads: usize,
}

fn block_parity_char(d: &Design, beta: usize) -> char {
    let bl = &d.blocks[beta];
    if bl.is_empty() {
        return 'M';
    }
    let lane_p = |&(a, b, c): &(i64, i64, i64)| -> i64 {
        if (a & 1) == 0 && (c & 1) == 0 {
            b.rem_euclid(2)
        } else {
            -1
        }
    };
    let p0 = lane_p(&bl[0]);
    if p0 < 0 || !bl.iter().all(|l| lane_p(l) == p0) {
        'M'
    } else if p0 == 0 {
        'E'
    } else {
        'O'
    }
}

fn block_max_step(d: &Design, beta: usize) -> i64 {
    d.blocks[beta]
        .iter()
        .map(|&(_, _, c)| c.abs())
        .max()
        .unwrap_or(0)
}

fn poly_shape_name(k: usize) -> &'static str {
    match k {
        3 => "tri(3)",
        4 => "quad(4)",
        5 => "pent(5)",
        6 => "hex(6)",
        _ => "poly",
    }
}

fn fmt_rat_short(r: &BigRat) -> String {
    let s = r.to_string();
    if s.len() <= 20 {
        s
    } else {
        format!("{}..{}", &s[..9], &s[s.len() - 9..])
    }
}

fn fmt_rat128(r: Rat128) -> String {
    if r.d == 1 {
        format!("{}", r.n)
    } else {
        format!("{}/{}", r.n, r.d)
    }
}

struct GroupGeom {
    key: i8,
    lat: (i128, i128, i128),
    num_classes: usize,
    fam_indices: Vec<usize>,
    polys: Vec<Poly>,
    fam_to_poly: Vec<usize>,
    cov_fams: Vec<Vec<usize>>,
    q_i64: i64,
    scale_den: BigUint, // 2 * Q * (Dv * SC)^2 * (a * c) * (N * L)^2
}

fn prepare_groups(
    design: &Design,
    scaled: &[ScaledFamily],
    tstar: i128,
) -> Result<Vec<GroupGeom>, String> {
    if scaled.is_empty() {
        return Ok(Vec::new());
    }
    let all_fixed_parity = scaled.iter().all(|g| g.grp.is_some());
    let mut raw_groups: Vec<(i8, Vec<usize>)> = Vec::new();
    if all_fixed_parity {
        let mut g0 = Vec::new();
        let mut g1 = Vec::new();
        for (idx, g) in scaled.iter().enumerate() {
            if g.grp == Some(0) {
                g0.push(idx);
            } else {
                g1.push(idx);
            }
        }
        if !g0.is_empty() {
            raw_groups.push((0, g0));
        }
        if !g1.is_empty() {
            raw_groups.push((1, g1));
        }
    } else {
        raw_groups.push((0, (0..scaled.len()).collect()));
    }

    let nl = BigUint::from_u128((design.n_lanes * design.step_l) as u128);
    let nl2 = nl.mul_ref(&nl);
    let mut out = Vec::with_capacity(raw_groups.len());

    for (key, fam_indices) in raw_groups {
        let mut lt = scaled[fam_indices[0]].lat;
        for &fi in &fam_indices[1..] {
            lt = lat_intersect(lt, scaled[fi].lat);
        }
        let (a, b_lat, c) = lt;
        let ac = (a * c) as usize;

        // Deduplicate unique rational polygons (kept separate from family indices!)
        let mut poly_intern: HashMap<&[(Rat128, Rat128)], usize> =
            HashMap::with_capacity(fam_indices.len());
        let mut uniq_rat_polys: Vec<&[(Rat128, Rat128)]> = Vec::new();
        let mut fam_to_poly: Vec<usize> = Vec::with_capacity(fam_indices.len());
        for &fi in &fam_indices {
            let pslice = scaled[fi].poly.as_slice();
            let pid = match poly_intern.get(pslice) {
                Some(&id) => id,
                None => {
                    let id = uniq_rat_polys.len();
                    poly_intern.insert(pslice, id);
                    uniq_rat_polys.push(pslice);
                    id
                }
            };
            fam_to_poly.push(pid);
        }

        // Family-level residue class lists (local family idx 0..fam_indices.len())
        let cov_fams: Vec<Vec<usize>> = if ac == 1 {
            vec![(0..fam_indices.len()).collect()]
        } else {
            let mut cov: Vec<Vec<usize>> = vec![Vec::new(); ac];
            let mut stamp = vec![0u32; ac];
            let mut cur_stamp = 0u32;
            let mut sub_cache: HashMap<[[i128; 2]; 2], Vec<(i128, i128)>> = HashMap::new();
            for (local_idx, &fi) in fam_indices.iter().enumerate() {
                let g = &scaled[fi];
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
                    cov[(x0 * c + y0) as usize].push(local_idx);
                }
            }
            cov.into_iter().filter(|v| !v.is_empty()).collect()
        };
        let num_classes = cov_fams.len();

        let mut dv = BigUint::one();
        for poly in &uniq_rat_polys {
            for &(x, y) in *poly {
                dv = BigUint::lcm(&dv, &BigUint::from_u128(x.d as u128));
                dv = BigUint::lcm(&dv, &BigUint::from_u128(y.d as u128));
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
                pts.push((x.n * (dv_i128 / x.d), y.n * (dv_i128 / y.d)));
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
                    .ok_or_else(|| format!("scaled x overflowed i64"))?;
                let sy = iy
                    .checked_mul(sc_i128)
                    .and_then(|v| i64::try_from(v).ok())
                    .ok_or_else(|| format!("scaled y overflowed i64"))?;
                vbuf.push((sx, sy));
            }
            polys.push(build_poly(&vbuf, q_i64));
        }

        let dv_sc = dv.mul_ref(&sc_big);
        let scale_den = BigUint::from_u64(2)
            .mul_ref(&q_big)
            .mul_ref(&dv_sc.mul_ref(&dv_sc))
            .mul_ref(&BigUint::from_u128((a * c) as u128))
            .mul_ref(&nl2);

        out.push(GroupGeom {
            key,
            lat: lt,
            num_classes,
            fam_indices,
            polys,
            fam_to_poly,
            cov_fams,
            q_i64,
            scale_den,
        });
    }
    Ok(out)
}

fn layer_key_for_family(
    by: GroupBy,
    grp_key: i8,
    all_fixed_parity: bool,
    f: &ScaledFamily,
    segs: &[Segment],
    block_p: &[char],
    block_step: &[i64],
) -> (i8, String, (i8, usize, usize, i64, i128)) {
    let sb = segs[f.s_seg].beta;
    let tb = segs[f.t_seg].beta;
    let intra = sb == tb;
    let ps = block_p[sb];
    let pt = block_p[tb];
    let g_label = if !all_fixed_parity {
        "all"
    } else if grp_key == 0 {
        "even(g0)"
    } else {
        "odd(g1)"
    };
    let region_ord = match (ps, pt) {
        ('E', 'E') => 0,
        ('E', 'O') => 1,
        ('O', 'E') => 2,
        ('O', 'O') => 3,
        _ => 4,
    };
    let intra_ord = if intra { 0 } else { 1 };
    let max_step = block_step[sb].max(block_step[tb]);
    let det_abs = f.det.abs();

    match by {
        GroupBy::Level => {
            let kind = if intra { "intra(tri)" } else { "cross(rect)" };
            let label = format!(
                "{g_label} {ps}->{pt} {kind:<11} step={max_step:<3} |det|={det_abs}"
            );
            (grp_key, label, (grp_key, region_ord, intra_ord, max_step, det_abs))
        }
        GroupBy::BlockPair => {
            let kind = if intra { "intra" } else { "cross" };
            let label = format!("{g_label} B{sb}({ps})->B{tb}({pt}) [{kind}]");
            (grp_key, label, (grp_key, sb, tb, 0, 0))
        }
        GroupBy::Shape => {
            let kind = if intra { "intra" } else { "cross" };
            let sh = poly_shape_name(f.poly.len());
            let label = format!("{g_label} {kind:<5} {sh}");
            (grp_key, label, (grp_key, intra_ord, f.poly.len(), 0, 0))
        }
        GroupBy::Region => {
            let kind = if intra { "intra" } else { "cross" };
            let label = format!("{g_label} {ps}->{pt} {kind}");
            (grp_key, label, (grp_key, region_ord, intra_ord, 0, 0))
        }
    }
}

struct LayerRow {
    label: String,
    n_fams: usize,
    own: BigRat,
    solo: BigRat,
    seq_new: BigRat,
    excl: BigRat,
}

fn compute_view(
    by: GroupBy,
    geoms: &[GroupGeom],
    scaled: &[ScaledFamily],
    segs: &[Segment],
    block_p: &[char],
    block_step: &[i64],
    all_fixed_parity: bool,
    nthreads: usize,
) -> Result<(BigRat, BigRat, BTreeMap<usize, BigRat>, Vec<LayerRow>, Vec<(usize, BigRat, BigRat)>), String> {
    let mut total_union = BigRat::zero();
    let mut total_own = BigRat::zero();
    let mut depth_totals: BTreeMap<usize, BigRat> = BTreeMap::new();
    let mut layer_rows: Vec<LayerRow> = Vec::new();
    let mut fam_results: Vec<(usize, BigRat, BigRat)> = Vec::new();

    for gm in geoms {
        // Assign ordered layer IDs inside this group
        let mut key_to_order: BTreeMap<(i8, usize, usize, i64, i128), (String, usize)> =
            BTreeMap::new();
        let mut fam_sort_keys = Vec::with_capacity(gm.fam_indices.len());
        for &fi in &gm.fam_indices {
            let (_, lbl, ord) = layer_key_for_family(
                by,
                gm.key,
                all_fixed_parity,
                &scaled[fi],
                segs,
                block_p,
                block_step,
            );
            key_to_order.entry(ord).or_insert((lbl, 0));
            fam_sort_keys.push(ord);
        }
        let mut tag_labels: Vec<String> = Vec::with_capacity(key_to_order.len());
        let mut tag_fams: Vec<usize> = vec![0; key_to_order.len()];
        for (tid, (_, entry)) in key_to_order.iter_mut().enumerate() {
            entry.1 = tid;
            tag_labels.push(entry.0.clone());
        }
        let mut tag_of_fam: Vec<usize> = Vec::with_capacity(gm.fam_indices.len());
        for ord in &fam_sort_keys {
            let tid = key_to_order[ord].1;
            tag_of_fam.push(tid);
            tag_fams[tid] += 1;
        }

        let stats = compute_overlap_stats(
            &gm.polys,
            &gm.fam_to_poly,
            &gm.cov_fams,
            &tag_of_fam,
            tag_labels.len(),
            gm.q_i64,
            nthreads,
        )
        .map_err(|e: EngineError| e.message())?;

        let to_rat = |v: i128| BigRat::new(BigInt::from_i128(v), gm.scale_den.clone());

        let g_union = to_rat(stats.total_union);
        total_union = total_union.add_ref(&g_union);

        let mut check_depth_sum = BigRat::zero();
        let mut check_weighted_sum = BigRat::zero();
        for (d, &val) in stats.depth_hist.iter().enumerate() {
            if d == 0 || val == 0 {
                continue;
            }
            let r = to_rat(val);
            check_depth_sum = check_depth_sum.add_ref(&r);
            check_weighted_sum = check_weighted_sum
                .add_ref(&r.mul_ref(&BigRat::from_i128(d as i128, 1)));
            let e = depth_totals.entry(d).or_insert_with(BigRat::zero);
            *e = e.add_ref(&r);
        }

        let mut g_own = BigRat::zero();
        for (local_i, &fi) in gm.fam_indices.iter().enumerate() {
            let own_r = to_rat(stats.fam_own[local_i]);
            let excl_r = to_rat(stats.fam_excl[local_i]);
            g_own = g_own.add_ref(&own_r);
            fam_results.push((fi, own_r, excl_r));
        }
        total_own = total_own.add_ref(&g_own);

        let mut check_seq_sum = BigRat::zero();
        for tid in 0..tag_labels.len() {
            let own_r = to_rat(stats.tag_sum_own[tid]);
            let solo_r = to_rat(stats.tag_solo[tid]);
            let seq_r = to_rat(stats.tag_seq_new[tid]);
            let excl_r = to_rat(stats.tag_excl[tid]);
            check_seq_sum = check_seq_sum.add_ref(&seq_r);
            layer_rows.push(LayerRow {
                label: tag_labels[tid].clone(),
                n_fams: tag_fams[tid],
                own: own_r,
                solo: solo_r,
                seq_new: seq_r,
                excl: excl_r,
            });
        }

        // Exact algebraic conservation assertions
        if check_depth_sum != g_union {
            return Err(format!(
                "internal check failed: sum(depth_k)={check_depth_sum} != union={g_union}"
            ));
        }
        if check_weighted_sum != g_own {
            return Err(format!(
                "internal check failed: sum(k*depth_k)={check_weighted_sum} != sum(own)={g_own}"
            ));
        }
        if check_seq_sum != g_union {
            return Err(format!(
                "internal check failed: sum(seq_new)={check_seq_sum} != union={g_union}"
            ));
        }
    }

    Ok((total_union, total_own, depth_totals, layer_rows, fam_results))
}

fn print_layer_table(title: &str, rows: &[LayerRow]) {
    println!("\n--- {title} ---");
    println!(
        "{:<44} {:>5} {:>10} {:>10} {:>10} {:>10} {:>10} {:>7}  {}",
        "layer", "fams", "own_runs", "solo_area", "seq_new", "ovl_prev", "exclusive", "waste%", "seq_new (exact)"
    );
    for r in rows {
        let ovl_prev = r.solo.sub_ref(&r.seq_new);
        let own_f = r.own.to_f64();
        let new_f = r.seq_new.to_f64();
        let waste_pct = if own_f > 0.0 {
            100.0 * (1.0 - new_f / own_f)
        } else {
            0.0
        };
        println!(
            "{:<44} {:>5} {:>10.6} {:>10.6} {:>10.6} {:>10.6} {:>10.6} {:>6.1}%  {}",
            r.label,
            r.n_fams,
            own_f,
            r.solo.to_f64(),
            new_f,
            ovl_prev.to_f64(),
            r.excl.to_f64(),
            waste_pct,
            fmt_rat_short(&r.seq_new),
        );
    }
}

pub fn run_inspect(design: &Design, tstar: i128, opts: &InspectOptions) -> Result<(), String> {
    let t0 = std::time::Instant::now();
    let (segs, wt) = design.segments()?;
    let scaled = design.scaled_direct(&segs, wt, opts.threads);
    let all_fixed_parity = scaled.iter().all(|g| g.grp.is_some());
    let block_p: Vec<char> = (0..design.blocks.len())
        .map(|b| block_parity_char(design, b))
        .collect();
    let block_step: Vec<i64> = (0..design.blocks.len())
        .map(|b| block_max_step(design, b))
        .collect();

    let geoms = prepare_groups(design, &scaled, tstar)?;
    let primary_by = opts.group_by;
    let (total_union, total_own, depth_totals, primary_rows, mut fam_results) = compute_view(
        primary_by,
        &geoms,
        &scaled,
        &segs,
        &block_p,
        &block_step,
        all_fixed_parity,
        opts.threads,
    )?;

    let waste_total = total_own.sub_ref(&total_union);
    let half = BigRat::from_i128(1, 2);
    let collapsed_1d = half.sub_ref(&total_own);
    println!(
        "=== INSPECT: {}{} ({} lanes, {} blocks, {} segments, {} 2D families) ===",
        design.name,
        if design.odd { " [odd]" } else { " [#34]" },
        design.n_lanes,
        design.blocks.len(),
        segs.len(),
        scaled.len()
    );
    println!(
        "  Constant (union)   : {}",
        format_constant(&total_union, opts.bases.as_deref(), opts.digits)
    );
    println!(
        "  Total 2D runs (own): {}   | collapsed 1D (det=0): {} ({:.2}% of 1/2)",
        format_constant(&total_own, opts.bases.as_deref(), opts.digits),
        format_constant(&collapsed_1d, opts.bases.as_deref(), opts.digits),
        200.0 * collapsed_1d.to_f64()
    );
    println!(
        "  2D overlap waste   : {} ({:.2}% of 2D runs, {:.2}% of 1/2)",
        format_constant(&waste_total, opts.bases.as_deref(), opts.digits),
        if total_own.to_f64() > 0.0 {
            100.0 * waste_total.to_f64() / total_own.to_f64()
        } else {
            0.0
        },
        200.0 * waste_total.to_f64()
    );
    println!(
        "  Conservation checks: sum(depth_k) == c [OK], sum(k*depth_k) == sum(own) [OK], sum(seq_new) == c [OK]"
    );
    for gm in &geoms {
        println!(
            "  Group {}: {} families, lattice {}Zx{}Z (b={}), {} non-empty classes",
            gm.key, gm.fam_indices.len(), gm.lat.0, gm.lat.2, gm.lat.1, gm.num_classes
        );
    }

    // Table 1: Multiplicity spectrum
    println!("\n--- Multiplicity spectrum (exact 2D coverage depth) ---");
    println!(
        "{:>6} {:>12} {:>10} {:>10}  {}",
        "depth", "area (dec)", "% of union", "% of runs", "exact rational"
    );
    let u_f = total_union.to_f64();
    let o_f = total_own.to_f64();
    for (d, r) in &depth_totals {
        let rf = r.to_f64();
        println!(
            "{:>6} {:>12.6} {:>9.2}% {:>9.2}%  {}",
            d,
            rf,
            if u_f > 0.0 { 100.0 * rf / u_f } else { 0.0 },
            if o_f > 0.0 { 100.0 * (*d as f64) * rf / o_f } else { 0.0 },
            fmt_rat_short(r)
        );
    }

    // Table 2+: Layer breakdown(s)
    let title_of = |by: GroupBy| match by {
        GroupBy::Level => "Layer breakdown BY LEVEL (group, region, intra/cross, step, |det M|)",
        GroupBy::BlockPair => "Layer breakdown BY BLOCK-PAIR (block_s -> block_t)",
        GroupBy::Shape => "Layer breakdown BY POLYGON SHAPE (intra vs cross, vertex count)",
        GroupBy::Region => "Layer breakdown BY REGION (E->E, E->O, O->O, intra vs cross)",
    };
    print_layer_table(title_of(primary_by), &primary_rows);

    if opts.all_views {
        for &extra in &[GroupBy::Shape, GroupBy::Region, GroupBy::Level, GroupBy::BlockPair] {
            if extra == primary_by {
                continue;
            }
            let (_, _, _, rows, _) = compute_view(
                extra,
                &geoms,
                &scaled,
                &segs,
                &block_p,
                &block_step,
                all_fixed_parity,
                opts.threads,
            )?;
            print_layer_table(title_of(extra), &rows);
        }
    }

    // Individual family table
    fam_results.sort_by(|a, b| {
        let fa = &scaled[a.0];
        let fb = &scaled[b.0];
        match opts.sort_by {
            FamilySort::Waste => {
                let wa = a.1.sub_ref(&a.2);
                let wb = b.1.sub_ref(&b.2);
                wb.cmp(&wa).then(b.1.cmp(&a.1))
            }
            FamilySort::Own => b.1.cmp(&a.1),
            FamilySort::Unique => b.2.cmp(&a.2).then(b.1.cmp(&a.1)),
            FamilySort::Det => fb.det.abs().cmp(&fa.det.abs()).then(b.1.cmp(&a.1)),
        }
    });

    let show_cnt = if opts.all_families {
        fam_results.len()
    } else {
        opts.top_families.min(fam_results.len())
    };
    if show_cnt > 0 {
        println!(
            "\n--- Individual families (showing {show_cnt} of {}, sorted by {:?}) ---",
            fam_results.len(),
            opts.sort_by
        );
        println!(
            "{:<22} {:>1} {:<13} {:>5} {:>10} {:>10} {:>10} {:>7}  {}",
            "s -> t (b)", "g", "shape/kind", "|det|", "own_area", "unique", "overlap", "waste%", "unique (exact)"
        );
        for (fi, own_r, uniq_r) in fam_results.iter().take(show_cnt) {
            let f = &scaled[*fi];
            let s_seg = &segs[f.s_seg];
            let t_seg = &segs[f.t_seg];
            let ovl_r = own_r.sub_ref(uniq_r);
            let own_f = own_r.to_f64();
            let ovl_f = ovl_r.to_f64();
            let wp = if own_f > 0.0 {
                100.0 * ovl_f / own_f
            } else {
                0.0
            };
            let kind = if s_seg.beta == t_seg.beta { "intra" } else { "cross" };
            let sh = poly_shape_name(f.poly.len());
            let pair_str = format!("{}->{}({})", s_seg.name, t_seg.name, f.borrow);
            let g_ch = match f.grp {
                Some(0) => "0",
                Some(1) => "1",
                _ => "x",
            };
            println!(
                "{:<22} {:>1} {:<13} {:>5} {:>10.6} {:>10.6} {:>10.6} {:>6.1}%  {}",
                pair_str,
                g_ch,
                format!("{sh}/{kind}"),
                f.det.abs(),
                own_f,
                uniq_r.to_f64(),
                ovl_f,
                wp,
                fmt_rat_short(uniq_r)
            );
            if opts.show_verts {
                let vs: Vec<String> = f
                    .poly
                    .iter()
                    .map(|&(x, y)| format!("({},{})", fmt_rat128(x), fmt_rat128(y)))
                    .collect();
                println!(
                    "    M=[[{},{}],[{},{}]] verts=[{}]",
                    f.m[0][0],
                    f.m[0][1],
                    f.m[1][0],
                    f.m[1][1],
                    vs.join(", ")
                );
            }
        }
    }

    println!("\n(inspect completed in {:.3}s)", t0.elapsed().as_secs_f64());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::designs::{builtin_blocks, class_design_mod3};

    #[test]
    fn test_inspect_conservation_best1_and_4717() {
        for (nm, want_s) in [("best1", "503/1440"), ("4717", "4717/13824")] {
            let bl = builtin_blocks(nm).unwrap();
            let d = class_design_mod3(&bl, 1, false, nm).unwrap();
            let (segs, wt) = d.segments().unwrap();
            let scaled = d.scaled_direct(&segs, wt, 2);
            let all_fp = scaled.iter().all(|g| g.grp.is_some());
            let bp: Vec<char> = (0..d.blocks.len()).map(|b| block_parity_char(&d, b)).collect();
            let bs: Vec<i64> = (0..d.blocks.len()).map(|b| block_max_step(&d, b)).collect();
            let geoms = prepare_groups(&d, &scaled, 0).unwrap();
            let (union_r, _own_r, _depths, _rows, _fams) =
                compute_view(GroupBy::Level, &geoms, &scaled, &segs, &bp, &bs, all_fp, 2).unwrap();
            assert_eq!(union_r, BigRat::parse_str(want_s).unwrap());
        }
    }
}
