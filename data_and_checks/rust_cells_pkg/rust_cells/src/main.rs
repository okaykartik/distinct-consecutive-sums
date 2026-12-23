//! `e34cells` — All-in-one exact lattice-cell engine (Stages A–J of `ENGINE_SPEC.md`)
//! and multicore AMD EPYC search tool for Erdos #34.
//!
//! Drop-in `CELLS_ENGINE_BIN` compatibility:
//!   `e34cells <T>` runs Stage-F union-area stdio mode identically to `union_area2.exe <T>`.

mod area_engine;
mod base_fmt;
mod bigint;
mod designs;
mod fast_count;
mod bands;
mod fill;
mod inspect;
mod lattice;
mod polar;
mod readings;
mod search;
mod transform;

use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use crate::area_engine::run_engine_stdio;
use crate::base_fmt::{
    format_constant, format_perm_report, parse_bases, run_test_base_vectors, BaseSpec,
};
use crate::bigint::BigRat;
use crate::designs::{
    builtin_blocks, builtin_constant, chain_constant, chain_design, chain_design_reading,
    chain_perm, class_design_mod3, class_design_mod3_reading, digit_constant, digit_design,
    digit_design_reading, digit_lane_design, ilanes_partition, load_lane_file, parse_lanes,
    record_perm, t4g8_design, t4g8_design_reading, window_walk, BUILTIN_DESIGN_NAMES,
    RECORD_CATALOG, RecordKind,
};
use crate::inspect::{run_inspect, FamilySort, GroupBy, InspectOptions};
use crate::lattice::{build_perm, leading_constant, parse_readings, Design};
use crate::polar::polar_report_lines;
use crate::search::{run_search, Goal, SearchConfig};

fn default_threads() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
}

fn print_usage() {
    eprintln!(
        r#"e34cells — Exact lattice-cell engine (Stages A-K) & EPYC multicore search for Erdos #34

USAGE:
  e34cells <NTHREADS>                   Drop-in Stage-F engine (union_area2.exe stdin/stdout contract)
  e34cells engine [--threads T]         Explicit Stage-F engine mode
  e34cells eval [OPTIONS]               Evaluate any built-in design, lane file, --lanes chain, or --digit b,Kp
  e34cells inspect [OPTIONS]            Exact polygon/overlap/multiplicity & level-by-level new-area report
  e34cells record [OPTIONS] [NAMES...]  Unified compiled cells_record.py (exact constants + --base + polar)
  e34cells check-csv [OPTIONS]          Recompute all rows of sequences/lane_cell_constants.csv in parallel (--slow: also the rows marked slow)
  e34cells test-base                    Verify all 26 Stage-J --base golden vectors + rational round-trips
  e34cells search [OPTIONS]             Multi-day EPYC multicore search (chain-exhaustive|chain-sa|lane-sa|perm-sa|file-batch)
  e34cells readings (--design NAME|--digit b,K|--file P|--lanes SPEC|--open-chain P[:G[:S]]) [--m LIST] | --perm PATH  [--q 3,5,7,11,13] [--readings v,2v+1,3v+1,6v+1|mod6|all]  Repeat counts and polar z both ways (JSON lines)
  e34cells fill (--design NAME|--file P|--digit b,K) --m LIST [--right own|flat|from:NAME]  The left's holes and the right's fill, binned (JSON lines)
  e34cells bands (--design NAME|--file P) --m LIST | --perm PATH  [--k 2,8,32]  Runs, targets and distinct sums by parity, side and band; forced and unforced loss (JSON lines)
  e34cells transform|qlattice (--design NAME|--all-shapes|--lanes SPEC|--perm PATH) --m M [SLIDERS...]  Parameterized q-lattice, --action snake, & rechaining tool
  e34cells bench [--threads T]          Benchmark canonical designs (best1, digit_b4_k2, t4g8, record_3phase, digit_b3_k4)"#,
    );
    eprintln!(
        r#"
COMMON OPTIONS:
  --threads T          Worker threads (default: all logical cores = {})
  --base SPEC          Exact base formatting: integer >= 2, 'prime', or comma list (e.g. 2,12,60,prime)
  --digits D           Max fractional digits before '...' (default: 32)
  --problem 34|odd|both
  --reading SPEC       Affine reading(s): v, 2v+1, 3v+1, 3v+2, 4v+3, 6v+1, 6v+5, Av+B, A,B, mod6, all
  --m-mod-3 0|1|2|all  Class of m mod 3 (default: 1)
  --verify [TAU]       Run Stage-H brute-force verification at tau (default: 1)
  --polar Q1,Q2,...    Run Stage-I polar record at primes (e.g. 5,7,11,13)
  --show-perm M        Display sample entries & prefix sums at period m=M in requested base(s) and base n

INSPECT OPTIONS:
  --by level|block-pair|shape|region   Layer grouping (default: level)
  --all-views                          Print shape, region, level, and block-pair tables together
  --top N | --all-families             Number of individual family polygons to print (default: 20)
  --sort waste|own|unique|det          Family table sort key (default: waste)
  --show-verts                         Also print matrix M and exact rational vertices of each family

SEARCH EXAMPLES (EPYC 64-128 core VPS):
  e34cells search --mode chain-exhaustive --r 8 --all-up --problem 34 --goal min --threads 128 \
      --checkpoint run_r8.ckpt --resume --out-best best_r8/ --base 2,12,prime
  e34cells search --mode lane-sa --seed-design best1 --problem 34 --goal max --keep-parity \
      --fast-m 24 --threads 128 --checkpoint sa_max.ckpt --resume --out-best best_sa/
  e34cells search --mode chain-sa --r 12 --free-dirs --problem odd --goal max --threads 128 \
      --time-limit 86400 --checkpoint chain_odd.ckpt --resume"#,
        default_threads()
    );
}

fn parse_qs(s: &str) -> Result<Vec<usize>, String> {
    let mut out = Vec::new();
    for tok in s.split(',') {
        let t = tok.trim();
        if t.is_empty() {
            continue;
        }
        let q: usize = t
            .parse()
            .map_err(|_| format!("invalid prime in --polar: {t:?}"))?;
        if q < 2 {
            return Err(format!("polar modulus must be >= 2, got {q}"));
        }
        out.push(q);
    }
    Ok(out)
}

fn cmd_eval(args: &[String]) -> Result<(), String> {
    let mut design_name: Option<String> = None;
    let mut file_path: Option<PathBuf> = None;
    let mut lanes_spec: Option<String> = None;
    let mut digit_spec: Option<String> = None;
    let mut delay: i64 = 1;
    let mut problem = "34".to_string();
    let mut reading_spec: Option<String> = None;
    let mut m_mod3_str = "1".to_string();
    let mut custom_m0: Option<i128> = None;
    let mut custom_l: Option<i128> = None;
    let mut tau_star: i128 = 0;
    let mut verify_tau: Option<i128> = None;
    let mut bases: Option<Vec<BaseSpec>> = None;
    let mut digits: usize = 32;
    let mut polar_qs: Vec<usize> = Vec::new();
    let mut polar_m: i64 = 40;
    let mut show_perm_m: i64 = 0;
    let mut threads = default_threads();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--design" | "-d" => {
                i += 1;
                design_name = Some(args.get(i).ok_or("--design needs value")?.clone());
            }
            "--file" | "-f" => {
                i += 1;
                file_path = Some(PathBuf::from(args.get(i).ok_or("--file needs value")?));
            }
            "--lanes" => {
                i += 1;
                lanes_spec = Some(args.get(i).ok_or("--lanes needs value")?.clone());
            }
            "--delay" => {
                i += 1;
                delay = args
                    .get(i)
                    .ok_or("--delay needs value")?
                    .parse()
                    .map_err(|_| "bad --delay")?;
            }
            "--digit" => {
                i += 1;
                digit_spec = Some(args.get(i).ok_or("--digit needs value")?.clone());
            }
            "--problem" | "-p" => {
                i += 1;
                problem = args.get(i).ok_or("--problem needs value")?.clone();
            }
            "--reading" | "--readings" => {
                i += 1;
                reading_spec = Some(args.get(i).ok_or("--reading needs value")?.clone());
            }
            "--m-mod-3" => {
                i += 1;
                m_mod3_str = args.get(i).ok_or("--m-mod-3 needs value")?.clone();
            }
            "--m0" => {
                i += 1;
                custom_m0 = Some(args.get(i).ok_or("--m0 needs value")?.parse().map_err(|_| "bad --m0")?);
            }
            "--step" | "--L" => {
                i += 1;
                custom_l = Some(args.get(i).ok_or("--step needs value")?.parse().map_err(|_| "bad --step")?);
            }
            "--tau-star" => {
                i += 1;
                tau_star = args
                    .get(i)
                    .ok_or("--tau-star needs value")?
                    .parse()
                    .map_err(|_| "bad --tau-star")?;
            }
            "--verify" => {
                if let Some(next) = args.get(i + 1) {
                    if let Ok(v) = next.parse::<i128>() {
                        verify_tau = Some(v);
                        i += 1;
                    } else {
                        verify_tau = Some(1);
                    }
                } else {
                    verify_tau = Some(1);
                }
            }
            "--base" => {
                i += 1;
                bases = Some(parse_bases(args.get(i).ok_or("--base needs value")?)?);
            }
            "--digits" => {
                i += 1;
                digits = args
                    .get(i)
                    .ok_or("--digits needs value")?
                    .parse()
                    .map_err(|_| "bad --digits")?;
                if digits < 1 {
                    return Err("--digits must be >= 1".into());
                }
            }
            "--polar" => {
                i += 1;
                polar_qs = parse_qs(args.get(i).ok_or("--polar needs value")?)?;
            }
            "--polar-m" => {
                i += 1;
                polar_m = args
                    .get(i)
                    .ok_or("--polar-m needs value")?
                    .parse()
                    .map_err(|_| "bad --polar-m")?;
            }
            "--show-perm" => {
                i += 1;
                show_perm_m = args
                    .get(i)
                    .ok_or("--show-perm needs value")?
                    .parse()
                    .map_err(|_| "bad --show-perm")?;
            }
            "--threads" | "-t" => {
                i += 1;
                threads = args
                    .get(i)
                    .ok_or("--threads needs value")?
                    .parse()
                    .map_err(|_| "bad --threads")?;
            }
            other => return Err(format!("unknown eval option {other:?}")),
        }
        i += 1;
    }

    let readings: Vec<(String, i64, i64)> = if let Some(ref rspec) = reading_spec {
        parse_readings(rspec)?
    } else {
        match problem.as_str() {
            "34" => vec![("#34".into(), 1, 0)],
            "odd" => vec![("odd problem".into(), 2, 1)],
            "both" => vec![("#34".into(), 1, 0), ("odd problem".into(), 2, 1)],
            _ => return Err(format!("invalid --problem {problem:?} (34|odd|both)")),
        }
    };

    let t0 = Instant::now();
    if let Some(lspec) = lanes_spec {
        let il = parse_lanes(&lspec)?;
        if !ilanes_partition(&il) {
            return Err("the lanes must cover 1..r*m once".into());
        }
        for (rlabel, ra, rb) in &readings {
            let d = chain_design_reading(&il, delay, (*ra, *rb))?;
            let (segs, wt) = d.segments()?;
            if let Some(vt) = verify_tau {
                let fams = d.families(&segs, wt);
                let vr = d.verify(&segs, wt, &fams, vt)?;
                println!(
                    "  verify tau={} (m={}, n={}): {} families, S={} (2D={})",
                    vr.tau, vr.m, vr.n, vr.num_families, vr.s_brute, vr.s_2d
                );
            }
            let (c, info) = leading_constant(&d, &segs, wt, tau_star, threads)?;
            let g_desc: Vec<String> = info
                .iter()
                .map(|g| {
                    format!(
                        "group {}: {} families, {}Zx{}Z (b={}), {} classes",
                        g.key, g.num_families, g.lat.0, g.lat.2, g.lat.1, g.num_classes
                    )
                })
                .collect();
            println!(
                "{}: {} -> {}   [{}] ({:.3}s)",
                rlabel,
                d.name,
                format_constant(&c, bases.as_deref(), digits),
                g_desc.join("; "),
                t0.elapsed().as_secs_f64()
            );
        }
        if show_perm_m > 0 {
            let v = chain_perm(&il, delay, show_perm_m);
            for line in format_perm_report(&v, show_perm_m, bases.as_deref(), "  ") {
                println!("{line}");
            }
        }
        if !polar_qs.is_empty() {
            for line in polar_report_lines(|m| chain_perm(&il, delay, m), polar_m, &polar_qs, "  ", threads)? {
                println!("{line}");
            }
        }
        return Ok(());
    }

    if let Some(dspec) = digit_spec {
        let parts: Vec<&str> = dspec.split(',').collect();
        if parts.len() != 2 {
            return Err("--digit expects b,Kp (e.g. --digit 3,2)".into());
        }
        let b: usize = parts[0].parse().map_err(|_| "bad b in --digit")?;
        let kp: usize = parts[1].parse().map_err(|_| "bad Kp in --digit")?;
        for (rlabel, ra, rb) in &readings {
            let d = digit_design_reading(b, kp, (*ra, *rb))?;
            let (segs, wt) = d.segments()?;
            if let Some(vt) = verify_tau {
                let fams = d.families(&segs, wt);
                let vr = d.verify(&segs, wt, &fams, vt)?;
                println!(
                    "  verify tau={} (m={}, n={}): {} families, S={} (2D={})",
                    vr.tau, vr.m, vr.n, vr.num_families, vr.s_brute, vr.s_2d
                );
            }
            let (c, info) = leading_constant(&d, &segs, wt, tau_star, threads)?;
            let g_desc: Vec<String> = info
                .iter()
                .map(|g| {
                    format!(
                        "group {}: {} families, {}Zx{}Z (b={}), {} classes",
                        g.key, g.num_families, g.lat.0, g.lat.2, g.lat.1, g.num_classes
                    )
                })
                .collect();
            println!(
                "{}: {} -> {}   [{}] ({:.3}s)",
                rlabel,
                d.name,
                format_constant(&c, bases.as_deref(), digits),
                g_desc.join("; "),
                t0.elapsed().as_secs_f64()
            );
        }
        let (bl, ln) = digit_lane_design(b, kp)?;
        if show_perm_m > 0 {
            let v = build_perm(&bl, show_perm_m - 1, Some(&ln));
            for line in format_perm_report(&v, show_perm_m, bases.as_deref(), "  ") {
                println!("{line}");
            }
        }
        if !polar_qs.is_empty() {
            for line in polar_report_lines(
                |m| build_perm(&bl, m - 1, Some(&ln)),
                polar_m,
                &polar_qs,
                "  ",
                threads,
            )? {
                println!("{line}");
            }
        }
        return Ok(());
    }

    let (name_label, blocks, is_t4g8) = if let Some(ref p) = file_path {
        (p.display().to_string(), load_lane_file(p)?, false)
    } else if let Some(ref nm) = design_name {
        (nm.clone(), builtin_blocks(nm)?, nm == "t4g8")
    } else {
        return Err("specify one of --design NAME, --file PATH, --lanes SPEC, or --digit b,Kp".into());
    };

    let rs: Vec<i128> = if custom_m0.is_some() {
        vec![0]
    } else if is_t4g8 && m_mod3_str == "1" {
        vec![9] // default FAM-104 class m = 9 (mod 15)
    } else if m_mod3_str == "all" {
        vec![0, 1, 2]
    } else {
        vec![m_mod3_str.parse().map_err(|_| "bad --m-mod-3")?]
    };

    for (rlabel, ra, rb) in &readings {
        for &r in &rs {
            let d = if let Some(m0) = custom_m0 {
                Design::new_with_reading(&blocks, m0, custom_l, (*ra, *rb), 1, name_label.clone(), true, None)?
            } else if is_t4g8 && r == 9 {
                t4g8_design_reading((*ra, *rb))?
            } else {
                class_design_mod3_reading(&blocks, r, (*ra, *rb), &name_label)?
            };
            let (segs, wt) = d.segments()?;
            if let Some(vt) = verify_tau {
                let fams = d.families(&segs, wt);
                let vr = d.verify(&segs, wt, &fams, vt)?;
                println!(
                    "  verify tau={} (m={}, n={}): {} families, S={} (2D={})",
                    vr.tau, vr.m, vr.n, vr.num_families, vr.s_brute, vr.s_2d
                );
            }
            let (c, info) = leading_constant(&d, &segs, wt, tau_star, threads)?;
            let g_desc: Vec<String> = info
                .iter()
                .map(|g| {
                    format!(
                        "group {}: {} families, {}Zx{}Z (b={}), {} classes",
                        g.key, g.num_families, g.lat.0, g.lat.2, g.lat.1, g.num_classes
                    )
                })
                .collect();
            println!(
                "{}: {} -> {}   [{}] ({:.3}s)",
                rlabel,
                d.name,
                format_constant(&c, bases.as_deref(), digits),
                g_desc.join("; "),
                t0.elapsed().as_secs_f64()
            );
        }
    }

    if show_perm_m > 0 {
        let v = if let Some(ref nm) = design_name {
            record_perm(nm, show_perm_m)?
        } else {
            build_perm(&blocks, show_perm_m, None)
        };
        for line in format_perm_report(&v, show_perm_m, bases.as_deref(), "  ") {
            println!("{line}");
        }
    }
    if !polar_qs.is_empty() {
        let use_record_orient = design_name.as_deref();
        for line in polar_report_lines(
            |m| match use_record_orient {
                Some(nm) => record_perm(nm, m).unwrap(),
                None => build_perm(&blocks, m, None),
            },
            polar_m,
            &polar_qs,
            "  ",
            threads,
        )? {
            println!("{line}");
        }
    }
    Ok(())
}

fn cmd_record(args: &[String]) -> Result<(), String> {
    let mut names: Vec<String> = Vec::new();
    let mut bases: Option<Vec<BaseSpec>> = None;
    let mut digits: usize = 32;
    let mut no_polar = false;
    let mut show_perm_m: i64 = 0;
    let mut list_only = false;
    let mut test_base = false;
    let mut threads = default_threads();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--base" => {
                i += 1;
                bases = Some(parse_bases(args.get(i).ok_or("--base needs value")?)?);
            }
            "--digits" => {
                i += 1;
                digits = args
                    .get(i)
                    .ok_or("--digits needs value")?
                    .parse()
                    .map_err(|_| "bad --digits")?;
                if digits < 1 {
                    return Err("--digits must be >= 1".into());
                }
            }
            "--no-polar" => no_polar = true,
            "--show-perm" => {
                i += 1;
                show_perm_m = args
                    .get(i)
                    .ok_or("--show-perm needs value")?
                    .parse()
                    .map_err(|_| "bad --show-perm")?;
            }
            "--list" => list_only = true,
            "--test-base" => test_base = true,
            "--threads" | "-t" => {
                i += 1;
                threads = args
                    .get(i)
                    .ok_or("--threads needs value")?
                    .parse()
                    .map_err(|_| "bad --threads")?;
            }
            other if other.starts_with('-') => return Err(format!("unknown record option {other:?}")),
            nm => names.push(nm.to_string()),
        }
        i += 1;
    }

    if test_base {
        return run_test_base_vectors(true);
    }
    if list_only {
        println!("[RECORD_CATALOG]");
        for e in RECORD_CATALOG {
            println!("  {}", e.name);
        }
        println!("[EXTRA_BUILTINS]");
        for &nm in BUILTIN_DESIGN_NAMES {
            if !RECORD_CATALOG.iter().any(|e| e.name == nm) {
                println!("  {nm}");
            }
        }
        return Ok(());
    }

    let targets: Vec<String> = if names.is_empty() {
        RECORD_CATALOG.iter().map(|e| e.name.to_string()).collect()
    } else {
        names
    };
    let qs = [5usize, 7, 11, 13];

    for nm in &targets {
        if let Some(entry) = RECORD_CATALOG.iter().find(|e| e.name == nm) {
            let (c34, codd) = match entry.kind {
                RecordKind::Design(d) => (
                    builtin_constant(d, 1, false, threads)?,
                    builtin_constant(d, 1, true, threads)?,
                ),
                RecordKind::Chain(ord, dr, del) => {
                    let il = window_walk(ord, dr);
                    (
                        chain_constant(&il, del, false, threads)?,
                        chain_constant(&il, del, true, threads)?,
                    )
                }
                RecordKind::Digit(b, kp) => (
                    digit_constant(b, kp, false, threads)?,
                    digit_constant(b, kp, true, threads)?,
                ),
            };
            let s34 = format_constant(&c34, bases.as_deref(), digits);
            let sodd = format_constant(&codd, bases.as_deref(), digits);
            println!("== {nm}: constant {s34} in #34, {sodd} in the odd problem");

            let vals_of_m = |m: i64| -> Vec<i64> {
                match entry.kind {
                    RecordKind::Design(d) => record_perm(d, m).unwrap(),
                    RecordKind::Chain(ord, dr, del) => chain_perm(&window_walk(ord, dr), del, m),
                    RecordKind::Digit(b, kp) => {
                        let (bl, ln) = digit_lane_design(b, kp).unwrap();
                        build_perm(&bl, m - 1, Some(&ln))
                    }
                }
            };
            if show_perm_m > 0 {
                let v = vals_of_m(show_perm_m);
                for line in format_perm_report(&v, show_perm_m, bases.as_deref(), "  ") {
                    println!("{line}");
                }
            }
            if !no_polar {
                for line in polar_report_lines(vals_of_m, entry.polar_m0, &qs, "  ", threads)? {
                    println!("{line}");
                }
            }
        } else if BUILTIN_DESIGN_NAMES.contains(&nm.as_str()) {
            let c34 = builtin_constant(nm, 1, false, threads)?;
            let codd = builtin_constant(nm, 1, true, threads)?;
            let s34 = format_constant(&c34, bases.as_deref(), digits);
            let sodd = format_constant(&codd, bases.as_deref(), digits);
            println!("== {nm}: constant {s34} in #34, {sodd} in the odd problem");
            if show_perm_m > 0 {
                let v = record_perm(nm, show_perm_m)?;
                for line in format_perm_report(&v, show_perm_m, bases.as_deref(), "  ") {
                    println!("{line}");
                }
            }
            if !no_polar {
                for line in polar_report_lines(
                    |m| record_perm(nm, m).unwrap(),
                    30,
                    &qs,
                    "  ",
                    threads,
                )? {
                    println!("{line}");
                }
            }
        } else {
            return Err(format!("unknown design {nm:?} (use `e34cells record --list`)"));
        }
    }
    Ok(())
}

/// Parse one CSV row with optional double-quoted fields.
fn parse_csv_line(line: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_q = false;
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let ch = bytes[i] as char;
        if in_q {
            if ch == '"' {
                if i + 1 < bytes.len() && bytes[i + 1] == b'"' {
                    cur.push('"');
                    i += 2;
                    continue;
                }
                in_q = false;
            } else {
                cur.push(ch);
            }
        } else if ch == '"' {
            in_q = true;
        } else if ch == ',' {
            out.push(std::mem::take(&mut cur));
        } else {
            cur.push(ch);
        }
        i += 1;
    }
    out.push(cur);
    out
}

fn cmd_check_csv(args: &[String]) -> Result<(), String> {
    let mut csv_path = PathBuf::from("sequences/lane_cell_constants.csv");
    let mut threads = default_threads();
    let mut skip_heavy = false;
    let mut with_slow = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--csv" => {
                i += 1;
                csv_path = PathBuf::from(args.get(i).ok_or("--csv needs value")?);
            }
            "--threads" | "-t" => {
                i += 1;
                threads = args
                    .get(i)
                    .ok_or("--threads needs value")?
                    .parse()
                    .map_err(|_| "bad --threads")?;
            }
            "--skip-heavy" => skip_heavy = true,
            "--slow" => with_slow = true,
            other => return Err(format!("unknown check-csv option {other:?}")),
        }
        i += 1;
    }

    if !csv_path.exists() {
        // Fallback relative to crate dir if invoked inside rust_cells/
        let alt = Path::new("../sequences/lane_cell_constants.csv");
        if alt.exists() {
            csv_path = alt.to_path_buf();
        }
    }
    let f = File::open(&csv_path)
        .map_err(|e| format!("failed to open {}: {e}", csv_path.display()))?;
    let mut rows: Vec<Vec<String>> = Vec::new();
    let mut n_slow = 0usize;
    for (ln, line) in BufReader::new(f).lines().enumerate() {
        let l = line.map_err(|e| e.to_string())?;
        if ln == 0 || l.trim().is_empty() {
            continue;
        }
        let cols = parse_csv_line(&l);
        if cols.len() >= 8 {
            if skip_heavy && cols[7].contains("needs union_area2.exe") {
                continue;
            }
            // rows marked "slow:" take minutes to hours each (2026-12-16: five levels of base 4); only with --slow
            if cols[7].contains("slow:") && !with_slow {
                n_slow += 1;
                continue;
            }
            rows.push(cols);
        }
    }

    let n = rows.len();
    let t0 = Instant::now();
    println!(
        "Checking {n} rows of {} across {threads} threads...",
        csv_path.display()
    );
    if n_slow > 0 {
        println!("  ({n_slow} rows marked slow skipped; `check-csv --slow` runs them too)");
    }

    // Split heavy multi-class / huge-class rows to run with all `threads` inside, and run the rest in parallel across rows!
    let mut light_idx = Vec::new();
    let mut heavy_idx = Vec::new();
    for (idx, cols) in rows.iter().enumerate() {
        if cols[7].contains("needs union_area2.exe") || cols[7].contains("slow:") {
            heavy_idx.push(idx);
        } else {
            light_idx.push(idx);
        }
    }

    let eval_row = |cols: &[String], inner_t: usize| -> Result<(BigRat, BigRat), String> {
        let design = &cols[0];
        let odd = cols[1] == "odd";
        let m_mod3: i128 = cols[2].parse().unwrap_or(0);
        let lanes_s = &cols[3];
        let delay: i64 = cols[4].parse().unwrap_or(1);
        let want = BigRat::parse_str(&format!("{}/{}", cols[5], cols[6]))?;
        let got = if design.starts_with("digit ") {
            let toks: Vec<&str> = design.split_whitespace().collect();
            let b: usize = toks[1]
                .split('=')
                .nth(1)
                .ok_or("bad digit b")?
                .parse()
                .map_err(|_| "bad digit b")?;
            let kp: usize = toks[2]
                .split('=')
                .nth(1)
                .ok_or("bad digit Kp")?
                .parse()
                .map_err(|_| "bad digit Kp")?;
            digit_constant(b, kp, odd, inner_t)?
        } else if !lanes_s.is_empty() {
            let il = parse_lanes(lanes_s)?;
            chain_constant(&il, delay, odd, inner_t)?
        } else {
            builtin_constant(design, m_mod3, odd, inner_t)?
        };
        Ok((got, want))
    };

    let mut failures: Vec<String> = Vec::new();

    // 1. Parallel over all light rows
    let nxt = AtomicUsize::new(0);
    let lt = threads.max(1).min(light_idx.len().max(1));
    let mut per_t: Vec<Vec<String>> = (0..lt).map(|_| Vec::new()).collect();
    std::thread::scope(|sc| {
        for slot in &mut per_t {
            let nxt_ref = &nxt;
            let li_ref = &light_idx;
            let rows_ref = &rows;
            let er = &eval_row;
            sc.spawn(move || loop {
                let k = nxt_ref.fetch_add(1, Ordering::Relaxed);
                if k >= li_ref.len() {
                    break;
                }
                let ridx = li_ref[k];
                let cols = &rows_ref[ridx];
                match er(cols, 1) {
                    Ok((got, want)) => {
                        if got != want {
                            slot.push(format!(
                                "row {} ({}, {}, mod3={}): got {got}, want {want}",
                                ridx + 2,
                                cols[0],
                                cols[1],
                                cols[2]
                            ));
                        }
                    }
                    Err(e) => slot.push(format!("row {} ({}): ERR {e}", ridx + 2, cols[0])),
                }
            });
        }
    });
    for fvec in per_t {
        failures.extend(fvec);
    }

    // 2. Heavy rows with full inner parallelism
    for &ridx in &heavy_idx {
        let cols = &rows[ridx];
        let th = Instant::now();
        match eval_row(cols, threads) {
            Ok((got, want)) => {
                if got != want {
                    failures.push(format!(
                        "row {} ({}, {}, mod3={}): got {got}, want {want}",
                        ridx + 2,
                        cols[0],
                        cols[1],
                        cols[2]
                    ));
                } else {
                    println!(
                        "  heavy ok: {:<20} ({}, mod3={}) = {} ({:.2}s)",
                        cols[0],
                        cols[1],
                        cols[2],
                        got,
                        th.elapsed().as_secs_f64()
                    );
                }
            }
            Err(e) => failures.push(format!("row {} ({}): ERR {e}", ridx + 2, cols[0])),
        }
    }

    if failures.is_empty() {
        println!(
            "ALL {n} ROWS OF {} MATCHED EXACTLY in {:.2}s!",
            csv_path.display(),
            t0.elapsed().as_secs_f64()
        );
        Ok(())
    } else {
        for f in &failures {
            eprintln!("FAIL: {f}");
        }
        Err(format!("{} rows failed", failures.len()))
    }
}

fn cmd_bench(args: &[String]) -> Result<(), String> {
    let mut threads = default_threads();
    let mut include_huge = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" | "-t" => {
                i += 1;
                threads = args
                    .get(i)
                    .ok_or("--threads needs value")?
                    .parse()
                    .map_err(|_| "bad --threads")?;
            }
            "--huge" => include_huge = true,
            other => return Err(format!("unknown bench option {other:?}")),
        }
        i += 1;
    }

    println!("e34cells benchmark (threads={threads}):");
    let mut cases: Vec<(&str, &str, Box<dyn Fn() -> Result<BigRat, String>>)> = vec![
        ("best1_34", "503/1440", Box::new(move || builtin_constant("best1", 1, false, threads))),
        ("4717_34_good", "4717/13824", Box::new(move || builtin_constant("4717", 1, false, threads))),
        ("digit_b4_k2_34", "81/512", Box::new(move || digit_constant(4, 2, false, threads))),
        ("self_k16_34", "25656883/73728000", Box::new(move || builtin_constant("self_k16", 0, false, threads))),
        ("t4g8_34 (BND-29)", "13074379/36864000", Box::new(move || builtin_constant("t4g8", 9, false, threads))),
        ("record_3phase_34", "492163/1393920", Box::new(move || builtin_constant("record_3phase", 0, false, threads))),
    ];
    if include_huge {
        cases.push((
            "digit_b3_k4_34 (162L)",
            "91/729",
            Box::new(move || digit_constant(3, 4, false, threads)),
        ));
    }
    let t_all = Instant::now();
    for (name, want_s, f) in cases {
        let t0 = Instant::now();
        let got = f()?;
        let dt = t0.elapsed().as_secs_f64();
        let want = BigRat::parse_str(want_s)?;
        assert_eq!(got, want, "benchmark mismatch on {name}");
        println!("  {name:<22} = {got:<20} ({:.6})  {dt:>7.3} s", got.to_f64());
    }
    println!("Total benchmark wall time: {:.3} s", t_all.elapsed().as_secs_f64());
    Ok(())
}

fn cmd_search(args: &[String]) -> Result<(), String> {
    let mut cfg = SearchConfig::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--mode" | "-m" => {
                i += 1;
                cfg.mode = args.get(i).ok_or("--mode needs value")?.clone();
            }
            "--problem" | "-p" => {
                i += 1;
                let v = args.get(i).ok_or("--problem needs value")?;
                cfg.odd = match v.as_str() {
                    "34" => false,
                    "odd" => true,
                    _ => return Err(format!("invalid --problem {v:?} (34|odd)")),
                };
            }
            "--goal" | "-g" => {
                i += 1;
                let v = args.get(i).ok_or("--goal needs value")?;
                cfg.goal = match v.as_str() {
                    "max" => Goal::Max,
                    "min" => Goal::Min,
                    _ => return Err(format!("invalid --goal {v:?} (max|min)")),
                };
            }
            "--threads" | "-t" => {
                i += 1;
                cfg.threads = args.get(i).ok_or("--threads needs value")?.parse().map_err(|_| "bad --threads")?;
            }
            "--seed" => {
                i += 1;
                cfg.seed = args.get(i).ok_or("--seed needs value")?.parse().map_err(|_| "bad --seed")?;
            }
            "--time-limit" => {
                i += 1;
                cfg.time_limit_secs = args.get(i).ok_or("--time-limit needs value")?.parse().map_err(|_| "bad --time-limit")?;
            }
            "--iters" => {
                i += 1;
                cfg.max_iters = args.get(i).ok_or("--iters needs value")?.parse().map_err(|_| "bad --iters")?;
            }
            "--report-every" => {
                i += 1;
                cfg.report_every_secs = args.get(i).ok_or("--report-every needs value")?.parse().map_err(|_| "bad --report-every")?;
            }
            "--save-every" => {
                i += 1;
                cfg.save_every_secs = args.get(i).ok_or("--save-every needs value")?.parse().map_err(|_| "bad --save-every")?;
            }
            "--checkpoint" => {
                i += 1;
                cfg.checkpoint = Some(PathBuf::from(args.get(i).ok_or("--checkpoint needs value")?));
            }
            "--resume" => cfg.resume = true,
            "--out-best" => {
                i += 1;
                cfg.out_best = Some(PathBuf::from(args.get(i).ok_or("--out-best needs value")?));
            }
            "--base" => {
                i += 1;
                cfg.bases = Some(parse_bases(args.get(i).ok_or("--base needs value")?)?);
            }
            "--digits" => {
                i += 1;
                cfg.max_digits = args.get(i).ok_or("--digits needs value")?.parse().map_err(|_| "bad --digits")?;
            }
            "--r" => {
                i += 1;
                cfg.r_windows = args.get(i).ok_or("--r needs value")?.parse().map_err(|_| "bad --r")?;
            }
            "--all-up" => cfg.all_up = true,
            "--free-dirs" => cfg.all_up = false,
            "--delay" => {
                i += 1;
                let d: i64 = args.get(i).ok_or("--delay needs value")?.parse().map_err(|_| "bad --delay")?;
                cfg.delay_min = d;
                cfg.delay_max = d;
            }
            "--delay-min" => {
                i += 1;
                cfg.delay_min = args.get(i).ok_or("--delay-min needs value")?.parse().map_err(|_| "bad --delay-min")?;
            }
            "--delay-max" => {
                i += 1;
                cfg.delay_max = args.get(i).ok_or("--delay-max needs value")?.parse().map_err(|_| "bad --delay-max")?;
            }
            "--prefilter" => cfg.exact_all = false,
            "--exact-all" => cfg.exact_all = true,
            "--seed-design" => {
                i += 1;
                cfg.seed_design = Some(args.get(i).ok_or("--seed-design needs value")?.clone());
            }
            "--seed-file" => {
                i += 1;
                cfg.seed_file = Some(PathBuf::from(args.get(i).ok_or("--seed-file needs value")?));
            }
            "--fast-m" => {
                i += 1;
                cfg.fast_m = args.get(i).ok_or("--fast-m needs value")?.parse().map_err(|_| "bad --fast-m")?;
            }
            "--fast-m2" => {
                i += 1;
                cfg.fast_m2 = args.get(i).ok_or("--fast-m2 needs value")?.parse().map_err(|_| "bad --fast-m2")?;
            }
            "--keep-parity" => cfg.keep_parity = true,
            "--keep-flat" => cfg.keep_flat = true,
            "--m-mod-3" => {
                i += 1;
                cfg.m_mod_3 = args.get(i).ok_or("--m-mod-3 needs value")?.parse().map_err(|_| "bad --m-mod-3")?;
            }
            "--temp-min" => {
                i += 1;
                cfg.temp_min = args.get(i).ok_or("--temp-min needs value")?.parse().map_err(|_| "bad --temp-min")?;
            }
            "--temp-max" => {
                i += 1;
                cfg.temp_max = args.get(i).ok_or("--temp-max needs value")?.parse().map_err(|_| "bad --temp-max")?;
            }
            "--exact-threshold" => {
                i += 1;
                cfg.exact_threshold = Some(args.get(i).ok_or("--exact-threshold needs value")?.parse().map_err(|_| "bad --exact-threshold")?);
            }
            "--n" => {
                i += 1;
                cfg.perm_n = args.get(i).ok_or("--n needs value")?.parse().map_err(|_| "bad --n")?;
            }
            "--input" => {
                i += 1;
                cfg.batch_input = Some(PathBuf::from(args.get(i).ok_or("--input needs value")?));
            }
            other => return Err(format!("unknown search option {other:?}")),
        }
        i += 1;
    }
    run_search(&cfg)
}

fn cmd_inspect(args: &[String]) -> Result<(), String> {
    let mut design_name: Option<String> = None;
    let mut file_path: Option<PathBuf> = None;
    let mut lanes_spec: Option<String> = None;
    let mut digit_spec: Option<String> = None;
    let mut delay: i64 = 1;
    let mut odd = false;
    let mut m_mod3: Option<i128> = None;
    let mut custom_m0: Option<i128> = None;
    let mut custom_l: Option<i128> = None;
    let mut tau_star: i128 = 0;
    let mut opts = InspectOptions {
        group_by: GroupBy::Level,
        all_views: false,
        top_families: 20,
        all_families: false,
        sort_by: FamilySort::Waste,
        show_verts: false,
        bases: None,
        digits: 32,
        threads: default_threads(),
    };

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--design" | "-d" => {
                i += 1;
                design_name = Some(args.get(i).ok_or("--design needs value")?.clone());
            }
            "--file" | "-f" => {
                i += 1;
                file_path = Some(PathBuf::from(args.get(i).ok_or("--file needs value")?));
            }
            "--lanes" => {
                i += 1;
                lanes_spec = Some(args.get(i).ok_or("--lanes needs value")?.clone());
            }
            "--delay" => {
                i += 1;
                delay = args
                    .get(i)
                    .ok_or("--delay needs value")?
                    .parse()
                    .map_err(|_| "bad --delay")?;
            }
            "--digit" => {
                i += 1;
                digit_spec = Some(args.get(i).ok_or("--digit needs value")?.clone());
            }
            "--problem" | "-p" => {
                i += 1;
                let v = args.get(i).ok_or("--problem needs value")?;
                odd = match v.as_str() {
                    "34" => false,
                    "odd" => true,
                    _ => return Err(format!("invalid --problem {v:?} (34|odd)")),
                };
            }
            "--m-mod-3" => {
                i += 1;
                m_mod3 = Some(
                    args.get(i)
                        .ok_or("--m-mod-3 needs value")?
                        .parse()
                        .map_err(|_| "bad --m-mod-3")?,
                );
            }
            "--m0" => {
                i += 1;
                custom_m0 = Some(
                    args.get(i)
                        .ok_or("--m0 needs value")?
                        .parse()
                        .map_err(|_| "bad --m0")?,
                );
            }
            "--step" | "--L" => {
                i += 1;
                custom_l = Some(
                    args.get(i)
                        .ok_or("--step needs value")?
                        .parse()
                        .map_err(|_| "bad --step")?,
                );
            }
            "--tau-star" => {
                i += 1;
                tau_star = args
                    .get(i)
                    .ok_or("--tau-star needs value")?
                    .parse()
                    .map_err(|_| "bad --tau-star")?;
            }
            "--by" => {
                i += 1;
                let v = args.get(i).ok_or("--by needs value")?;
                opts.group_by = match v.as_str() {
                    "level" => GroupBy::Level,
                    "block-pair" | "blocks" => GroupBy::BlockPair,
                    "shape" => GroupBy::Shape,
                    "region" => GroupBy::Region,
                    _ => return Err(format!("invalid --by {v:?} (level|block-pair|shape|region)")),
                };
            }
            "--all-views" => opts.all_views = true,
            "--top" => {
                i += 1;
                opts.top_families = args
                    .get(i)
                    .ok_or("--top needs value")?
                    .parse()
                    .map_err(|_| "bad --top")?;
            }
            "--all-families" => opts.all_families = true,
            "--sort" => {
                i += 1;
                let v = args.get(i).ok_or("--sort needs value")?;
                opts.sort_by = match v.as_str() {
                    "waste" | "overlap" => FamilySort::Waste,
                    "own" | "area" => FamilySort::Own,
                    "unique" | "new" => FamilySort::Unique,
                    "det" => FamilySort::Det,
                    _ => return Err(format!("invalid --sort {v:?} (waste|own|unique|det)")),
                };
            }
            "--show-verts" => opts.show_verts = true,
            "--base" => {
                i += 1;
                opts.bases = Some(parse_bases(args.get(i).ok_or("--base needs value")?)?);
            }
            "--digits" => {
                i += 1;
                opts.digits = args
                    .get(i)
                    .ok_or("--digits needs value")?
                    .parse()
                    .map_err(|_| "bad --digits")?;
            }
            "--threads" | "-t" => {
                i += 1;
                opts.threads = args
                    .get(i)
                    .ok_or("--threads needs value")?
                    .parse()
                    .map_err(|_| "bad --threads")?;
            }
            other if !other.starts_with('-') && design_name.is_none() => {
                design_name = Some(other.to_string());
            }
            other => return Err(format!("unknown inspect option {other:?}")),
        }
        i += 1;
    }

    let d = if let Some(lspec) = lanes_spec {
        let il = parse_lanes(&lspec)?;
        if !ilanes_partition(&il) {
            return Err("the lanes must cover 1..r*m once".into());
        }
        chain_design(&il, delay, odd)?
    } else if let Some(dspec) = digit_spec {
        let parts: Vec<&str> = dspec.split(',').collect();
        if parts.len() != 2 {
            return Err("--digit expects b,Kp".into());
        }
        let b: usize = parts[0].parse().map_err(|_| "bad b in --digit")?;
        let kp: usize = parts[1].parse().map_err(|_| "bad Kp in --digit")?;
        digit_design(b, kp, odd)?
    } else if let Some(ref p) = file_path {
        let bl = load_lane_file(p)?;
        if let Some(m0) = custom_m0 {
            Design::new(&bl, m0, custom_l, odd, 1, p.display().to_string(), true, None)?
        } else {
            class_design_mod3(&bl, m_mod3.unwrap_or(0), odd, &p.display().to_string())?
        }
    } else if let Some(ref nm) = design_name {
        if nm == "t4g8" && custom_m0.is_none() && m_mod3.is_none() {
            t4g8_design(odd)?
        } else {
            let bl = builtin_blocks(nm)?;
            if let Some(m0) = custom_m0 {
                Design::new(&bl, m0, custom_l, odd, 1, nm.clone(), true, None)?
            } else {
                let default_r = if nm == "record_3phase" { 0 } else { 1 };
                class_design_mod3(&bl, m_mod3.unwrap_or(default_r), odd, nm)?
            }
        }
    } else {
        return Err("specify one of --design NAME (or positional NAME), --file PATH, --lanes SPEC, or --digit b,Kp".into());
    };

    run_inspect(&d, tau_star, &opts)
}

fn main() {
    let args: Vec<String> = env::args().collect();

    // Drop-in `CELLS_ENGINE_BIN` compatibility: `e34cells <NTHREADS>`
    if args.len() == 2 {
        if let Ok(t) = args[1].parse::<usize>() {
            if let Err(err) = run_engine_stdio(t.max(1)) {
                eprintln!("{}", err.message());
                process::exit(err.exit_code());
            }
            return;
        }
    }

    if args.len() < 2 {
        print_usage();
        process::exit(0);
    }

    let sub = args[1].as_str();
    let rest = &args[2..];

    let res = match sub {
        "engine" => {
            let mut t = default_threads();
            let mut i = 0;
            while i < rest.len() {
                if rest[i] == "--threads" || rest[i] == "-t" {
                    if let Some(v) = rest.get(i + 1) {
                        t = v.parse().unwrap_or(t);
                        i += 1;
                    }
                } else if let Ok(v) = rest[i].parse::<usize>() {
                    t = v;
                }
                i += 1;
            }
            if let Err(err) = run_engine_stdio(t.max(1)) {
                eprintln!("{}", err.message());
                process::exit(err.exit_code());
            }
            Ok(())
        }
        "eval" => cmd_eval(rest),
        "inspect" => cmd_inspect(rest),
        "record" => cmd_record(rest),
        "check-csv" => cmd_check_csv(rest),
        "test-base" => run_test_base_vectors(true),
        "search" => cmd_search(rest),
        "bench" => cmd_bench(rest),
        "readings" => readings::cmd_readings(rest, default_threads()),
        "fill" => fill::cmd_fill(rest, default_threads()),
        "bands" => bands::cmd_bands(rest),
        "transform" | "qlattice" => transform::cmd_transform(rest, default_threads()),
        "-h" | "--help" | "help" => {
            print_usage();
            Ok(())
        }
        other => Err(format!("unknown subcommand {other:?} (try `e34cells --help`)")),
    };

    if let Err(e) = res {
        eprintln!("error: {e}");
        process::exit(1);
    }
}
