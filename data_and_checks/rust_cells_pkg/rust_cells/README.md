# `e34cells` — Zero-Dependency Rust Exact Lattice-Cell Engine & EPYC Search Tool

Single standalone compiled binary implementing **all stages A–K** of [`../synthesis/ENGINE_SPEC.md`](../synthesis/ENGINE_SPEC.md) with zero external crate dependencies (`std`-only) and zero floating-point arithmetic in Stages A–H, J, and K.

Designed for two workflows:
1. **Drop-in `CELLS_ENGINE_BIN` & all-in-one exact CLI** (`eval`, `inspect`, `record`, `check-csv`, `test-base`, `bench`, `qlattice`), with all 32 built-in `search/*.txt` lattice designs embedded at compile time so the single binary runs from any directory.
2. **Multi-day 64–128 core AMD EPYC searches** (`search`) with lock-free per-thread work batches, zero false sharing, atomic crash-safe checkpoint/resume, and a two-stage funnel (packed `u64`-bitset finite-`n` counter → exact Stage A–G lattice-cell rational constant).

---

## Building (including AMD EPYC native tuning)

Standard portable release build (offline, zero crates downloaded):
```bash
cd erdos34_research/rust_cells
cargo build --release
```

On an **AMD EPYC VPS** (enables AVX2 / BMI2 / POPCNT / native instruction scheduling):
```bash
cd erdos34_research/rust_cells
RUSTFLAGS="-C target-cpu=native" cargo build --release
# Binary is at target/release/e34cells (self-contained, can be copied anywhere)
```

Run the unit test suite (including Stage-J 26 golden vectors, Knuth-D `BigUint` division, slab-inversion vs quadratic crossings, PR #154 linear-memory & >128-bit area engine checks, FAM-117 polar check, polar pair counts against their definition, Stage-K overlap conservation laws, all 32 embedded designs, `--action snake` fixed-point & Lean `snake_r_broken_pairs_bound` retention tests):
```bash
cargo test --release
```

---

## Subcommands

### 1. Drop-in Stage-F engine (`union_area2.exe` replacement)
```bash
# Single integer arg matches union_area2.cpp's exact stdin/stdout/exit-code contract:
CELLS_ENGINE=c CELLS_ENGINE_BIN=/path/to/e34cells python3 -I synthesis/engine_tests.py check /path/to/e34cells
CELLS_ENGINE=c CELLS_ENGINE_BIN=/path/to/e34cells python3 -I sequences/check_sequences.py
```

### 2. Evaluate any design (`eval`)
```bash
e34cells eval --design 4717 --verify 1 --base 2,12,60,prime --polar 5,7,11,13
e34cells eval --design t4g8 --base 60,prime
e34cells eval --design min53_8 --problem both --base 60,prime
e34cells eval --file search/stair/record_3phase.txt --m-mod-3 all --base 12,prime
e34cells eval --lanes "0,1,1;3,1,1;3,0,-1;2,0,-1" --delay 1 --problem both --base 2,12,prime
e34cells eval --digit 3,4 --base 3,12,prime
```
`--polar` (stage I) counts the pairs with the bounded counter of `readings` (section 4b), one size at a time on all
threads, so memory stays small at any n: five levels of the digit designs (n about 20000) at q = 3, 5, 7 take 22 s
and 0.9 GB. Before 2026-12-16 it kept every odd run of a size in one array once the sums passed 16M table slots
(1.5 GB a size at n = 19440) and ran all 3q sizes at once, beyond the machine's memory at q = 5 and 7.

The constant (stages D to G) runs on the lean path since 2026-12-16 (`lattice::leading_constant`). The families
are generated twice and never stored: pass 1 collects each group's lattice, common denominator and edge directions,
and pass 2 writes every polygon as scaled integer vertices, deduplicated by sorting. Each distinct polygon is kept as
chains in one shared array, about 160 bytes, where the full pipeline held about 1.5 KB a family. The crossing
search's edges are merged in batches and freed before the sweep. The sweep's and the crossing search's threads are
capped so that their per-thread lists fit `E34_SWEEP_MB` (default 3072). The area is summed exactly past 128 bits.
The events, merged edges, crossings and sweep arithmetic are those of the full pipeline, so the constants are the
same. That was checked on 49 `eval` runs (200 constants) against the earlier binary and in `cargo test`. Base 4
with five levels (7.2 million families) runs in about 21 minutes and 3.4 GB.
`E34_AREA_LEGACY=1` runs the full pipeline (a cross-check), and `E34_AREA_LOG=1` prints the phases and value ranges.
The full pipeline and the stdio engine now stop with exit code 3 when 2·Q·area passes 128 bits. Before 2026-12-16
they wrapped silently (2·Q·area is about 2^131 at five levels of base 4).

### 3. Exact Polygon, Overlap, Multiplicity & Level-by-Level New-Area Inspector (`inspect`, Stage K)
Computes in a single exact pass (with automatic algebraic checks `sum(depth_k) == c`, `sum(k * depth_k) == sum(own)`, `sum(seq_new) == c`):
- exact `collapsed 1D (det=0)` dead-triangle share (`1/2 - sum(own)`),
- exact 2D coverage multiplicity spectrum (`depth = 1, 2, 3, ...`),
- exact layer-by-layer `own`, `solo_union`, `seq_new`, `ovl_prev`, and `exclusive` area (`--by level | block-pair | shape | region`, or `--all-views`),
- per-family shape (`tri(3)`/`quad(4)`, `intra`/`cross`), `own`, `unique` (`depth == 1`), `overlap`, `% wasted`, and optional `--show-verts`.

```bash
e34cells inspect best1 --all-views --top 12 --base 12,prime
e34cells inspect record_3phase --by level --top 12 --base 12,prime
e34cells inspect t4g8 --by level --sort waste --top 12 --show-verts --base 60,prime
e34cells inspect 4717 --m-mod-3 0 --by block-pair --all-families
```

### 4. Unified `cells_record.py` equivalent (`record`), CSV checker (`check-csv`), Stage-J tests (`test-base`)
```bash
e34cells test-base
e34cells record --base 2,12,60,prime --no-polar 4717 523 best1
e34cells record 523
e34cells check-csv --csv sequences/lane_cell_constants.csv
e34cells check-csv --slow     # also the rows marked `slow:` (five levels of base 4: 21 minutes, 3.4 GB)
e34cells bench --huge
```

### 4b. Repeat counts and the polar number both ways (`readings`, 2026-12-16; the polar rules of COLLABORATING.md)
For each reading (v, 2v+1, 4v+3) and size m, every run is grouped by its sum, in four kinds (odd sum, even sum, and
the even halves left and right). Per kind: runs, distinct and repeated sums, pairs, the deepest sum, and per prime q
the pairs by shift d of the start colours (`G`, z by pairs, the stage-I record) and the same with each repeated sum
weighted once (`H`, z per repeated sum). One JSON line per (reading, m); memory stays small at any n (the sums are cut
into ranges, each ordered by a stable counting sort). Driver with the fits: `synthesis/polar_full.py`.
```bash
e34cells readings --design 4717 --m 30:36 --q 3,5,7,11,13
e34cells readings --digit 3,5 --m 40 --readings 2v+1,4v+3
e34cells readings --design increasing --m 1000      # also random:SEED, and --file PATH
```

### 4c. The left's holes and the right's fill (`fill`, 2026-12-16, FAM-154)
For a 5:3 design (an even block, then the odd block of pairs): the even targets below half the sum range that no
left run reaches (holes), the right runs' distinct sums, and the holes they reach (fill), each counted per class of
the target: offset from the nearest multiple of the pair sum C (`--bins`), offset mod `--res`, position (`--zbins`),
the nearest multiple mod `--lagmod`; `--shift s` measures offsets and multiples from the lattice of step C + s. The output's `even_pair_sums` lists the even block's eight commonest adjacent pair sums as [sum, count] (added 2026-12-16, FAM-157; driver `synthesis/checkerboard.py`). Also the pair sums and fingerprints of the even and odd blocks. `--right flat`,
`random:SEED` or `from:NAME` replaces the odd block (another design's at the same n). Driver: `synthesis/sparse_ruler.py`.
```bash
e34cells fill --design best1 --m 288,576,864,1152 --res 8 --lagmod 2
e34cells fill --design best1 --m 288 --right from:t4g8
e34cells fill --file search/agent16.txt --m 288 --right random:1
```

### 4d. Loss by parity, side and band (`bands`, 2026-12-16, FAM-158)
For any arrangement (`--design NAME` with `--m`, also `increasing` and `random:SEED`; `--file LANES` with `--m`; or
`--perm PATH`, one permutation per line), per parity and per band of the range 1..T (`--k`, dividing 4096): the targets,
the runs (even runs split into left and right) and the distinct sums (even ones split into left and right only). Each
JSON line also has forced = Σ max(0, targets − runs) and unforced = Σ (min(targets, runs) − distinct) for each parity, so
T − S = forced + unforced. Three bitsets of T bits (about 3T/8 bytes) and one pass over the runs; a unit test checks it
against a direct count. Driver: `synthesis/bands.py`.
```bash
e34cells bands --design best1 --m 241,481 --k 2,8,32
e34cells bands --perm perms.txt --k 2,32
```

### 4e. Parameterized `q`-lattice, `--action snake`, & rechaining engine (`qlattice` / `transform`, 2026-12-16)
Applies parameterized `q`-lattice swaps, canonical snake/flat/parity projections, and random `k`-swap retention audits to any of the **34 embedded built-in lane designs** (32 before 2026-12-17) (`best1`, `4717`, `523`, `6277`, `t4g8`, `record_2phase`, `record_3phase`, `snake`, `two_snakes`, `agent03`, `agent16`, `min53_8`, `min53_16`, `minodd_8`, `phase2..16_best`, `cells_t8_g12`, ...), `--digit b,K`, `--lanes "A,B,beta;..." [--delay D]`, `--file LANES`, `--perm PATH`, or built-in test shapes (`mountain`, `mountain-all`, `tent`, `fstar`, `open-chain`, `increasing`, `decreasing`, `random:SEED`, or `--all-shapes`), controlled by four orthogonal sliders:
1. **Modulus & `q/n` scale:** `--q-mode first|primes|prime-powers|all|divisors:M|list:2,3,5`, `--q-frac 0.05,0.1,0.25,0.5` (`q_max = floor(frac * n)`), `--q-max Q`, `--q Q` (single modulus).
2. **Swap action & depth:**
   - Per-`q` lattice actions: `--action pull-q|push-q|break-hit|assemble|assemble-pull|sort-asc|sort-desc|rev-lattice|pair-flat|cluster-left|cluster-right`.
   - Global canonical / snake / retention actions (run once; default `--steps 0` = run to fixed point except `random-swaps`): `--action snake` (alias `to-snake`: `q = 2` split + opposite-sort into exact `1/4` snake), `snake-q1` (`full-snake`), `snake-odd-even`, `flat-canon` (canonical `T_flat` into `F_flat`), `eo-stable` (stable `E || O`), `eo-flat` (`E || O_flat`), `random-swaps` (`--steps k1,k2,... --seed S`).
3. **Invariant guard & lattice definition:** `--preserve M` (freezes all prefix sums mod `M`; supports comma sweeps e.g. `0,2,6,30`) and `--lattice index|value|prefix0`.
4. **Compression / monotonicity gate & diagnostics:** `--accept always|monotone-S|strict-S|dec-S|strict-dec-S|monotone-cap|monotone-moment|window-gt` (`--windows W`), `--trace` (exact per-swap `inc/dec/eq` & min/max `delta_S`), and `--stage-log` (milestone spatial diagnostics: `holes(lo/hi)`, `ocoll(lo/hi)`, `pair%`, `Ep3`, `Op3`, `z0`, `ee/oo/mix`, `r_broken_snake`, and exact Core Lean 4 `LeanUB(r)` from `SnakeRetention.lean`).
```bash
e34cells qlattice --design best1 --m 16 --action snake --stage-log --trace
e34cells qlattice --design snake --m 128 --action random-swaps --steps 0,4,12,16,32,64,128 --seed 7 --stage-log
e34cells qlattice --all-shapes --m 256 --action flat-canon --trace
e34cells qlattice --all-shapes --m 256 --lattice index --action assemble-pull --q-frac 0.1 --steps 1 --trace
e34cells qlattice --design fstar --m 256 --lattice index --action break-hit --q-frac 0.02,0.05,0.1,0.25,0.5 --preserve 0,2 --trace
e34cells qlattice --design best1 --m 32 --action snake --accept dec-S --trace
```

> **Note for other agents (2026-12-16):** `src/transform.rs` is self-contained (integrated cleanly with PR #154's linear-memory area engine and all 32 embedded designs in `designs.rs`). If you are landing a fix or refactor to the core Rust engine, do **not** block on `qlattice`/`transform` — land your engine changes freely and we will update `transform.rs` ourselves if needed.

### 5. Multi-day AMD EPYC multicore search (`search`)
All search modes scale linearly across 64–128 threads (`--threads T`, auto-detects all logical cores), support atomic crash-safe checkpointing (`--checkpoint PATH --resume --save-every 300`), optional `--time-limit SECS` / `--iters N`, `--out-best DIR` (writes winning `search/*.txt` lane files immediately), and `--base SPEC`.

```bash
# A. Exact exhaustive open-chain search (r=8 all-up = 5,040 chains, exact lattice cells):
e34cells search --mode chain-exhaustive --r 8 --all-up --problem 34 --goal min \
  --threads 128 --checkpoint r8_min.ckpt --resume --save-every 120 \
  --out-best best_r8/ --base 2,12,prime

# B. Multi-day parallel multi-temperature SA over large open chains (odd max, r=12, free directions):
e34cells search --mode chain-sa --r 12 --free-dirs --delay-min 1 --delay-max 3 \
  --problem odd --goal max --fast-m 16 --threads 128 --time-limit 259200 \
  --checkpoint odd_r12.ckpt --resume --out-best best_odd_r12/ --base 2,12,prime

# C. Multi-day lane-design SA seeded from t4g8 / record_3phase / best1 (bijection + sum(c)=0 preserving):
e34cells search --mode lane-sa --seed-design t4g8 --problem 34 --goal max --keep-parity \
  --fast-m 9 --fast-m2 24 --threads 128 --time-limit 259200 \
  --checkpoint t4g8_sa.ckpt --resume --out-best best_t4g8_sa/ --base 60,prime

# D. Raw finite-n permutation SA (e.g. f34_best_known / fodd_max / g34_min):
e34cells search --mode perm-sa --n 256 --problem 34 --goal max \
  --threads 128 --time-limit 86400 --out-best best_perm256/

# E. Parallel exact batch evaluation of lane files / chains / digits from a file or stdin:
e34cells search --mode file-batch --input specs.txt --problem 34 --threads 128 --base 12,prime
```

#### EPYC VPS Deployment Tips
- **NUMA & thread count:** On dual-socket EPYC machines (e.g., 2×64 = 128 cores), use `--threads $(nproc)`; each search worker allocates its own thread-local scratch arena (`BitsetScratch`, `ClassScratch`) on its local NUMA node with zero shared mutable state during evaluations.
- **Persistent sessions:** Run inside `tmux` or `systemd` with `--checkpoint run.ckpt --resume --save-every 300`; checkpoints are written via `<file>.tmp` + `fsync` + atomic `rename`.
- **Stage-F engine optimizations:**
  - Division-free integer-slope evaluation (`slope_q = (Q / pe) * qe`, 1 multiply-add instead of `i128` software division).
  - Global polygon interning, collinear overlapping edge merging, and exact identical-class deduplication (`compute_all_classes`).
  - Exact output-sensitive vertical-slab merge-sort inversion crossing sweep (`O(E log E + K)`) parallelized independently across slabs for huge single-class designs (`digit_b3_k4` 162 lanes, 45,926 families).
  - Stage-E subgroup BFS cached once per distinct matrix `M`.

#### Arbitrary Affine Readings & Open-Chain Auditing (2026-12-17, `FAM-172`, `CNT-41 ✓`)
Both `eval` (exact symbolic lattice-cell rational constants) and `readings` (finite-`n` colour & polar auditor) accept arbitrary affine readings $v \mapsto Av + B$:
- Named presets: `v`, `2v+1`, `3v+1`, `3v+2`, `4v+3`, `6v+1`, `6v+5`, `Av+B`, `Av`, `A,B`, plus `mod6` (`v,2v+1,3v+1,3v+2,6v+1,6v+5`) and `all` (`v,2v+1,3v+1,3v+2,4v+3,6v+1,6v+5`).
- Examples:
```bash
# Exact symbolic lane open-chain constants across the full mod-6 spectrum:
e34cells eval --lanes "0,1,1;3,1,1;3,0,-1;2,0,-1" --delay 1 --reading mod6 --base 6,12

# True prime open chain (g = -2) across mod-6 & 4v+3 with q = 2, 3, 5 colour breakdown:
e34cells readings --open-chain 263 --readings mod6,4v+3 --q 2,3,5
```

#### Flat-only annealing and the flat builtins (2026-12-17, `FAM-174`)
`search --mode lane-sa` takes `--keep-flat`: a move is kept only if every block still has an even number of lanes and every pair
of consecutive lanes (2t, 2t + 1) has a1 + a2 = N and c1 + c2 = 0, so every adjacent pair of values sums to n + O(1) (the flat
pair-sum shape; `is_flat_shape` in `src/search.rs`, tested on 523, 4717, 6277, two snakes, best1 and t4g8). The builtins
`flat_alive_right` and `flat_alive_both` (`search/flat_alive_*.txt`) are the flats of `synthesis/flat_cuts.md` with one constant at every size
(the odd problem: 49/128 and 353611/921600); the `flat_cut_*` builtins of FAM-173 are higher at their best classes.
```bash
e34cells search --mode lane-sa --seed-file search/flat_alive_right.txt --problem odd --goal max --keep-parity --keep-flat \
  --threads 12 --time-limit 600 --out-best best_flat_odd/
e34cells eval --design flat_alive_both --reading v,2v+1,4v+3,6v+1,6v+5 --m-mod-3 all
```
