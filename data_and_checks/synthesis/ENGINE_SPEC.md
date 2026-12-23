# The lattice-cell pipeline and its area engine: a specification for re-implementation (2026-12-16)

**For agents.** This is the reference for porting the lattice-cell tool (`LATTICE_CELLS.md`, METH-89, METH-91, METH-96)
to another language, for example a single compiled program in Rust. It states every stage exactly as the Python code
does it (`cells_lanes.py`, the function named in each step), the input/output contract of the area engine
(`union_area2.cpp`), the pitfalls already met, and the test vectors a new implementation must reproduce
(`engine_tests/`, `engine_tests.py`). Nothing here is new mathematics; the proofs are in `cells_exact.md` §3–4.

## 1. What the program computes
Input: a lane design (blocks of lanes (a, b, c), each block lasting m periods or one period), the problem (#34, or the
odd problem with values 2v + 1), and a class of sizes m = m₀ + Lτ with a residue τ* of τ. Output: the rational a with
S(m) ≥ a·n² − O(n) on that class (n = N·m + O(1), N = the number of lanes in blocks of m periods), plus the checks.

## 2. The pipeline
Notation: an affine function of τ is a pair (c₁, c₀) = c₁τ + c₀; "c·m" means (cL, c·m₀).

**A. The design** (`Design.__init__`).
- Odd problem: replace each lane (a, b, c) by (2a, 2b + 1, 2c).
- Every block of m periods must have Σc = 0. Let A_β = Σa, B_β = Σb over block β.
- w = gcd of A_β over the blocks of m periods; W = w·m.
- The step L must be a multiple of every non-zero |e|, where e = B_β + (the c of the earlier lanes of β) for each lane
  of each block of m periods. m₀ and L choose the class (take L also a multiple of any prime whose classes you study).

**B. Segments** (`Design.segments`). Walk the blocks keeping α₂, α₁, α₀ (the prefix sum before the block is
α₂m² + α₁m + α₀) and the position pos (affine). In block β, lane l, with a₁ = α₁ + Σ(earlier a), a₀ = α₀ + Σ(earlier b):
- the prefix sum before the value of lane l in period i is P = α₂m² + a₁m + a₀ + i·(A_β m + e);
- write a₁ = q·w + r (0 ≤ r < w); then P = W·J + R with J = (α₂/w)·m + q + s + (A_β/w)·i and
  R = (r − s·w)·m + a₀ + e·i, where the sheet s is chosen so that 0 ≤ R < W;
- e = 0: one sheet, s = 0 if r > 0 or a₀ ≥ 0, else s = −1 (assert it at the smallest τ);
- e ≠ 0: for each s from ⌊min(r, r + e)/w⌋ − 1 to ⌊max(r, r + e)/w⌋ + 1, the indices i with
  (sw − r)m − a₀ ≤ e·i ≤ ((s + 1)w − r)m − a₀ − 1 form [lo, hi], both affine in τ because L is a multiple of |e|
  (ceilings and floors of the constant parts; see the code for the four cases); clip to [0, m − 1] by the larger and
  smaller affine function at the smallest τ (assert the order does not change), drop empty ranges;
- a block of one period gives single points: dJ = dR = 0, index range [0, 0];
- the segment records (J₀, R₀, dJ, dR, x₀, dx, lo, hi): J = J₀ + dJ·i, R = R₀ + dR·i, position x₀ + dx·i, with dx the
  number of lanes of the block; after the block, α₂ += c₁A_β, α₁ += c₁B_β + c₀A_β, α₀ += c₀B_β, pos += (c₁m + c₀)·L_β.
- The last prefix sum (after all values) is not a segment; runs ending there are O(n).

**C. Families** (`Design.families`). For every ordered pair of segments (s, t) and b ∈ {0, 1}: parameters (i, j) ∈ Z²
with lo_s ≤ i ≤ hi_s, lo_t ≤ j ≤ hi_t, x_s(i) + 1 ≤ x_t(j), and R_t(j) − R_s(i) ≥ 0 (b = 0) or ≤ −1 (b = 1). The run
from point x_s(i) to point x_t(j) has sum D = J·W + ρ with ρ = R_t − R_s + bW ∈ [0, W) and J = J_t − J_s − b:
(ρ, J) = v + M·(i, j), M = ((−dR_s, dR_t), (−dJ_s, dJ_t)), v affine in τ. Different (ρ, J) are different sums. Every run
is in exactly one family.

**D. Scaled polygons and lattices** (`scaled`). Drop families with det M = 0 (they hold O(n) sums). K′ = the polygon of
the constraints with their constant terms dropped (the coefficients of τ); P′ = M·K′ + v₁ (v₁ the τ-coefficient of
v). Drop P′ of zero area. Λ_f = M·Z², in Hermite form (a, b, c): {k(a, b) + l(0, c)}. Group the families by the parity
of ρ when it is fixed for all of them (both entries of M's first row even); intersect the lattices of a group
(`lat_intersect`) to get Λ = (a, b, c) with index a·c.

**E. Residue classes** (`residues`). For τ = τ*: family f covers the classes v(τ*) + M·Z² modulo Λ, found by a
breadth-first closure of the two columns of M modulo Λ, with the canonical form of a point (x, y):
x₀ = x mod a, k = (x − x₀)/a, class index x₀·c + ((y − k·b) mod c). For each class r the list of families covering it.

**F. Areas** (engine). For each class r, the area of the union of the P′_f of its families (section 3).

**G. The constant** (`leading`). a = Σ over groups Σ over classes area(r)/(a·c), divided by (N·L)².

In `rust_cells/` stages C to G run on the lean path (`lattice::leading_constant`, 2026-12-16). The families are
streamed twice: pass 1 collects each group's Λ, D_v and edge directions, using the primitive direction of a rational
edge, which is that of the edge times D_v. Pass 2 writes each polygon as sorted, deduplicated scaled integer
vertices; `build_poly` depends on the vertex set only. Repeated polygons are removed by sorting. The union runs on a
shared array of chain segments, with the edges merged in batches (a union of intervals per line, so independent of
the batches) and the area summed exactly past 128 bits. The full pipeline (`scaled_direct` + `compute_leading`) is
kept as the fallback and as a cross-check (`E34_AREA_LEGACY=1`); the two agree on every recorded design.

**H. Checks.** `verify`: at a size of the class, build the arrangement, count every run sum by brute force, enumerate
every family's points (`fam_points`) and require: every run exactly once, the union equal to the set of run sums.
`cells_exact.py` part E: the explicit error constants (Lemmas 2 and 3 of `cells_exact.md`).

**I. The polar record** (`cells_polar.py`, FAM-117): z = mean of exp(2πi·d/q) over ordered pairs of runs with the same
odd sum, d = (start colour of the later run − start colour of the earlier run) mod q, colours = prefix sums mod q;
measured at q consecutive sizes, in the readings v, 2v + 1, 4v + 3. (`cells_polar.py` uses `polar_colour.z_of` when
numpy is available and falls back to an exact pure-Python counter `_z_of_py` otherwise, so `python -I` works everywhere.)
`e34cells` (`polar.rs`) counts the same pairs with the bounded counter of `readings` (sums cut into ranges, each ordered
by a stable counting sort, memory O(n) per thread), one size at a time on all threads; a unit test compares its counts
with the definition. Until 2026-12-16 it kept every odd run of a size in one array once the sums passed 16M table
slots and ran all 3q sizes at once, more memory than the machine has from five levels of the digit designs on.

**J. Exact base formatting** (`cells_record.py --base`, `--digits`, `--show-perm`). Formats any exact rational constant
x = p/q (reduced, q > 0) without floating point, plus its denominator level `level {p₁,p₂,…}` (ascending prime factors
of q, `COLLABORATING.md`):
- `--base SPEC`: comma-separated list of tokens, each either an integer B ≥ 2 or `prime`. When `--base` is omitted,
  `cells_record.py` keeps the legacy `p/q = 0.xxxxxx` format.
- **Positional base B ≥ 2 (`format_fraction_base(x, B, D)`):**
  - Sign `"-"` if x < 0; `ip, rem = divmod(|p|, q)`. Integer part in base B (`"0"` if 0); if `rem == 0`, return
    `{sign}{ip}_{B}`.
  - Digit alphabet & radix separator: for 2 ≤ B ≤ 36, single digits `0-9A-Z`, radix point `.`, no digit separator; for
    B > 36 (e.g. base 60 sexagesimal), decimal digit tokens separated by `:`, radix point `;`. Suffix is always `_{B}`.
  - Exact long division up to D = `--digits` (default 32, D ≥ 1) fractional digits, recording `seen[rem] = idx` before
    each step `d, rem = divmod(rem * B, q)`:
    - `rem == 0`: exact terminating expansion (`0.41176_12`, `0;20:57:30_60`).
    - `rem in seen` (checked inside the loop and once immediately after it): exact minimal cycle with pre-period
      `digs[:idx]` and repetend `digs[idx:]`, written `pre(rep)` for B ≤ 36 (`0.0110(01)_2`) and `pre:(rep)` (or `(rep)`
      if pre is empty) for B > 36 (`0;(8:34:17)_60`, `0;1:(51:25:42)_60`).
    - Otherwise (`len == D` with `rem` unseen and nonzero): truncated as `digs...` (`0.34121817..._10`).
- **Prime-power partial fractions (`--base prime`, `format_fraction_prime`, METH-83 / `prime_forms.py`):**
  - If q = 1, return decimal `p`. Otherwise factor q = ∏ p^e; for each prime p in ascending order, let pk = p^e,
    m = q / pk, c = (p_num · m⁻¹ mod pk) mod pk, subtract c/pk from `rest`, and expand c into base-p digits
    d₁, …, d_e (0 ≤ d_k < p). Emit `[d₁/p^1 + … + d_e/p^e]` (omitting d_k = 0 terms, `[0]` if all zero) in ascending
    prime order, prefixed with `{int(rest)} + ` whenever `rest ≠ 0`. Assert `rest` is an integer and the sum equals x.
- **Combined constant line:** `p/q = {base₁} = {base₂} = … (level {p₁,…})`.
- **Sample permutation display (`--show-perm M`):** at period m = M, prints entries and prefix sums for `v` (#34) and
  `2v + 1` (odd) in each requested integer base B (zero-padded to max width for B ≤ 36), plus base-n `(J, R) = divmod(P, n)`.

**K. Exact polygon, overlap, multiplicity, and level-by-level new-area inspection** (`e34cells inspect`, `rust_cells/src/inspect.rs`).
On the same Stage-F scaled polygons and family-level residue class lists (keeping distinct families separate rather than
deduplicating across families, while still deduplicating identical classes by multiplicity):
- Inside each slab `[x_k, x_{k+1}]` no two edges cross, so sorting the `2M` active polygon boundary segments `(lo, +1)` and
  `(up, -1)` by `(y(x_k) + y(x_{k+1}), y(x_k), delta)` gives an exact linear strip partition whose `2·Q·area` is
  `(x_{k+1} − x_k)·((y'_{k} − y_k) + (y'_{k+1} − y_{k+1}))`.
- Tracking coverage `depth`, `fam_xor` (when `depth == 1`, the unique covering family), and active layer tags computes
  simultaneously in one exact pass (zero floats):
  - collapsed 1D (`det M = 0`) dead-triangle share `1/2 − Σ own(f)`;
  - exact 2D coverage multiplicity spectrum `area(depth = d)` (`d = 1, 2, …`);
  - per-layer (`--by level | block-pair | shape | region`, or `--all-views`) exact `own_runs`, `solo_area`, `seq_new`
    (area first covered by layer `k`, not covered by `0..k−1`), `ovl_prev = solo_area − seq_new`, and `exclusive`
    (covered only by layer `k`);
  - per-family shape (`tri(3)`/`quad(4)`/…, `intra`/`cross`), `own`, `unique` (`depth == 1`), `overlap`, `% wasted`, and
    optional exact rational vertices (`--show-verts`).
- Automatic algebraic self-checks (exact `BigRat` equality): `Σ_d area(depth = d) == c`,
  `Σ_d d·area(depth = d) == Σ_f own(f)`, and `Σ_k seq_new(k) == c`.

## 3. The engine contract (`union_area2.cpp`)
**Input** (text, whitespace-separated): `P Q`; then P polygons, each `k x₁ y₁ … x_k y_k` (integer vertices of a convex
polygon, any orientation, duplicates allowed); then `R` and R lines `cnt id₁ … id_cnt` (the polygons covering each
class). Command-line argument: the number of threads.

**The caller guarantees** (`union_areas_c` in `cells_lanes.py` does this): the vertices were multiplied by D_v (the
common denominator of all vertex coordinates) and then by SC = lcm of |det(d₁, d₂)| over pairs of distinct primitive
edge directions, so that every vertex and every crossing of two edges has an integer abscissa; Q = lcm of the x-parts
of the primitive directions, so that Q·y is an integer on every edge at every integer x.

**Algorithm.** Per class: split each polygon into lower and upper chains between its leftmost and rightmost abscissas
(vertical edges only at the ends; at an end abscissa the lower chain takes the lowest point, the upper the highest).
Events: all vertex abscissas and every crossing of two non-parallel edges inside their common x-range, found from
primitive directions: with d_e = (p_e, q_e), d_f = (p_f, q_f), D = p_e q_f − q_e p_f, cr = (x_f − x_e)q_f − (y_f − y_e)p_f,
the crossing is x_e + p_e·cr/D (cr must be divisible by D; otherwise exit 2). Between consecutive events the length
L(x) of the union of the vertical sections is linear; accumulate (x_{k+1} − x_k)·(Q·L(x_k⁺) + Q·L(x_{k+1}⁻)) in 128-bit
integers. A section is evaluated on each polygon whose x-range covers the slab, with Q·y computed exactly (exit 1 if not
an integer).

**Output:** R lines, the integer 2·Q·area(class) in decimal. The caller divides by 2Q·(D_v·SC)².

**Sizes met so far:** in the recorded vectors the largest scaled coordinate is 1,625,702,400, one class holds up to
1,644 polygons (`digit_b4_k2_34`), and a design has up to 1,800 classes (`best1_34`); SC and Q run up to 5,040
(`chain_r4_odd`). The largest designs computed, 128 and 162 lanes, took 13 to 153 s on 20 threads with
`union_area2.cpp` (`digit_lanes_exact.log`), and 0.74 to 2.24 s on 2 threads with the compiled Rust port `rust_cells/`
(`synthesis/rust_cells_bench.log`). Since 2026-12-16 the lean path of `rust_cells/` has run 2048 lanes, base 4 with
five levels: 6,495,700 distinct polygons in one class, coordinates up to 2^55, Q = 4,196,352, 2·Q·area about 2^131,
21 minutes and 3.4 GB (`synthesis/digit_levels.log`).

## 4. Pitfalls already met
- **The area total passes 128 bits.** At five levels of base 4, 2·Q·area is about 2^131 (x below 2^55, y below
  2^54, Q = 4,196,352). The 128-bit sum of the sweep wrapped silently: the first run printed
  343137678553041382525/37871255699309460455424 instead of 74877/1048576. The stdio engine now stops with exit code 3,
  and the lean path sums exactly. Check the ranges (`E34_AREA_LOG=1` prints them) before trusting a new size.
- **Overflow.** A first version found crossings by comparing (y_e − y_f)·dx_e·dx_f at both ends of the common range; on
  the 162-lane design that product passed 2¹²⁷ and the run stopped at its own integrality check. Compute crossings
  from primitive directions, as above.
- **The grid.** The older `union_area.cpp` assumes the fixed grid 1/240 of t4g8; it is right only there.
- **One class with everything.** When the common lattice has index 1, every family is in one class and the O(E²)
  crossing search dominates; sort edges by their left abscissa and stop at the first that starts after the edge ends,
  or use collinear edge merging plus an output-sensitive vertical-slab merge-sort inversion sweep (`rust_cells/src/area_engine.rs`).
- **Exactness.** Never use floating point for areas, crossings, lattice residues, `--base` constant formatting
  (stage J), or overlap/multiplicity accounting (stage K). The polar record (stage I) is a measurement and may use floats.

## 5. Validating a new implementation
1. `python -I synthesis/engine_tests.py check PATH/TO/BINARY` runs the binary on every recorded engine input in
   `engine_tests/` and requires the same output, then sets `CELLS_ENGINE_BIN` to it and recomputes the 11 cases of
   `engine_tests/manifest.csv` end to end: the snake, two snakes, 4717 (both classes), 523 and 6277 in the odd problem,
   best1, a four-window chain, two digit-additive designs, and t4g8 (13074379/36864000, BND-29).
2. `CELLS_ENGINE=c CELLS_ENGINE_BIN=PATH python -I sequences/check_sequences.py` (or `e34cells check-csv`) recomputes
   all 84 rows of `sequences/lane_cell_constants.csv` (section 14).
3. A full re-implementation of stages A to G can be checked against the same constants and against `verify` (stage H)
   at small sizes.
4. **Stage J (`--base`) golden vectors:** `python -I synthesis/cells_record.py --test-base` (and `e34cells test-base`)
   verifies all 26 vectors in `GOLDEN_BASE_VECTORS` (exact string match plus algebraic rational round-trip). Any
   re-implementation of stage J must reproduce at least these canonical vectors verbatim:

   | Rational | `--base` | `--digits` | Exact output |
   |---|---|---|---|
   | `0`, `1`, `-5/12`, `7/3` | `2`, `2`, `12`, `10` | `32` | `0_2`, `1_2`, `-0.5_12`, `2.(3)_10` |
   | `1/4` | `2`, `12`, `60`, `prime` | `32` | `0.01_2`, `0.3_12`, `0;15_60`, `[1/2^2]` |
   | `19/48` | `2`, `12`, `60`, `prime` | `32` | `0.0110(01)_2`, `0.49_12`, `0;23:45_60`, `[1/2^4] + [1/3^1]` |
   | `523/1536` | `2`, `12`, `prime` | `32` | `0.010101110(01)_2`, `0.41046_12`, `-1 + [1/2^1 + 1/2^3 + 1/2^5 + 1/2^6 + 1/2^9] + [2/3^1]` |
   | `4717/13824` | `2`, `12`, `10`, `10` | `32`, `32`, `32`, `8` | `0.010101110(101101000010010111)_2`, `0.41176_12`, `0.341218171(296)_10`, `0.34121817..._10` |
   | `4717/13824` | `prime` | `32` | `[1/2^5 + 1/2^7 + 1/2^8 + 1/2^9] + [2/3^2 + 2/3^3]` |
   | `503/1440` | `12`, `60`, `prime` | `32` | `0.423(7249)_12`, `0;20:57:30_60`, `-1 + [1/2^1 + 1/2^4 + 1/2^5] + [1/3^1 + 2/3^2] + [1/5^1]` |
   | `1/7`, `13/420` | `60`, `60` | `32` | `0;(8:34:17)_60`, `0;1:(51:25:42)_60` |
   | `13074379/36864000` | `60` | `32` | `0;21:16:47:41:22:1:52:30_60` |

`engine_tests.py make` re-records the vectors with the current engine; `CELLS_DUMP=folder` makes any run of the Python
tools keep its engine inputs and outputs.

## 6. Reference all-in-one compiled implementation (`rust_cells/`)
`erdos34_research/rust_cells/` implements stages A–K in zero-dependency (`std`-only) Rust (`cargo build --release` →
`target/release/e34cells`; on AMD EPYC use `RUSTFLAGS="-C target-cpu=native"`):
- Drop-in `CELLS_ENGINE_BIN` compatibility (`e34cells <T>`), passing all 10 recorded `engine_tests/` vectors and all
  11 end-to-end cases (2.9×–24.3× faster than `union_area2.cpp` in Stage-F alone).
- Full native Stages A–K (`eval`, `inspect`, `record`, `check-csv`, `test-base`, `bench`), recomputing all 84 rows of
  `sequences/lane_cell_constants.csv` in 8.15 s on 2 threads (`synthesis/rust_cells_bench.log`) and matching
  `cells_record.py` (constants, `--base`, and polar records) byte-for-byte.
- Multi-day multicore search engine (`e34cells search`: `chain-exhaustive`, `chain-sa`, `lane-sa`, `perm-sa`,
  `file-batch`) with lock-free batching, per-thread scratch arenas, and atomic `--checkpoint`/`--resume`.
- Finite-`n` diagnostics and shape transformations: `readings` (polar z by pairs & per repeated sum), `fill` (left holes & right fill), `bands` (32-band forced/unforced loss split), and `qlattice` / `transform` (4-slider parameterized `q`-lattice, `--action snake` / `snake-q1` / `snake-odd-even` / `flat-canon` / `eo-stable` / `eo-flat` / `random-swaps`, `--accept dec-S`/`strict-dec-S`, `--lanes`, `--seed`, and `--stage-log` over all 32 embedded built-in lane designs and built-in shapes; self-contained in `src/transform.rs` and integrated with the linear-memory area engine).
