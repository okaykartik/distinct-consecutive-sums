# Independent build of the paper's Lean citation chain (cloud container, 2026-12-22)

- Source: the verified `Init`-only Lean 4 modules now archived verbatim in `lean/` (exported into an empty folder with
  no cache and no earlier `.olean`).
- Lean: 4.37.0 (Linux x86_64, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`), binary from
  `releases.lean-lang.org`. Machine: 4 cores, 15 GB RAM, Linux 6.18.
- Method: `build.py` computes the import closure of the 18 modules that hold the theorems the paper cites
  (42 modules in all), compiles them one at a time in dependency order with `lean -M 9000 -o`, and then compiles
  `Axioms.lean`, which imports the 18 modules and prints the axioms of the 27 cited theorems.

**Result.** 42 of 42 modules: exit code 0. Total wall time 3307.8 s (55.1 min); slowest
`erdos34_lower_127142465567_358318080000` (1333.4 s); largest peak memory 6431 MB (`FloorAbove7_16`).
All 27 theorems depend on `[propext, Classical.choice, Quot.sound]` and nothing else; `sorryAx` does not occur.
Three files print linter warnings (`FourierCertEngine`, `FourierPhiEngine`, `FourierEndToEnd`); the counts in
`build_summary.txt` (8, 10, 41) are lines containing the word "warning", which includes hint lines; the local
session's classified count for the same files is 4, 8 and 32 warnings.

This is a second, independent build: the first was made on the author's machine (Windows, same Lean sources and
same Lean version). Both agree: every file compiles.

What a build does and does not show: the kernel accepted every proof in these files. It does not show that the
definitions (`IsPerm`, `distinctSumCount`, …) mean what the paper says; that is the statement check a person must do.

Files: `build_summary.txt` (one line per module), `axioms.txt`, `blueprint_v2_build.txt`, `blueprint_v2_axioms.txt`.

## Phase-2 Blueprint v2 Kernel Audit Addendum (2026-12-22)

- **Scope & cache.** Extending the Phase-1 build on the same `lean/` snapshot plus
  `standalone_lean/PaperLemmas.lean`, the cloud cache `/tmp/leanbuild/out/` holds **75 `.olean.ok` modules**
  (the prior 64 plus `AllAffineOneOverNineAConjecture`, `EvenFirstInversionCap`, `FlatStepsEnvelope`, `GoodRunCount`,
  `TwoGrids`, `ColourCap`, `DiscreteMetaBarrier`, `Mod3CollapseAndCornerAudit`, `OpenChainCore`,
  `SelfSimilarAffineShapes`, and `TwoSidedCap`), as well as `RelaxBarrier170.olean` (**76 compiled modules** total;
  `M = 960`, whose four exported theorems `E34RB170.{relax_value_170, relax_ceiling_960_all, relax_barrier_170,
  relax_ceiling_960}` passed standalone `#print axioms`). `RelaxBarrier170M1920` (`M = 1920`, single-threaded
  `Elab.async false`) was not compiled in the cloud batch and is verified cell-by-cell in exact integer arithmetic by
  `data_and_checks/verify_relax170_witnesses.py`. The companion 5-module Mathlib 4 subpackage `lean_mathlib/Erdos34Mathlib/`
  (including `OddEvenOverlapMathlib.lean:787` `oAscEAsc_zero_sameLen_iff_prime`) was audited in source rather than
  compiled in the Init-only cloud batch.
- **Axiom check.** `AxiomsPhase2.lean`, standalone `#print axioms` runs, the omitted-proof audit pass
  (`AxiomsOmitted.lean`, `AxiomsGR.lean`, `AxiomsGR2.lean`), and the final cited-module pass (`AxiomsSixNew.lean`)
  cover **171 unique declarations** (`128 + 23 + 20`, `blueprint_v2_axioms.txt`, `blueprint_v2_build.txt`), including
  `E34ShapeBlindness.snake_one_swap_drop`, `E34SnakeRetention.{snake_k_swaps_bound, minDigit_all_patterns_quarter_cap}`,
  `E34DigitAutomatonBounds.base3_automaton_bound`, `E34RB170.{relax_value_170, relax_ceiling_960_all,
  relax_barrier_170, relax_ceiling_960}`, `E34Unifying.{allUpper_three_band_le_slack,
  allUpper_holes_and_collisions_le_slack, allUpper_top45_excess_le_slack, unifying_master_bound_with_shape_tax}`,
  `E34AllAffine1Over9A.{affine_run_collision_iff_step_mul, prefixSpread_K0_freeze_sharp, affineAtLen_nodup}`,
  `TwoGrids.odd_run_parity`, `E34GoodRun.{count_closed_form, parity_value, run_counts_even}`,
  `E34EvenFirst.even_first_cap`, `E34FlatSteps.{cs_eq_iff, flat_steps_envelope}`,
  `E34CyclicRigid.{stairLevel_spec, stairLevel_bounds, stairLevel_half, cyclicChain_strand_shift,
  cyclicChain_rigid_pair_iff, cyclicChain_EE_inj, cyclicChain_OO_inj, cyclicChain_EO_partner, closedForm_general}`,
  `E34BundleA.odd_welch_all_n_extension`, `E34DelayWelch.{delaySawtooth_affine_eq_sameLen,
  delayWelch_quadratic_lower_bound}`, `E34CyclicChain.cyclicDelayChain_cut_affine_eq_sameLen`,
  `ColourCap.{link_gives_cross, cross_gives_link_EO, cross_gives_link_OE}`,
  `E34DMB.{no_linear_cert_below_7_16, LinearCert}`,
  `E34Mod3Corner.{modq_zeroTrap_unique_residue, mod_zero_channel_cap, qColour_zeroTrap_block_ceiling,
  even_A_odd_B_zero_oddEvenOverlap, oddFirstCollapsePerm, oddFirstCollapse_2v3_upper, oddFirstCollapse_2v1_lower,
  intraParity_2v1_vs_2v3_asymptotic_gap}`, `E34UncondSep.{open_chain_proposition, IsQualifyingPrime, qualifying_10007}`,
  `E34SelfSimilarShapes.{leftPairSeq_affine_renorm, rightPairSeq_affine_renorm, iterLeftPairSeq_affine_renorm}`,
  `E34TwoSided.two_sided_cap`, and the newly indexed `EpanechnikovAntiSidon`, `DelayChainAndPolarLaws`, and
  `ColourPolytope` theorems: exit code `0`, `0` errors, `0` warnings, `0` `sorryAx`. Every declaration depends solely
  on a subset of `[propext, Classical.choice, Quot.sound]` (`161` on a subset thereof, `10` axiom-free).
- **Second-route `#170` witness check.** `data_and_checks/verify_relax170_witnesses.py` (`python3 -I`, logged in
  `verify_relax170_witnesses.log`, 3.297 s) independently verifies the SHA-256 checksums, `sum(A) + sum(W) == Q`, all
  cell and boundary inequalities, rational ceilings (`2.4380483692 <= 2.4380484` at `M = 960` and
  `2.4374126920 <= 2.4374127` at `M = 1920`), and `r = 1, 2` blowup transfers for both `RelaxBarrier170.lean` and
  `RelaxBarrier170M1920.lean` (`ALL CHECKS PASSED`).
