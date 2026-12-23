#!/usr/bin/env bash
set -euo pipefail

BUILD_DIR="${BUILD_DIR:-.build}"
RESUME=0
if [ "${1:-}" = "--resume" ]; then
  RESUME=1
fi
mkdir -p "$BUILD_DIR"
export LEAN_PATH="$BUILD_DIR"

build_chain() {
  for mod in "$@"; do
    local out="${BUILD_DIR}/${mod}.olean"
    local src="lean/${mod}.lean"
    if [ "$RESUME" = "1" ] && [ -f "$out" ] && [ "$out" -nt "$src" ]; then
      echo "==> Up-to-date ${src}"
      continue
    fi
    echo "==> Checking ${src}"
    lean -M 8000 -o "$out" "$src"
  done
}

echo "==> Checking core root"
rm -f "${BUILD_DIR}/.moment_ready"
build_chain OEUpper

# Two balanced continuous parallel workers (zero idle barrier, zero oversubscription on 2 cores)
(
  build_chain Layouts FixedParity PairedSplitBounds MomentChirality
  touch "${BUILD_DIR}/.moment_ready"
  build_chain FiveThreeTuples QColourMoment QColourAtomicDefect DigitAdditiveDefect BundleA DigitAutomatonBounds TensorFloor AllNMinBounds ColourBound ColourPolytope
  build_chain RationalFourier OpenChainCore OpenChainCharSums
  build_chain FlatFloor DigitRecurrence LaneConstant LaneConstantEval SnakeRetention ShapeBlindness VarLaneDesign VarLaneParity VarLaneCount
  build_chain BoundedDrift EOEOddUpper PairSumCeiling StrictCount StairCeiling RunDensity EvenFirstInversionCap FlatStepsEnvelope TwoSidedCap KStepClosedForm
  build_chain RigidTerm CancellingRootAlgebra GoodRunCount
) &
P1=$!

(
  build_chain FloorAbove7_16 DiscreteMetaBarrier ArithmeticCollisions TwoAxisAndAffineViews CompressedDriftAntiSidon OddFlatShapeReduction SlidingBlockFejer OddLiftAndModObstruction LocalSlidingFejer OddDesignAndJointCeilings EpanechnikovAntiSidon OpenChainAllViews FlatElevenThirtySeconds RulerSqrt3 SnakeLowerBound StaircaseJacobianCollapse
  build_chain Floor Floor128 erdos34_audit erdos34_bijection_laws erdos34_rigidity erdos34_secant_soundness erdos34_strict_upper erdos34_unified_L1 erdos34_parity_kantorovich_soundness
  build_chain BandsLoss Checkerboard ClassSplit ColourCap CrossingRuns FlatForm ForcedPair HiddenColours TwoGrids PairsLemma SortedDensity StepBlocks SizeRules SplitLevels PrimeForms
  while [ ! -f "${BUILD_DIR}/.moment_ready" ]; do sleep 1; done
  build_chain FourierKantorovich StableLeech BundleB
  build_chain FourierCertEngine FourierPhiEngine FourierEndToEnd AllUpperHeader
) &
P2=$!

wait "$P1"
wait "$P2"
rm -f "${BUILD_DIR}/.moment_ready"

# Modules importing from both workers (DigitAdditiveDefect/BundleA/FlatFloor/BoundedDrift/DigitRecurrence from P1 + TwoAxisAndAffineViews..OddDesignAndJointCeilings from P2)
build_chain BichromaticMinFloor DigitMonoidAndMinLanes OddParityEnergyAndAltPairs FlatUnifiedClosedForm CrossLengthOddCollisions LocalCrossLengthAndPrimeAP DelayChainAndPolarLaws DelayWelchAffineChains Top45ParabolicWingBridge AllAffineOneOverNineAConjecture
# The cyclic delay chain & self-similar affine shapes (needs DelayWelchAffineChains, AllAffineOneOverNineAConjecture, and RigidTerm / CancellingRootAlgebra from worker 1)
build_chain CyclicDelayChain CyclicChainRigidTerm SelfSimilarAffineShapes DampedTwoOctaveK1
# Heavy certificate chunks run sequentially to stay comfortably within 8 GB RAM
build_chain AllUpperPart1 AllUpperPart2 AllUpperPart3 AllUpperPart4 AllUpperEndToEnd UnconditionalSeparation FiveThreeUpperEndToEnd CurvedShapeReduction CrossWingAntiTiling OddEvenOverlapAndJointCeiling UnifyingErdos34Bound ShiftDualityAndFilters OddDivisorSnakeAndShiftRamp Mod3CollapseAndCornerAudit BoundedL2EnergyRefuted
# Erdős #170 (needs StableLeech and ColourBound, one from each worker)
build_chain FourierCeiling170 RelaxWitness170 RelaxTransfer170 RelaxBarrier170 RelaxBarrier170M1920
# Certificates (t4g8, t4_g24, and t8_g360_res lower bounds need more than 4 GB for their kernel checks)
build_chain erdos34_lower_492163_1393920 erdos34_lower_1371049_3888000 erdos34_upper_cert_verified erdos34_upper_cert_tight_04379032 erdos34_lower_13074379_36864000 erdos34_lower_58845341_165888000 erdos34_lower_127142465567_358318080000

echo "==> Running stdlib-only Python checks"
python3 -I certificates/checks/stable_leech_check.py > /dev/null
python3 -I certificates/checks/colour_polytope_check.py > /dev/null
python3 -I certificates/checks/all_n_min_bounds_check.py > /dev/null
python3 -I certificates/checks/discrete_meta_barrier_check.py > /dev/null
python3 -I certificates/checks/bundle_a_check.py > /dev/null
python3 -I certificates/checks/bundle_b_check.py > /dev/null
python3 -I certificates/checks/unconditional_separation_check.py > /dev/null
python3 -I certificates/checks/curved_shape_reduction_check.py > /dev/null
python3 -I certificates/checks/arithmetic_collisions_check.py > /dev/null
python3 -I certificates/checks/two_axis_affine_views_check.py > /dev/null
python3 -I certificates/checks/open_chain_all_views_check.py > /dev/null
python3 -I certificates/checks/flat_eleven_thirty_seconds_check.py > /dev/null
python3 -I certificates/checks/book_proofs_check.py > /dev/null
python3 -I certificates/checks/odd_flat_shape_reduction_check.py > /dev/null
python3 -I certificates/checks/sliding_block_fejer_check.py > /dev/null
python3 -I certificates/checks/odd_lift_and_mod_obstruction_check.py > /dev/null
python3 -I certificates/checks/local_sliding_fejer_check.py > /dev/null
python3 -I certificates/checks/odd_design_and_joint_ceilings_check.py > /dev/null
python3 -I certificates/checks/book_proofs_epanechnikov_crosswing_2x2_check.py > /dev/null
python3 -I certificates/checks/cross_length_odd_collisions_check.py > /dev/null
python3 -I certificates/checks/flat_unified_closed_form_check.py > /dev/null
python3 -I certificates/checks/erdos34_lower_t4g24_check.py > /dev/null
python3 -I certificates/checks/erdos34_lower_t8g360_check.py > /dev/null
python3 -I certificates/checks/odd_even_overlap_and_joint_ceiling_check.py > /dev/null
python3 -I certificates/checks/staircase_vplus2_and_table2_scaling_check.py > /dev/null
python3 -I certificates/checks/unifying_erdos34_bound_check.py > /dev/null
python3 -I certificates/checks/parabolic_wing_rigidity_check.py > /dev/null
python3 -I certificates/checks/shift_duality_and_filters_check.py > /dev/null
python3 -I certificates/checks/odd_divisor_snake_and_shift_ramp_check.py > /dev/null
python3 -I certificates/checks/mod3_collapse_and_corner_audit_check.py > /dev/null
python3 -I certificates/checks/delay_chain_and_polar_laws_check.py > /dev/null
python3 -I certificates/checks/top45_asymmetric_wing_bridge_check.py > /dev/null
python3 -I certificates/checks/local_crosslen_primeap_check.py > /dev/null
python3 -I certificates/checks/all_affine_1_over_9a_conjecture_check.py > /dev/null
python3 -I certificates/checks/digit_monoid_and_min_lanes_check.py > /dev/null
python3 -I certificates/checks/delay_welch_affine_chains_check.py > /dev/null
python3 -I certificates/checks/erdos170_rulers_check.py > /dev/null
python3 -I certificates/checks/relax_barrier170_check.py > /dev/null
python3 -I certificates/checks/min_side_check.py > /dev/null
python3 -I certificates/checks/certificates_check.py > /dev/null
python3 -I certificates/checks/relaxation_floors_check.py > /dev/null
python3 -I certificates/checks/max_side_lemmas_1_check.py > /dev/null
python3 -I certificates/checks/max_side_lemmas_2_check.py > /dev/null
python3 -I certificates/checks/q_colour_atomic_defect_addenda_check.py > /dev/null
python3 -I certificates/checks/chirality_k0_check.py > /dev/null
python3 -I certificates/checks/rigid_term_check.py > /dev/null
python3 -I certificates/checks/cancelling_root_algebra_check.py > /dev/null
python3 -I certificates/checks/good_run_count_check.py > /dev/null
python3 -I certificates/checks/bounded_l2_energy_refuted_check.py > /dev/null
python3 -I certificates/checks/cyclic_delay_chain_check.py > /dev/null
python3 -I certificates/checks/self_similar_affine_shapes_check.py > /dev/null
python3 -I certificates/checks/even_first_inversion_cap_check.py > /dev/null
python3 -I certificates/checks/flat_steps_envelope_check.py > /dev/null
python3 -I certificates/checks/two_sided_cap_check.py > /dev/null
python3 -I certificates/checks/kstep_closed_form_check.py > /dev/null
python3 -I certificates/checks/damped_2octave_k1_check.py > /dev/null
echo "ALL PROOFS AND CHECKS PASSED."
