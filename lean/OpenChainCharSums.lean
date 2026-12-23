/-
  Erdős Problem #34 vs. Odd Problem: Unified `q`-adic Hensel–Weyl Character-Sum Engine (`CNT-34 ✓`, `BND-23 ✓`).
  Init-only Core Lean 4 (v4.37.0): ZERO Mathlib, ZERO `Real`, ZERO `Complex`, ZERO `AnalyticBridge`,
  ZERO `FloorBridge`, ZERO Weil bound, ZERO Erdős–Turán–Koksma, ZERO isotropic discrepancy,
  ZERO `sorry`, ZERO `native_decide`.

  Imports:
  - `OpenChainCore`: Sections A–B (`qualifying_10007`, `hensel_prim_root`, `open_chain_proposition`).
  - `RationalFourier`: Pure `RatQ`/`QC` Pythagorean circle, approximate roots of unity,
    geometric-sum cancellation, and `d`-dimensional Fejér box majorant.

  Contents (Section C):
  - `padic_dlog_quad`, `quad_root_bound`, `cauchy_schwarz_QC`, `weyl_quad_sum_bound`,
    `char_sum_2d_bound`, `char_sum_6d_bound`.
-/
import OEUpper
import OpenChainCore
import RationalFourier

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace E34UncondSep
open E34OE E34RatFourier E34RatFourier.QC E34RatFourier.PythCircle

/-! ============================================================================
    SECTION C: Unified `q`-adic Hensel–Weyl Character-Sum Engine
    ============================================================================ -/

/-- Triangular number `n * (n - 1) / 2`. -/
def tri (n : Nat) : Nat := n * (n - 1) / 2

theorem tri_zero : tri 0 = 0 := rfl

theorem tri_one : tri 1 = 0 := rfl

theorem tri_two_mul (n : Nat) : 2 * tri n = n * (n - 1) := by
  unfold tri
  have hev : (n * (n - 1)) % 2 = 0 := by
    cases n with
    | zero => rfl
    | succ r =>
      simp only [Nat.add_sub_cancel]
      by_cases hr : r % 2 = 0
      · rw [Nat.mul_mod, hr, Nat.mul_zero, Nat.zero_mod]
      · rw [Nat.mul_mod, show (r + 1) % 2 = 0 by omega, Nat.zero_mul, Nat.zero_mod]
  omega

theorem tri_succ (n : Nat) : tri (n + 1) = tri n + n := by
  have h1 := tri_two_mul (n + 1)
  have h2 := tri_two_mul n
  have h3 : (n + 1) * n = n * (n - 1) + 2 * n := by
    cases n with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.add_mul (r + 1) 1 (r + 1), Nat.one_mul, Nat.mul_add (r + 1) r 1, Nat.mul_one]
      omega
  simp only [Nat.add_sub_cancel] at h1
  omega

theorem tri_add (a b : Nat) : tri (a + b) = tri a + tri b + a * b := by
  induction b with
  | zero => simp [tri_zero]
  | succ r ih =>
    rw [show a + (r + 1) = (a + r) + 1 by omega, tri_succ, ih, tri_succ, Nat.mul_add, Nat.mul_one]
    omega

theorem tri_mul (c y : Nat) : tri (c * y) = c * c * tri y + tri c * y := by
  induction y with
  | zero => simp [tri_zero]
  | succ r ih =>
    rw [Nat.mul_add, Nat.mul_one, tri_add, ih, tri_succ, Nat.mul_add, Nat.mul_add]
    have e1 : c * r * c = c * c * r := by ac_rfl
    rw [e1]; omega

theorem odd_dvd_tri {N : Nat} (hodd : N % 2 = 1) : N ∣ tri N := by
  refine ⟨(N - 1) / 2, ?_⟩
  have h1 := tri_two_mul N
  have h2 : N - 1 = 2 * ((N - 1) / 2) := by omega
  rw [h2, ← Nat.mul_assoc, Nat.mul_comm N 2, Nat.mul_assoc] at h1
  omega

theorem tri_mod_eq {N a b : Nat} (hodd : N % 2 = 1) (hab : a % N = b % N) :
    tri a % N = tri b % N := by
  have hstep : ∀ x, tri x % N = tri (x % N) % N := by
    intro x
    have hdm := Nat.div_add_mod x N
    obtain ⟨u, hu⟩ := odd_dvd_tri hodd
    have hmul_dvd : N ∣ tri (N * (x / N)) := by
      rw [Nat.mul_comm N (x / N), tri_mul, hu]
      refine ⟨(x / N) * (x / N) * u + tri (x / N), ?_⟩
      rw [Nat.mul_add]
      have e1 : (x / N) * (x / N) * (N * u) = N * ((x / N) * (x / N) * u) := by ac_rfl
      have e2 : tri (x / N) * N = N * tri (x / N) := by ac_rfl
      rw [e1, e2]
    obtain ⟨w, hw⟩ := hmul_dvd
    have htr : tri x = N * (w + (x / N) * (x % N)) + tri (x % N) := by
      calc tri x = tri (N * (x / N) + x % N) := congrArg tri hdm.symm
        _ = tri (N * (x / N)) + tri (x % N) + N * (x / N) * (x % N) := tri_add _ _
        _ = N * (w + (x / N) * (x % N)) + tri (x % N) := by rw [hw, Nat.mul_add, Nat.mul_assoc]; omega
    rw [htr, Nat.mul_add_mod]
  rw [hstep a, hstep b, hab]

/-- **4-line `q`-adic truncated binomial expansion (NO binomial theorem needed!):**
    whenever `m ∣ D³`, `(1 + D)^s ≡ 1 + s·D + tri(s)·D² (mod m)`. -/
theorem one_add_pow_mod {m D s : Nat} (_hm : 1 ≤ m) (hD3 : m ∣ D * D * D) :
    ((1 + D) ^ s) % m = (1 + s * D + tri s * (D * D)) % m := by
  obtain ⟨w, hw⟩ := hD3
  induction s with
  | zero => simp [tri_zero]
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
    have hexp : (1 + r * D + tri r * (D * D)) * (1 + D) =
        (1 + (r + 1) * D + tri (r + 1) * (D * D)) + m * (tri r * w) := by
      rw [tri_succ]
      have e1 : (1 + r * D + tri r * (D * D)) * (1 + D) =
          1 + r * D + tri r * (D * D) + D + r * (D * D) + tri r * (D * D * D) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have a1 : r * D * D = r * (D * D) := by ac_rfl
        have a2 : tri r * (D * D) * D = tri r * (D * D * D) := by ac_rfl
        rw [a1, a2]; omega
      rw [e1, hw, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      have a3 : tri r * (m * w) = m * (tri r * w) := by ac_rfl
      rw [a3]; omega
    rw [hexp, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]

/-- Helper: `q^a` divides `q^b` whenever `a ≤ b`. -/
theorem pow_dvd_pow_of_le (q : Nat) {a b : Nat} (h : a ≤ b) : q ^ a ∣ q ^ b :=
  ⟨q ^ (b - a), by rw [← Nat.pow_add, Nat.add_sub_of_le h]⟩

/-- Base step `aStep q k := (q^k - 2)^φ_r % q^k` and its `q^r`-digit `uStep q k`. -/
def aStep (q k : Nat) : Nat :=
  let m := q ^ k
  let r := (k + 2) / 3
  let φ_r := (q - 1) * q ^ (r - 1)
  ((m - 2) ^ φ_r) % m

def uStep (q k : Nat) : Nat :=
  let r := (k + 2) / 3
  (aStep q k - 1) / (q ^ r)

theorem aStep_props {q k : Nat} (hq : IsQualifyingPrime q) (hk : 4 ≤ k) :
    let r := (k + 2) / 3
    aStep q k = 1 + uStep q k * q ^ r ∧
    uStep q k % q ≠ 0 ∧
    1 ≤ uStep q k ∧ uStep q k < q ^ (k - r) := by
  intro r
  dsimp only [r]
  have hq5 := IsQualifyingPrime_ge5 hq
  have hr2 : 2 ≤ (k + 2) / 3 := by omega
  have hr_lt : (k + 2) / 3 < k := by omega
  have hr1_le : (k + 2) / 3 + 1 ≤ k := by omega
  have hqr_pos : 1 ≤ q ^ ((k + 2) / 3) := Nat.pow_pos (by omega)
  have hqr1_pos : 1 ≤ q ^ ((k + 2) / 3 + 1) := Nat.pow_pos (by omega)
  have hm_pos : 1 ≤ q ^ k := Nat.pow_pos (by omega)
  have hdvd_r : q ^ ((k + 2) / 3) ∣ q ^ k := pow_dvd_pow_of_le q (by omega)
  have hdvd_r1 : q ^ ((k + 2) / 3 + 1) ∣ q ^ k := pow_dvd_pow_of_le q hr1_le
  have ha_lt : aStep q k < q ^ k := Nat.mod_lt _ (by omega)
  -- `aStep q k % q^r = 1`:
  have hmod_r : aStep q k % q ^ ((k + 2) / 3) = 1 := by
    unfold aStep
    rw [Nat.mod_mod_of_dvd _ hdvd_r]
    rw [pow_mod_congr (sub_two_mod_pow (by omega) (by omega) (by omega))]
    exact (hensel_prim_root hq (k := (k + 2) / 3) (by omega)).1
  have ha_ge1 : 1 ≤ aStep q k := by
    by_cases h0 : aStep q k = 0
    · rw [h0, Nat.zero_mod] at hmod_r; omega
    · omega
  -- `aStep q k % q^(r + 1) ≠ 1`:
  have hmod_r1_ne : aStep q k % q ^ ((k + 2) / 3 + 1) ≠ 1 := by
    unfold aStep
    rw [Nat.mod_mod_of_dvd _ hdvd_r1]
    rw [pow_mod_congr (sub_two_mod_pow (by omega) (by omega) hr1_le)]
    have hpr := (hensel_prim_root hq (k := (k + 2) / 3 + 1) (by omega)).2.1
    have hpos : 0 < (q - 1) * q ^ ((k + 2) / 3 - 1) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hlt_ord : (q - 1) * q ^ ((k + 2) / 3 - 1) < (q - 1) * q ^ ((k + 2) / 3 + 1 - 1) := by
      have hsub : (k + 2) / 3 + 1 - 1 = ((k + 2) / 3 - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      have h1 : q ^ ((k + 2) / 3 - 1) < q ^ ((k + 2) / 3 - 1) * q := by
        have := Nat.mul_le_mul_left (q ^ ((k + 2) / 3 - 1)) (by omega : 2 ≤ q)
        have hqp := Nat.pow_pos (a := q) (n := (k + 2) / 3 - 1) (by omega)
        omega
      exact Nat.mul_lt_mul_of_pos_left h1 (by omega)
    exact hpr _ hpos hlt_ord
  -- Since `aStep q k % q^r = 1`, `(aStep q k - 1) % q^r = 0`:
  have hdvd_sub : (aStep q k - 1) % q ^ ((k + 2) / 3) = 0 := by
    have hdm := Nat.div_add_mod (aStep q k) (q ^ ((k + 2) / 3))
    rw [hmod_r] at hdm
    have heq : aStep q k - 1 = q ^ ((k + 2) / 3) * (aStep q k / q ^ ((k + 2) / 3)) := by omega
    rw [heq, Nat.mul_mod_right]
  have ha_eq : aStep q k = 1 + uStep q k * q ^ ((k + 2) / 3) := by
    unfold uStep; dsimp only
    have hdm := Nat.div_add_mod (aStep q k - 1) (q ^ ((k + 2) / 3))
    rw [hdvd_sub, Nat.add_zero, Nat.mul_comm] at hdm
    omega
  have hu_cop : uStep q k % q ≠ 0 := by
    intro h0
    apply hmod_r1_ne
    have hu_dvd : q ∣ uStep q k := Nat.dvd_of_mod_eq_zero h0
    obtain ⟨w, hw⟩ := hu_dvd
    have heq : aStep q k = q ^ ((k + 2) / 3 + 1) * w + 1 := by
      rw [ha_eq, hw, Nat.pow_succ]
      have : q * w * q ^ ((k + 2) / 3) = q ^ ((k + 2) / 3) * q * w := by ac_rfl
      omega
    have hqr1_gt1 : 1 < q ^ ((k + 2) / 3 + 1) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ q) (show 1 ≤ (k + 2) / 3 + 1 by omega)
      rw [Nat.pow_one] at this; omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hqr1_gt1]
  have hu_pos : 1 ≤ uStep q k := by
    by_cases h0 : uStep q k = 0
    · rw [h0, Nat.zero_mod] at hu_cop; exact absurd rfl hu_cop
    · omega
  have hu_lt : uStep q k < q ^ (k - (k + 2) / 3) := by
    have hmul_eq : q ^ (k - (k + 2) / 3) * q ^ ((k + 2) / 3) = q ^ k := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    apply Classical.byContradiction; intro hge
    have h1 : q ^ (k - (k + 2) / 3) ≤ uStep q k := by omega
    have h2 := Nat.mul_le_mul_right (q ^ ((k + 2) / 3)) h1
    rw [hmul_eq] at h2; omega
  exact ⟨ha_eq, hu_cop, hu_pos, hu_lt⟩

/-- `q`-adic quadratic coefficients for `dlog(x + b_step * y * q^r)`. -/
def cCoeff (q k x b_step : Nat) : Nat :=
  let m := q ^ k
  let φ := (q - 1) * q ^ (k - 1)
  (invUnit m φ (uStep q k) * invUnit m φ x * b_step) % m

def linCoeff (q k x b_step : Nat) : Nat :=
  let r := (k + 2) / 3
  let Ny := q ^ (k - r)
  let C := cCoeff q k x b_step
  (C + Ny - (uStep q k * tri C * q ^ r) % Ny) % Ny

def quadCoeff (q k x b_step : Nat) : Nat :=
  let r := (k + 2) / 3
  let Ny := q ^ (k - r)
  let C := cCoeff q k x b_step
  (Ny - (uStep q k * C * C * q ^ r) % Ny) % Ny

/-- **EXACT `q`-ADIC QUADRATIC DISCRETE-LOGARITHM IDENTITY (`padic_dlog_quad`):**
    For EVERY qualifying prime `q`, EVERY `k ≥ 4`, EVERY unit `x < q^k` (`q ∤ x`),
    EVERY `b_step : Nat`, and EVERY `y : Nat`:
      `dlog(x + b_step * y * q^r) = (dlog(x) + φ_r * (lin * y + quad * tri y)) % φ`! -/
theorem padic_dlog_quad {q k x b_step y : Nat} (hq : IsQualifyingPrime q) (hk : 4 ≤ k)
    (_hx1 : 1 ≤ x) (hxm : x < q ^ k) (hxc : x % q ≠ 0) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    let r := (k + 2) / 3
    let φ_r := (q - 1) * q ^ (r - 1)
    dlog hq (show 1 ≤ k by omega) ((x + b_step * y * q ^ r) % m) =
      (dlog hq (show 1 ≤ k by omega) x + φ_r * (linCoeff q k x b_step * y + quadCoeff q k x b_step * tri y)) % φ := by
  intro m φ r φ_r
  dsimp only [m, φ, r, φ_r]
  have hq5 := IsQualifyingPrime_ge5 hq
  have hr2 : 2 ≤ (k + 2) / 3 := by omega
  have h2r_le : 2 * ((k + 2) / 3) ≤ k := by omega
  have hk_le_3r : k ≤ 3 * ((k + 2) / 3) := by omega
  have hm_pos : 1 ≤ q ^ k := Nat.pow_pos (by omega)
  have hqr_pos : 1 ≤ q ^ ((k + 2) / 3) := Nat.pow_pos (by omega)
  let Ny := q ^ (k - (k + 2) / 3)
  have hNy_pos : 1 ≤ Ny := Nat.pow_pos (by omega)
  have hNy_odd : Ny % 2 = 1 := pow_odd_of_prime hq (k - (k + 2) / 3)
  have hm_fac : q ^ k = Ny * q ^ ((k + 2) / 3) := by
    simp only [Ny]; rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hφ_fac : (q - 1) * q ^ (k - 1) = ((q - 1) * q ^ ((k + 2) / 3 - 1)) * Ny := by
    simp only [Ny]; rw [Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  have hφ_pos : 0 < (q - 1) * q ^ (k - 1) := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have ha_p := aStep_props hq hk
  have hu_inv := invUnit_props hq (by omega : 1 ≤ k) ha_p.2.1
  have hx_inv := invUnit_props hq (by omega : 1 ≤ k) hxc
  have hdlog := dlog_props hq (by omega : 1 ≤ k)
  have hi_p := iSeq_props hq (by omega : 1 ≤ k)
  let s := linCoeff q k x b_step * y + quadCoeff q k x b_step * tri y
  let t0 := dlog hq (by omega : 1 ≤ k) x
  let tgt := (t0 + ((q - 1) * q ^ ((k + 2) / 3 - 1)) * s) % ((q - 1) * q ^ (k - 1))
  have htgt_lt : tgt < (q - 1) * q ^ (k - 1) := Nat.mod_lt _ hφ_pos
  -- It suffices to show `iSeq (q^k) tgt = (x + b_step * y * q^r) % q^k`!
  have hiseq_tgt : iSeq (q ^ k) tgt = (x + b_step * y * q ^ ((k + 2) / 3)) % q ^ k := by
    have hper : iSeq (q ^ k) tgt = iSeq (q ^ k) (t0 + ((q - 1) * q ^ ((k + 2) / 3 - 1)) * s) := by
      have hdm := Nat.div_add_mod (t0 + ((q - 1) * q ^ ((k + 2) / 3 - 1)) * s) ((q - 1) * q ^ (k - 1))
      have hper_k : ∀ c w, iSeq (q ^ k) (w + c * ((q - 1) * q ^ (k - 1))) = iSeq (q ^ k) w := by
        intro c; induction c with
        | zero => intro w; simp
        | succ j ih =>
          intro w
          rw [show w + (j + 1) * ((q - 1) * q ^ (k - 1)) = (w + j * ((q - 1) * q ^ (k - 1))) + (q - 1) * q ^ (k - 1) by
            rw [Nat.add_mul, Nat.one_mul]; omega]
          rw [hi_p.2.2.2.2.1, ih]
      calc iSeq (q ^ k) tgt
          = iSeq (q ^ k) (tgt + ((t0 + ((q - 1) * q ^ ((k + 2) / 3 - 1)) * s) / ((q - 1) * q ^ (k - 1))) * ((q - 1) * q ^ (k - 1))) := (hper_k _ tgt).symm
        _ = iSeq (q ^ k) (t0 + ((q - 1) * q ^ ((k + 2) / 3 - 1)) * s) := by
            congr 1; rw [Nat.add_comm, Nat.mul_comm]; exact hdm
    rw [hper]
    have hstep1 : iSeq (q ^ k) (t0 + ((q - 1) * q ^ ((k + 2) / 3 - 1)) * s) =
        (x * (aStep q k) ^ s) % q ^ k := by
      have h1 := iSeq_add_mod (m := q ^ k) (t := t0) (d := ((q - 1) * q ^ ((k + 2) / 3 - 1)) * s)
      rw [Nat.mod_eq_of_lt (hi_p.1 _).2.1] at h1
      have hit0 : iSeq (q ^ k) t0 = x := by
        have h := (hdlog.1 x hxc).2
        rwa [Nat.mod_eq_of_lt hxm] at h
      rw [h1, hit0, Nat.pow_mul, Nat.mul_mod]
      unfold aStep
      rw [Nat.mul_mod x, pow_mod_congr (Nat.mod_mod _ _).symm]
    rw [hstep1]
    -- Apply `one_add_pow_mod` to `aStep q k = 1 + uStep q k * q^r`:
    have hD3 : q ^ k ∣ (uStep q k * q ^ ((k + 2) / 3)) * (uStep q k * q ^ ((k + 2) / 3)) * (uStep q k * q ^ ((k + 2) / 3)) := by
      have hq3 : q ^ k ∣ q ^ (3 * ((k + 2) / 3)) := pow_dvd_pow_of_le q hk_le_3r
      obtain ⟨w, hw⟩ := hq3
      refine ⟨w * (uStep q k * uStep q k * uStep q k), ?_⟩
      have hpow3 : q ^ (3 * ((k + 2) / 3)) = q ^ ((k + 2) / 3) * q ^ ((k + 2) / 3) * q ^ ((k + 2) / 3) := by
        rw [show 3 * ((k + 2) / 3) = ((k + 2) / 3 + (k + 2) / 3) + (k + 2) / 3 by omega,
            Nat.pow_add, Nat.pow_add]
      calc (uStep q k * q ^ ((k + 2) / 3)) * (uStep q k * q ^ ((k + 2) / 3)) * (uStep q k * q ^ ((k + 2) / 3))
          = (q ^ ((k + 2) / 3) * q ^ ((k + 2) / 3) * q ^ ((k + 2) / 3)) * (uStep q k * uStep q k * uStep q k) := by ac_rfl
        _ = q ^ (3 * ((k + 2) / 3)) * (uStep q k * uStep q k * uStep q k) := by rw [← hpow3]
        _ = q ^ k * (w * (uStep q k * uStep q k * uStep q k)) := by rw [hw, Nat.mul_assoc]
    have hapow : (aStep q k) ^ s % q ^ k =
        (1 + s * (uStep q k * q ^ ((k + 2) / 3)) + tri s * ((uStep q k * q ^ ((k + 2) / 3)) * (uStep q k * q ^ ((k + 2) / 3)))) % q ^ k := by
      rw [ha_p.1]; exact one_add_pow_mod hm_pos hD3
    -- Core `mod Ny` cancellation: `(s * u + tri s * u^2 * q^r) % Ny = (C * u * y) % Ny`!
    let C := cCoeff q k x b_step
    have hqr_dvd_Ny : q ^ ((k + 2) / 3) ∣ Ny := pow_dvd_pow_of_le q (by omega)
    have hs_mod_qr : s % q ^ ((k + 2) / 3) = (C * y) % q ^ ((k + 2) / 3) := by
      have hlin_mod : linCoeff q k x b_step % q ^ ((k + 2) / 3) = C % q ^ ((k + 2) / 3) := by
        unfold linCoeff; dsimp only
        rw [Nat.mod_mod_of_dvd _ hqr_dvd_Ny]
        have hrem0 : ((uStep q k * tri C * q ^ ((k + 2) / 3)) % Ny) % q ^ ((k + 2) / 3) = 0 := by
          rw [Nat.mod_mod_of_dvd _ hqr_dvd_Ny, Nat.mul_mod_left]
        have hsub_add : (C + Ny - (uStep q k * tri C * q ^ ((k + 2) / 3)) % Ny) +
            (uStep q k * tri C * q ^ ((k + 2) / 3)) % Ny = C + Ny := by
          have := Nat.mod_lt (uStep q k * tri C * q ^ ((k + 2) / 3)) hNy_pos; omega
        apply mod_add_cancel_right hqr_pos (c := (uStep q k * tri C * q ^ ((k + 2) / 3)) % Ny)
        rw [hsub_add, Nat.add_mod C Ny, Nat.mod_eq_zero_of_dvd hqr_dvd_Ny, Nat.add_zero, Nat.mod_mod]
        rw [Nat.add_mod C, hrem0]; simp only [Nat.add_zero, Nat.mod_mod]
      have hquad_mod : quadCoeff q k x b_step % q ^ ((k + 2) / 3) = 0 := by
        unfold quadCoeff; dsimp only
        rw [Nat.mod_mod_of_dvd _ hqr_dvd_Ny]
        have hrem0 : ((uStep q k * C * C * q ^ ((k + 2) / 3)) % Ny) % q ^ ((k + 2) / 3) = 0 := by
          rw [Nat.mod_mod_of_dvd _ hqr_dvd_Ny, Nat.mul_mod_left]
        have hsub_add : (Ny - (uStep q k * C * C * q ^ ((k + 2) / 3)) % Ny) +
            (uStep q k * C * C * q ^ ((k + 2) / 3)) % Ny = Ny := by
          have := Nat.mod_lt (uStep q k * C * C * q ^ ((k + 2) / 3)) hNy_pos; omega
        rw [← Nat.zero_mod (q ^ ((k + 2) / 3))]
        apply mod_add_cancel_right hqr_pos (c := (uStep q k * C * C * q ^ ((k + 2) / 3)) % Ny)
        rw [hsub_add, Nat.mod_eq_zero_of_dvd hqr_dvd_Ny, Nat.zero_add, hrem0]
      simp only [s]
      rw [Nat.add_mod, Nat.mul_mod (linCoeff q k x b_step), hlin_mod, ← Nat.mul_mod,
          Nat.mul_mod (quadCoeff q k x b_step), hquad_mod, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    have htri_s_mul : (tri s * q ^ ((k + 2) / 3)) % Ny = (tri (C * y) * q ^ ((k + 2) / 3)) % Ny := by
      let rem_exp := k - 2 * ((k + 2) / 3)
      have hNy_split : Ny = q ^ rem_exp * q ^ ((k + 2) / 3) := by
        simp only [Ny, rem_exp]; rw [← Nat.pow_add]; congr 1; omega
      have hdiv_le : q ^ rem_exp ∣ q ^ ((k + 2) / 3) := pow_dvd_pow_of_le q (by omega)
      have hs_rem : s % q ^ rem_exp = (C * y) % q ^ rem_exp := by
        rw [← Nat.mod_mod_of_dvd s hdiv_le, hs_mod_qr, Nat.mod_mod_of_dvd _ hdiv_le]
      have htri_rem : tri s % q ^ rem_exp = tri (C * y) % q ^ rem_exp :=
        tri_mod_eq (pow_odd_of_prime hq rem_exp) hs_rem
      rw [hNy_split, Nat.mul_comm (q ^ rem_exp), Nat.mul_comm (tri s), Nat.mul_comm (tri (C * y)),
          Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, htri_rem]
    have hNy_cancel : (s * uStep q k + tri s * (uStep q k * uStep q k * q ^ ((k + 2) / 3))) % Ny =
        (C * y * uStep q k) % Ny := by
      have h1 : (tri s * (uStep q k * uStep q k * q ^ ((k + 2) / 3))) % Ny =
          (uStep q k * (uStep q k * (tri C * y + C * C * tri y) * q ^ ((k + 2) / 3))) % Ny := by
        have e1 : tri s * (uStep q k * uStep q k * q ^ ((k + 2) / 3)) =
            (uStep q k * uStep q k) * (tri s * q ^ ((k + 2) / 3)) := by ac_rfl
        have e2 : uStep q k * (uStep q k * (tri C * y + C * C * tri y) * q ^ ((k + 2) / 3)) =
            (uStep q k * uStep q k) * (tri (C * y) * q ^ ((k + 2) / 3)) := by
          rw [tri_mul C y]; rw [Nat.add_comm (tri C * y)]; ac_rfl
        rw [e1, e2, Nat.mul_mod, htri_s_mul, ← Nat.mul_mod]
      -- Also evaluate `s + u * (tri C * y + C^2 * tri y) * q^r ≡ C * y (mod Ny)`:
      have hs_add : (s + (uStep q k * tri C * q ^ ((k + 2) / 3)) * y +
          (uStep q k * C * C * q ^ ((k + 2) / 3)) * tri y) % Ny = (C * y) % Ny := by
        have hlin_add : (linCoeff q k x b_step + uStep q k * tri C * q ^ ((k + 2) / 3)) % Ny = C % Ny := by
          unfold linCoeff; dsimp only [C, Ny]
          let X := uStep q k * tri (cCoeff q k x b_step) * q ^ ((k + 2) / 3)
          let M_y := q ^ (k - (k + 2) / 3)
          have hlt : X % M_y < M_y := Nat.mod_lt X hNy_pos
          have heq : cCoeff q k x b_step + M_y - X % M_y + X % M_y = cCoeff q k x b_step + M_y := by omega
          change ((cCoeff q k x b_step + M_y - X % M_y) % M_y + X) % M_y = cCoeff q k x b_step % M_y
          calc ((cCoeff q k x b_step + M_y - X % M_y) % M_y + X) % M_y
              = (((cCoeff q k x b_step + M_y - X % M_y) % M_y) % M_y + X % M_y) % M_y := Nat.add_mod _ _ _
            _ = ((cCoeff q k x b_step + M_y - X % M_y) % M_y + (X % M_y) % M_y) % M_y := by
                rw [Nat.mod_mod, Nat.mod_mod]
            _ = (cCoeff q k x b_step + M_y - X % M_y + X % M_y) % M_y := (Nat.add_mod _ _ _).symm
            _ = (cCoeff q k x b_step + M_y) % M_y := by rw [heq]
            _ = cCoeff q k x b_step % M_y := Nat.add_mod_right _ _
        have hquad_add : (quadCoeff q k x b_step + uStep q k * C * C * q ^ ((k + 2) / 3)) % Ny = 0 := by
          unfold quadCoeff; dsimp only [C, Ny]
          let X := uStep q k * cCoeff q k x b_step * cCoeff q k x b_step * q ^ ((k + 2) / 3)
          let M_y := q ^ (k - (k + 2) / 3)
          have hlt : X % M_y < M_y := Nat.mod_lt X hNy_pos
          have heq : M_y - X % M_y + X % M_y = M_y := by omega
          change ((M_y - X % M_y) % M_y + X) % M_y = 0
          calc ((M_y - X % M_y) % M_y + X) % M_y
              = (((M_y - X % M_y) % M_y) % M_y + X % M_y) % M_y := Nat.add_mod _ _ _
            _ = ((M_y - X % M_y) % M_y + (X % M_y) % M_y) % M_y := by
                rw [Nat.mod_mod, Nat.mod_mod]
            _ = (M_y - X % M_y + X % M_y) % M_y := (Nat.add_mod _ _ _).symm
            _ = M_y % M_y := by rw [heq]
            _ = 0 := Nat.mod_self _
        have hgrp : s + (uStep q k * tri C * q ^ ((k + 2) / 3)) * y +
            (uStep q k * C * C * q ^ ((k + 2) / 3)) * tri y =
            (linCoeff q k x b_step + uStep q k * tri C * q ^ ((k + 2) / 3)) * y +
            (quadCoeff q k x b_step + uStep q k * C * C * q ^ ((k + 2) / 3)) * tri y := by
          simp only [s]; rw [Nat.add_mul, Nat.add_mul]; omega
        rw [hgrp, Nat.add_mod, Nat.mul_mod (linCoeff q k x b_step + _), hlin_add, ← Nat.mul_mod,
            Nat.mul_mod (quadCoeff q k x b_step + _), hquad_add, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
      rw [Nat.add_mod, h1, ← Nat.add_mod]
      have hfac : s * uStep q k + uStep q k * (uStep q k * (tri C * y + C * C * tri y) * q ^ ((k + 2) / 3)) =
          (s + (uStep q k * tri C * q ^ ((k + 2) / 3)) * y +
            (uStep q k * C * C * q ^ ((k + 2) / 3)) * tri y) * uStep q k := by
        rw [Nat.add_mul (s + _), Nat.add_mul s, Nat.mul_add (uStep q k), Nat.add_mul _ _ (q ^ ((k + 2) / 3)), Nat.mul_add (uStep q k)]
        have e1 : uStep q k * (uStep q k * (tri C * y) * q ^ ((k + 2) / 3)) =
            uStep q k * tri C * q ^ ((k + 2) / 3) * y * uStep q k := by ac_rfl
        have e2 : uStep q k * (uStep q k * (C * C * tri y) * q ^ ((k + 2) / 3)) =
            uStep q k * C * C * q ^ ((k + 2) / 3) * tri y * uStep q k := by ac_rfl
        rw [e1, e2]; omega
      rw [hfac, Nat.mul_mod, hs_add, ← Nat.mul_mod]
    -- Lift `mod Ny` to `mod q^k` by multiplying by `q^r`:
    have hm_lift : (s * (uStep q k * q ^ ((k + 2) / 3)) +
        tri s * ((uStep q k * q ^ ((k + 2) / 3)) * (uStep q k * q ^ ((k + 2) / 3)))) % q ^ k =
        (C * uStep q k * y * q ^ ((k + 2) / 3)) % q ^ k := by
      have eL : s * (uStep q k * q ^ ((k + 2) / 3)) +
          tri s * ((uStep q k * q ^ ((k + 2) / 3)) * (uStep q k * q ^ ((k + 2) / 3))) =
          q ^ ((k + 2) / 3) * (s * uStep q k + tri s * (uStep q k * uStep q k * q ^ ((k + 2) / 3))) := by
        rw [Nat.mul_add]
        have a1 : s * (uStep q k * q ^ ((k + 2) / 3)) = q ^ ((k + 2) / 3) * (s * uStep q k) := by ac_rfl
        have a2 : tri s * ((uStep q k * q ^ ((k + 2) / 3)) * (uStep q k * q ^ ((k + 2) / 3))) =
            q ^ ((k + 2) / 3) * (tri s * (uStep q k * uStep q k * q ^ ((k + 2) / 3))) := by ac_rfl
        rw [a1, a2]
      have eR : C * uStep q k * y * q ^ ((k + 2) / 3) = q ^ ((k + 2) / 3) * (C * y * uStep q k) := by ac_rfl
      rw [eL, eR, hm_fac, Nat.mul_comm Ny, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hNy_cancel]
    -- Finally multiply by `x` and simplify `x * C * uStep ≡ b_step (mod q^k)`:
    have hxCu : (x * (C * uStep q k)) % q ^ k = b_step % q ^ k := by
      simp only [C, cCoeff]
      let W := invUnit (q ^ k) ((q - 1) * q ^ (k - 1)) (uStep q k) *
               invUnit (q ^ k) ((q - 1) * q ^ (k - 1)) x * b_step
      have hdrop : (x * ((W % q ^ k) * uStep q k)) % q ^ k = (x * (W * uStep q k)) % q ^ k := by
        have hw : ((W % q ^ k) * uStep q k) % q ^ k = (W * uStep q k) % q ^ k := by
          rw [Nat.mul_mod (W % q ^ k), Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.mul_mod x, hw, ← Nat.mul_mod]
      change (x * ((W % q ^ k) * uStep q k)) % q ^ k = b_step % q ^ k
      rw [hdrop]
      have hre : x * (W * uStep q k) =
          (x * invUnit (q ^ k) ((q - 1) * q ^ (k - 1)) x) *
          (uStep q k * invUnit (q ^ k) ((q - 1) * q ^ (k - 1)) (uStep q k)) * b_step := by
        simp only [W]; ac_rfl
      rw [hre, Nat.mul_mod (_ * _), Nat.mul_mod (x * _), hx_inv.1, hu_inv.1,
          Nat.one_mul, ← Nat.mul_mod, Nat.one_mul]
    rw [Nat.mul_mod, hapow, ← Nat.mul_mod]
    have h1 : (1 + s * (uStep q k * q ^ ((k + 2) / 3)) +
        tri s * ((uStep q k * q ^ ((k + 2) / 3)) * (uStep q k * q ^ ((k + 2) / 3)))) % q ^ k =
        (1 + C * uStep q k * y * q ^ ((k + 2) / 3)) % q ^ k := by
      rw [Nat.add_assoc, Nat.add_mod 1, hm_lift, ← Nat.add_mod]
    rw [Nat.mul_mod x, h1, ← Nat.mul_mod, Nat.mul_add, Nat.mul_one, Nat.add_mod]
    have hx2 : (x * (C * uStep q k * y * q ^ ((k + 2) / 3))) % q ^ k =
        (b_step * y * q ^ ((k + 2) / 3)) % q ^ k := by
      have e1 : x * (C * uStep q k * y * q ^ ((k + 2) / 3)) =
          (x * (C * uStep q k)) * (y * q ^ ((k + 2) / 3)) := by ac_rfl
      have e2 : b_step * y * q ^ ((k + 2) / 3) = b_step * (y * q ^ ((k + 2) / 3)) := by ac_rfl
      rw [e1, e2, Nat.mul_mod, hxCu, ← Nat.mul_mod]
    rw [hx2, ← Nat.add_mod]
  rw [← hiseq_tgt]
  exact hdlog.2.1 tgt htgt_lt

/-! ### Block C2: Elementary Prime-Power Quadratic Root Bound (`quad_root_bound`) -/

/-- List of solutions `y ∈ [0, q^L)` to `a·y² + b·y + c ≡ 0 (mod q^L)`. -/
def quadRoots (q L : Nat) (a b c : Int) : List Nat :=
  (List.range (q ^ L)).filter (fun y =>
    ((a * (y : Int) * (y : Int) + b * (y : Int) + c) % ((q ^ L : Nat) : Int)) == 0)

private theorem int_dvd_of_mod_zero {m : Nat} {z : Int} (h : z % (m : Int) = 0) : (m : Int) ∣ z :=
  Int.dvd_of_emod_eq_zero h

private theorem int_mod_zero_of_dvd {m : Nat} {z : Int} (h : (m : Int) ∣ z) : z % (m : Int) = 0 := by
  obtain ⟨u, rfl⟩ := h; exact Int.mul_emod_right (m : Int) u

private theorem primeNat_int_dvd_mul {q : Nat} (hq : PrimeNat q) {x y : Int}
    (h : (q : Int) ∣ x * y) : (q : Int) ∣ x ∨ (q : Int) ∣ y := by
  obtain ⟨u, hu⟩ := h
  have hnat : q ∣ x.natAbs * y.natAbs := by
    refine ⟨u.natAbs, ?_⟩
    have := congrArg Int.natAbs hu
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this
  rcases primeNat_dvd_mul hq hnat with hx | hy
  · left; obtain ⟨w, hw⟩ := hx
    by_cases h0 : 0 ≤ x
    · exact ⟨(w : Int), by have hx' : x = (x.natAbs : Int) := by omega
                           rw [hx', hw, Int.natCast_mul]⟩
    · exact ⟨-(w : Int), by have hx' : x = -(x.natAbs : Int) := by omega
                            rw [hx', hw, Int.natCast_mul, Int.mul_neg]⟩
  · right; obtain ⟨w, hw⟩ := hy
    by_cases h0 : 0 ≤ y
    · exact ⟨(w : Int), by have hy' : y = (y.natAbs : Int) := by omega
                           rw [hy', hw, Int.natCast_mul]⟩
    · exact ⟨-(w : Int), by have hy' : y = -(y.natAbs : Int) := by omega
                            rw [hy', hw, Int.natCast_mul, Int.mul_neg]⟩

private theorem pow_dvd_of_coprime_int {q L : Nat} (hq : PrimeNat q) {c z : Int}
    (hnd : ¬((q : Int) ∣ c)) (hd : ((q ^ L : Nat) : Int) ∣ c * z) : ((q ^ L : Nat) : Int) ∣ z := by
  have hnd_nat : ¬(q ∣ c.natAbs) := by
    intro ⟨w, hw⟩; apply hnd
    by_cases h0 : 0 ≤ c
    · exact ⟨(w : Int), by have hc' : c = (c.natAbs : Int) := by omega
                           rw [hc', hw, Int.natCast_mul]⟩
    · exact ⟨-(w : Int), by have hc' : c = -(c.natAbs : Int) := by omega
                            rw [hc', hw, Int.natCast_mul, Int.mul_neg]⟩
  have h1 : ((q ^ L : Nat) : Int) ∣ (c.natAbs : Int) * z := by
    by_cases h0 : 0 ≤ c
    · have : (c.natAbs : Int) = c := by omega
      rwa [this]
    · have : (c.natAbs : Int) = -c := by omega
      rw [this, Int.neg_mul]
      obtain ⟨u, hu⟩ := hd
      exact ⟨-u, by rw [Int.mul_neg, ← hu]⟩
  exact pow_dvd_of_coprime_mul hq hnd_nat h1

private theorem quad_diff_factor (a b c y1 y2 : Int) :
    (a * y2 * y2 + b * y2 + c) - (a * y1 * y1 + b * y1 + c) =
      (y2 - y1) * (a * (y2 + y1) + b) := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  have e1 : y2 * (a * y2) = a * y2 * y2 := by ac_rfl
  have e2 : y1 * (a * y1) = a * y1 * y1 := by ac_rfl
  have e3 : y2 * (a * y1) = y1 * (a * y2) := by ac_rfl
  have e4 : y2 * b = b * y2 := by ac_rfl
  have e5 : y1 * b = b * y1 := by ac_rfl
  rw [e1, e2, e3, e4, e5]; omega

private theorem list_len_le_two_of_nodup {α : Type} {l : List α} (hnd : l.Nodup)
    (h3 : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, x = y ∨ x = z ∨ y = z) : l.length ≤ 2 := by
  cases l with
  | nil => simp
  | cons x l1 =>
    cases l1 with
    | nil => simp
    | cons y l2 =>
      cases l2 with
      | nil => simp
      | cons z l3 =>
        have ⟨hx, hnd1⟩ := List.nodup_cons.mp hnd
        have ⟨hy, _⟩ := List.nodup_cons.mp hnd1
        rcases h3 x (List.mem_cons_self ..)
            y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) with hxy | hxz | hyz
        · exact absurd (hxy ▸ List.mem_cons_self ..) hx
        · exact absurd (hxz ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)) hx
        · exact absurd (hyz ▸ List.mem_cons_self ..) hy

private theorem list_len_le_one_of_nodup {α : Type} {l : List α} (hnd : l.Nodup)
    (h2 : ∀ x ∈ l, ∀ y ∈ l, x = y) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons x l1 =>
    cases l1 with
    | nil => simp
    | cons y l2 =>
      have ⟨hx, _⟩ := List.nodup_cons.mp hnd
      have hxy := h2 x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact absurd (hxy ▸ List.mem_cons_self ..) hx

private theorem quadRoots_mem_iff {q L : Nat} {a b c : Int} {y : Nat} :
    y ∈ quadRoots q L a b c ↔
      y < q ^ L ∧ ((q ^ L : Nat) : Int) ∣ (a * (y : Int) * (y : Int) + b * (y : Int) + c) := by
  unfold quadRoots
  rw [List.mem_filter, List.mem_range]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨h1, int_dvd_of_mod_zero (by simpa using h2)⟩
  · intro ⟨h1, h2⟩
    exact ⟨h1, by rw [int_mod_zero_of_dvd h2]; rfl⟩

private theorem quadRoots_mod_q_le_two {q : Nat} (hq : PrimeNat q)
    {a b c : Int} (hprim : ¬(((q : Int) ∣ a) ∧ ((q : Int) ∣ b) ∧ ((q : Int) ∣ c))) :
    (quadRoots q 1 a b c).length ≤ 2 := by
  have hnd : (quadRoots q 1 a b c).Nodup := list_nodup_filter _ List.nodup_range
  apply list_len_le_two_of_nodup hnd
  intro x hx y hy z hz
  rw [quadRoots_mem_iff] at hx hy hz
  simp only [Nat.pow_one] at hx hy hz
  by_cases ha : (q : Int) ∣ a
  · by_cases hb : (q : Int) ∣ b
    · exfalso; apply hprim; refine ⟨ha, hb, ?_⟩
      obtain ⟨ua, hua⟩ := ha; obtain ⟨ub, hub⟩ := hb; obtain ⟨ux, hux⟩ := hx.2
      refine ⟨ux - ua * (x : Int) * (x : Int) - ub * (x : Int), ?_⟩
      rw [Int.mul_sub, Int.mul_sub]
      rw [hua, hub] at hux
      have e1 : (q : Int) * (ua * (x : Int) * (x : Int)) = (q : Int) * ua * (x : Int) * (x : Int) := by ac_rfl
      have e2 : (q : Int) * (ub * (x : Int)) = (q : Int) * ub * (x : Int) := by ac_rfl
      rw [e1, e2]; omega
    · left
      have hdiff : (q : Int) ∣ ((y : Int) - (x : Int)) * (a * ((y : Int) + (x : Int)) + b) := by
        rw [← quad_diff_factor a b c (x : Int) (y : Int)]
        obtain ⟨u1, hu1⟩ := hx.2; obtain ⟨u2, hu2⟩ := hy.2
        exact ⟨u2 - u1, by rw [Int.mul_sub]; omega⟩
      have hnb : ¬((q : Int) ∣ a * ((y : Int) + (x : Int)) + b) := by
        intro hdiv; apply hb
        obtain ⟨ua, hua⟩ := ha; obtain ⟨ud, hud⟩ := hdiv
        refine ⟨ud - ua * ((y : Int) + (x : Int)), ?_⟩
        rw [Int.mul_sub]
        rw [hua] at hud
        have e1 : (q : Int) * (ua * ((y : Int) + (x : Int))) = (q : Int) * ua * ((y : Int) + (x : Int)) := by ac_rfl
        rw [e1]; omega
      rcases primeNat_int_dvd_mul hq hdiff with hdxy | hbad
      · obtain ⟨w, hw⟩ := hdxy
        have hw0 : w = 0 := by
          by_cases hp : 1 ≤ w
          · have := Int.mul_le_mul_of_nonneg_left hp (by omega : (0 : Int) ≤ (q : Int)); omega
          · by_cases hn : w ≤ -1
            · have := Int.mul_le_mul_of_nonneg_left hn (by omega : (0 : Int) ≤ (q : Int)); omega
            · omega
        rw [hw0, Int.mul_zero] at hw; omega
      · exact absurd hbad hnb
  · by_cases hxy : x = y
    · exact Or.inl hxy
    · by_cases hxz : x = z
      · exact Or.inr (Or.inl hxz)
      · right; right
        have hdiff_xy : (q : Int) ∣ ((y : Int) - (x : Int)) * (a * ((y : Int) + (x : Int)) + b) := by
          rw [← quad_diff_factor a b c (x : Int) (y : Int)]
          obtain ⟨u1, hu1⟩ := hx.2; obtain ⟨u2, hu2⟩ := hy.2
          exact ⟨u2 - u1, by rw [Int.mul_sub]; omega⟩
        have hdiff_xz : (q : Int) ∣ ((z : Int) - (x : Int)) * (a * ((z : Int) + (x : Int)) + b) := by
          rw [← quad_diff_factor a b c (x : Int) (z : Int)]
          obtain ⟨u1, hu1⟩ := hx.2; obtain ⟨u2, hu2⟩ := hz.2
          exact ⟨u2 - u1, by rw [Int.mul_sub]; omega⟩
        have hnd_xy : ¬((q : Int) ∣ ((y : Int) - (x : Int))) := by
          intro ⟨w, hw⟩
          have hw0 : w = 0 := by
            by_cases hp : 1 ≤ w
            · have := Int.mul_le_mul_of_nonneg_left hp (by omega : (0 : Int) ≤ (q : Int)); omega
            · by_cases hn : w ≤ -1
              · have := Int.mul_le_mul_of_nonneg_left hn (by omega : (0 : Int) ≤ (q : Int)); omega
              · omega
          rw [hw0, Int.mul_zero] at hw; omega
        have hnd_xz : ¬((q : Int) ∣ ((z : Int) - (x : Int))) := by
          intro ⟨w, hw⟩
          have hw0 : w = 0 := by
            by_cases hp : 1 ≤ w
            · have := Int.mul_le_mul_of_nonneg_left hp (by omega : (0 : Int) ≤ (q : Int)); omega
            · by_cases hn : w ≤ -1
              · have := Int.mul_le_mul_of_nonneg_left hn (by omega : (0 : Int) ≤ (q : Int)); omega
              · omega
          rw [hw0, Int.mul_zero] at hw; omega
        have h1 : (q : Int) ∣ a * ((y : Int) + (x : Int)) + b :=
          (primeNat_int_dvd_mul hq hdiff_xy).resolve_left hnd_xy
        have h2 : (q : Int) ∣ a * ((z : Int) + (x : Int)) + b :=
          (primeNat_int_dvd_mul hq hdiff_xz).resolve_left hnd_xz
        have h3 : (q : Int) ∣ a * ((z : Int) - (y : Int)) := by
          obtain ⟨u1, hu1⟩ := h1; obtain ⟨u2, hu2⟩ := h2
          refine ⟨u2 - u1, ?_⟩
          rw [Int.mul_sub, Int.mul_sub]
          rw [Int.mul_add] at hu1 hu2
          omega
        have h4 : (q : Int) ∣ ((z : Int) - (y : Int)) := (primeNat_int_dvd_mul hq h3).resolve_left ha
        obtain ⟨w, hw⟩ := h4
        have hw0 : w = 0 := by
          by_cases hp : 1 ≤ w
          · have := Int.mul_le_mul_of_nonneg_left hp (by omega : (0 : Int) ≤ (q : Int)); omega
          · by_cases hn : w ≤ -1
            · have := Int.mul_le_mul_of_nonneg_left hn (by omega : (0 : Int) ≤ (q : Int)); omega
            · omega
        rw [hw0, Int.mul_zero] at hw; omega

/-- **ELEMENTARY PRIME-POWER QUADRATIC ROOT BOUND (`quad_root_bound`):**
    For prime `q ≥ 5`, `L ≥ 1`, and primitive `(a, b, c)` (`¬(q ∣ a ∧ q ∣ b ∧ q ∣ c)`),
      `#{y < q^L : a·y² + b·y + c ≡ 0 (mod q^L)} ≤ 2 · q^(L / 2)`. -/
theorem quad_root_bound {q : Nat} (hq : PrimeNat q) (hq5 : 5 ≤ q) :
    ∀ (L : Nat), 1 ≤ L → ∀ (a b c : Int),
      ¬(((q : Int) ∣ a) ∧ ((q : Int) ∣ b) ∧ ((q : Int) ∣ c)) →
      (quadRoots q L a b c).length ≤ 2 * q ^ (L / 2) := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro hL a b c hprim
    by_cases hL1 : L = 1
    · subst hL1
      have := quadRoots_mod_q_le_two hq hprim
      simpa using this
    · have hL2 : 2 ≤ L := by omega
      have hq_dvd_qL : ((q : Int)) ∣ ((q ^ L : Nat) : Int) := by
        obtain ⟨w, hw⟩ := pow_dvd_pow_of_le q (show 1 ≤ L by omega)
        rw [Nat.pow_one] at hw
        exact ⟨(w : Int), by rw [hw, Int.natCast_mul]⟩
      -- Simple-root uniqueness: if `¬(q ∣ 2*a*y0 + b)`, at most 1 root mod `q^L` has `y % q = y0`:
      have hsimple : ∀ y0 y1 y2, y1 ∈ quadRoots q L a b c → y2 ∈ quadRoots q L a b c →
          y1 % q = y0 → y2 % q = y0 → ¬((q : Int) ∣ 2 * a * (y0 : Int) + b) → y1 = y2 := by
        intro y0 y1 y2 hy1 hy2 hm1 hm2 hns
        rw [quadRoots_mem_iff] at hy1 hy2
        have hdiff : ((q ^ L : Nat) : Int) ∣ ((y2 : Int) - (y1 : Int)) * (a * ((y2 : Int) + (y1 : Int)) + b) := by
          rw [← quad_diff_factor a b c (y1 : Int) (y2 : Int)]
          obtain ⟨u1, hu1⟩ := hy1.2; obtain ⟨u2, hu2⟩ := hy2.2
          exact ⟨u2 - u1, by rw [Int.mul_sub]; omega⟩
        have hcop : ¬((q : Int) ∣ a * ((y2 : Int) + (y1 : Int)) + b) := by
          intro hdiv; apply hns
          have hdm1 : (y1 : Int) = (q : Int) * ((y1 / q : Nat) : Int) + (y0 : Int) := by
            have := Nat.div_add_mod y1 q; rw [hm1] at this; omega
          have hdm2 : (y2 : Int) = (q : Int) * ((y2 / q : Nat) : Int) + (y0 : Int) := by
            have := Nat.div_add_mod y2 q; rw [hm2] at this; omega
          obtain ⟨u, hu⟩ := hdiv
          refine ⟨u - a * (((y2 / q : Nat) : Int) + ((y1 / q : Nat) : Int)), ?_⟩
          rw [hdm1, hdm2] at hu
          rw [Int.mul_sub]
          have e1 : a * ((q : Int) * ((y2 / q : Nat) : Int) + (y0 : Int) + ((q : Int) * ((y1 / q : Nat) : Int) + (y0 : Int))) =
              (q : Int) * (a * (((y2 / q : Nat) : Int) + ((y1 / q : Nat) : Int))) + 2 * a * (y0 : Int) := by
            rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
            have a1 : a * ((q : Int) * ((y2 / q : Nat) : Int)) = (q : Int) * (a * ((y2 / q : Nat) : Int)) := by ac_rfl
            have a2 : a * ((q : Int) * ((y1 / q : Nat) : Int)) = (q : Int) * (a * ((y1 / q : Nat) : Int)) := by ac_rfl
            have a3 : a * (y0 : Int) + a * (y0 : Int) = 2 * a * (y0 : Int) := by
              rw [show (2 : Int) * a = a + a by omega, Int.add_mul]
            rw [a1, a2]; omega
          rw [e1] at hu; omega
        have hdvd := pow_dvd_of_coprime_int hq hcop (by rwa [Int.mul_comm] at hdiff)
        obtain ⟨w, hw⟩ := hdvd
        have hw0 : w = 0 := by
          by_cases hp : 1 ≤ w
          · have := Int.mul_le_mul_of_nonneg_left hp (by omega : (0 : Int) ≤ ((q ^ L : Nat) : Int)); omega
          · by_cases hn : w ≤ -1
            · have := Int.mul_le_mul_of_nonneg_left hn (by omega : (0 : Int) ≤ ((q ^ L : Nat) : Int)); omega
            · omega
        rw [hw0, Int.mul_zero] at hw; omega
      -- Every root mod `q^L` reduces mod `q` into `quadRoots q 1 a b c`:
      have hred_mem : ∀ y ∈ quadRoots q L a b c, y % q ∈ quadRoots q 1 a b c := by
        intro y hy
        rw [quadRoots_mem_iff] at hy ⊢
        refine ⟨by simp only [Nat.pow_one]; exact Nat.mod_lt y (by omega), ?_⟩
        simp only [Nat.pow_one]
        have hqy : (q : Int) ∣ (a * (y : Int) * (y : Int) + b * (y : Int) + c) :=
          Int.dvd_trans hq_dvd_qL hy.2
        have hdm : (y : Int) = (q : Int) * ((y / q : Nat) : Int) + ((y % q : Nat) : Int) := by
          have := Nat.div_add_mod y q; omega
        obtain ⟨u, hu⟩ := hqy
        have hdiff : (q : Int) ∣ ((a * (y : Int) * (y : Int) + b * (y : Int) + c) -
            (a * ((y % q : Nat) : Int) * ((y % q : Nat) : Int) + b * ((y % q : Nat) : Int) + c)) := by
          rw [quad_diff_factor]
          refine ⟨((y / q : Nat) : Int) * (a * ((y : Int) + ((y % q : Nat) : Int)) + b), ?_⟩
          have : (y : Int) - ((y % q : Nat) : Int) = (q : Int) * ((y / q : Nat) : Int) := by omega
          rw [this, Int.mul_assoc]
        obtain ⟨v, hv⟩ := hdiff
        exact ⟨u - v, by rw [Int.mul_sub]; omega⟩
      -- Case split on whether a double root mod `q` exists!
      by_cases hdouble : ∃ y0 ∈ quadRoots q 1 a b c, (q : Int) ∣ 2 * a * (y0 : Int) + b
      · obtain ⟨y0, hy0, hderiv⟩ := hdouble
        rw [quadRoots_mem_iff] at hy0
        simp only [Nat.pow_one] at hy0
        -- `q ∤ a` (else `q ∣ b` and `q ∣ c`):
        have hna : ¬((q : Int) ∣ a) := by
          intro ⟨ua, hua⟩
          have hb_dvd : (q : Int) ∣ b := by
            obtain ⟨ud, hud⟩ := hderiv
            refine ⟨ud - 2 * ua * (y0 : Int), ?_⟩
            rw [Int.mul_sub]
            rw [hua] at hud
            have e1 : (q : Int) * (2 * ua * (y0 : Int)) = 2 * ((q : Int) * ua) * (y0 : Int) := by ac_rfl
            rw [e1]; omega
          have hc_dvd : (q : Int) ∣ c := by
            obtain ⟨ub, hub⟩ := hb_dvd; obtain ⟨uy, huy⟩ := hy0.2
            refine ⟨uy - ua * (y0 : Int) * (y0 : Int) - ub * (y0 : Int), ?_⟩
            rw [Int.mul_sub, Int.mul_sub]
            rw [hua, hub] at huy
            have e1 : (q : Int) * (ua * (y0 : Int) * (y0 : Int)) = (q : Int) * ua * (y0 : Int) * (y0 : Int) := by ac_rfl
            have e2 : (q : Int) * (ub * (y0 : Int)) = (q : Int) * ub * (y0 : Int) := by ac_rfl
            rw [e1, e2]; omega
          exact hprim ⟨⟨ua, hua⟩, hb_dvd, hc_dvd⟩
        -- Every root `y ∈ quadRoots q L a b c` has `y % q = y0`:
        have hall_y0 : ∀ y ∈ quadRoots q L a b c, y % q = y0 := by
          intro y hy
          have hym := hred_mem y hy
          rw [quadRoots_mem_iff] at hym
          simp only [Nat.pow_one] at hym
          have h4a : (q : Int) ∣ (2 * a * ((y % q : Nat) : Int) + b) * (2 * a * ((y % q : Nat) : Int) + b) := by
            have hid : (2 * a * ((y % q : Nat) : Int) + b) * (2 * a * ((y % q : Nat) : Int) + b) -
                (2 * a * (y0 : Int) + b) * (2 * a * (y0 : Int) + b) =
                4 * a * ((a * ((y % q : Nat) : Int) * ((y % q : Nat) : Int) + b * ((y % q : Nat) : Int) + c) -
                         (a * (y0 : Int) * (y0 : Int) + b * (y0 : Int) + c)) := by
              have hsq : ∀ t : Int, (2 * a * t + b) * (2 * a * t + b) = 4 * a * (a * t * t + b * t + c) + (b * b - 4 * a * c) := by
                intro t
                rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
                have e1 : 2 * a * t * (2 * a * t) = 4 * a * (a * t * t) := by
                  have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
                have e2a : b * (2 * a * t) = 2 * a * t * b := by ac_rfl
                have e2b : 4 * a * (b * t) = 2 * a * t * b + 2 * a * t * b := by
                  have h4 : (4 : Int) * a = 2 * a + 2 * a := by omega
                  rw [h4, Int.add_mul]
                  have : 2 * a * (b * t) = 2 * a * t * b := by ac_rfl
                  rw [this]
                rw [e1, e2a, e2b]; omega
              rw [hsq ((y % q : Nat) : Int), hsq (y0 : Int), Int.mul_sub]; omega
            obtain ⟨u1, hu1⟩ := hym.2; obtain ⟨u2, hu2⟩ := hy0.2; obtain ⟨ud, hud⟩ := hderiv
            refine ⟨4 * a * (u1 - u2) + ud * (2 * a * (y0 : Int) + b), ?_⟩
            have hstep : 4 * a * ((q : Int) * u1 - (q : Int) * u2) = (q : Int) * (4 * a * (u1 - u2)) := by
              rw [← Int.mul_sub]; ac_rfl
            have hstep2 : (2 * a * (y0 : Int) + b) * (2 * a * (y0 : Int) + b) =
                (q : Int) * (ud * (2 * a * (y0 : Int) + b)) := by
              calc (2 * a * (y0 : Int) + b) * (2 * a * (y0 : Int) + b)
                  = ((q : Int) * ud) * (2 * a * (y0 : Int) + b) := congrArg (· * _) hud
                _ = (q : Int) * (ud * (2 * a * (y0 : Int) + b)) := by ac_rfl
            rw [hu1, hu2] at hid
            rw [Int.mul_add (q : Int), ← hstep, ← hstep2]; omega
          have hlin : (q : Int) ∣ 2 * a * ((y % q : Nat) : Int) + b := by
            rcases primeNat_int_dvd_mul hq h4a with h1 | h1 <;> exact h1
          have hdiff : (q : Int) ∣ (2 * a) * (((y % q : Nat) : Int) - (y0 : Int)) := by
            obtain ⟨u1, hu1⟩ := hlin; obtain ⟨u2, hu2⟩ := hderiv
            refine ⟨u1 - u2, ?_⟩
            rw [Int.mul_sub, Int.mul_sub]; omega
          have hn2a : ¬((q : Int) ∣ 2 * a) := by
            intro h2a
            rcases primeNat_int_dvd_mul hq h2a with h2 | ha
            · obtain ⟨w, hw⟩ := h2
              have : w = 0 := by
                by_cases hp : 1 ≤ w
                · have := Int.mul_le_mul_of_nonneg_left hp (by omega : (0 : Int) ≤ (q : Int)); omega
                · by_cases hn : w ≤ -1
                  · have := Int.mul_le_mul_of_nonneg_left hn (by omega : (0 : Int) ≤ (q : Int)); omega
                  · omega
              rw [this, Int.mul_zero] at hw; omega
            · exact hna ha
          have hsub := (primeNat_int_dvd_mul hq hdiff).resolve_left hn2a
          obtain ⟨w, hw⟩ := hsub
          have hw0 : w = 0 := by
            by_cases hp : 1 ≤ w
            · have := Int.mul_le_mul_of_nonneg_left hp (by omega : (0 : Int) ≤ (q : Int)); omega
            · by_cases hn : w ≤ -1
              · have := Int.mul_le_mul_of_nonneg_left hn (by omega : (0 : Int) ≤ (q : Int)); omega
              · omega
          rw [hw0, Int.mul_zero] at hw; omega
        -- Substitute `y = y0 + q * z` (`z < q^(L - 1)`):
        by_cases hL2eq : L = 2
        · subst hL2eq
          -- Every root `y ∈ quadRoots q 2 a b c` maps injectively via `y / q` into `List.range q`!
          have hle : (quadRoots q 2 a b c).length ≤ (List.range q).length := by
            apply nodup_len_le_of_inj (fun y => y / q) (list_nodup_filter _ List.nodup_range)
            · intro y1 hy1 y2 hy2 hdiv
              have h1 := hall_y0 y1 hy1; have h2 := hall_y0 y2 hy2
              have d1 := Nat.div_add_mod y1 q; have d2 := Nat.div_add_mod y2 q
              rw [hdiv] at d1; omega
            · intro y hy
              change y ∈ quadRoots q 2 a b c at hy
              rw [quadRoots_mem_iff] at hy
              rw [List.mem_range]
              have hq2 : q ^ 2 = q * q := by rw [Nat.pow_succ, Nat.pow_one]
              rw [hq2] at hy
              exact Nat.div_lt_of_lt_mul hy.1
          rw [List.length_range] at hle
          have h22 : 2 / 2 = 1 := rfl
          rw [h22, Nat.pow_one]; omega
        · have hL3 : 3 ≤ L := by omega
          -- Check if `q^2 ∣ f(y0)`:
          have hf0_q2 : ((q * q : Nat) : Int) ∣ (a * (y0 : Int) * (y0 : Int) + b * (y0 : Int) + c) ∨
              ¬(((q * q : Nat) : Int) ∣ (a * (y0 : Int) * (y0 : Int) + b * (y0 : Int) + c)) :=
            Classical.em _
          obtain ⟨b', hb'⟩ := hderiv
          have hexp_shift : ∀ z : Nat,
              a * ((y0 + q * z : Nat) : Int) * ((y0 + q * z : Nat) : Int) + b * ((y0 + q * z : Nat) : Int) + c =
              (a * (y0 : Int) * (y0 : Int) + b * (y0 : Int) + c) +
              ((q * q : Nat) : Int) * (a * (z : Int) * (z : Int) + b' * (z : Int)) := by
            intro z
            rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
            rw [Int.mul_add a, Int.add_mul, Int.mul_add (a * (y0 : Int)), Int.mul_add (a * ((q : Int) * (z : Int))),
                Int.mul_add b, Int.mul_add ((q : Int) * (q : Int))]
            have e1 : a * ((q : Int) * (z : Int)) * ((q : Int) * (z : Int)) =
                (q : Int) * (q : Int) * (a * (z : Int) * (z : Int)) := by ac_rfl
            have e2 : a * (y0 : Int) * ((q : Int) * (z : Int)) + a * ((q : Int) * (z : Int)) * (y0 : Int) +
                b * ((q : Int) * (z : Int)) = (q : Int) * (q : Int) * (b' * (z : Int)) := by
              have hmid : a * (y0 : Int) * ((q : Int) * (z : Int)) + a * ((q : Int) * (z : Int)) * (y0 : Int) +
                  b * ((q : Int) * (z : Int)) = (2 * a * (y0 : Int) + b) * ((q : Int) * (z : Int)) := by
                rw [Int.add_mul]
                have t1 : 2 * a * (y0 : Int) * ((q : Int) * (z : Int)) =
                    a * (y0 : Int) * ((q : Int) * (z : Int)) + a * ((q : Int) * (z : Int)) * (y0 : Int) := by
                  have h2 : (2 : Int) * a = a + a := by omega
                  rw [h2, Int.add_mul, Int.add_mul]
                  have : a * ((q : Int) * (z : Int)) * (y0 : Int) = a * (y0 : Int) * ((q : Int) * (z : Int)) := by ac_rfl
                  rw [this]
                rw [t1]
              rw [hmid, hb']; ac_rfl
            rw [e1]; omega
          rcases hf0_q2 with ⟨c', hc'⟩ | hnf0
          · -- `f(y0) = q^2 * c'`: every `y = y0 + q * z` satisfies `z % q^(L-2) ∈ quadRoots q (L-2) a b' c'`!
            have hqL_split : q ^ L = (q * q) * q ^ (L - 2) := by
              rw [show q * q = q ^ 2 by rw [Nat.pow_succ, Nat.pow_one], ← Nat.pow_add,
                  show 2 + (L - 2) = L by omega]
            let sub := quadRoots q (L - 2) a b' c'
            let tgt := sub.flatMap (fun z0 => (List.range q).map (fun w => (z0, w)))
            have htgt_len : tgt.length = sub.length * q := by
              have hfl : ∀ (l : List Nat), (l.flatMap (fun z0 => (List.range q).map (fun w => (z0, w)))).length =
                  l.length * q := by
                intro l; induction l with
                | nil => simp
                | cons _ t iht =>
                  simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, List.length_cons, iht]
                  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
              exact hfl sub
            have hle_tgt : (quadRoots q L a b c).length ≤ tgt.length := by
              apply nodup_len_le_of_inj (fun y => ((y / q) % q ^ (L - 2), (y / q) / q ^ (L - 2)))
                (list_nodup_filter _ List.nodup_range)
              · intro y1 hy1 y2 hy2 heq
                injection heq with hmod hdiv
                have hz_eq : y1 / q = y2 / q := by
                  have d1 := Nat.div_add_mod (y1 / q) (q ^ (L - 2))
                  have d2 := Nat.div_add_mod (y2 / q) (q ^ (L - 2))
                  rw [hdiv, hmod] at d1; omega
                have hm1 := hall_y0 y1 hy1; have hm2 := hall_y0 y2 hy2
                have e1 := Nat.div_add_mod y1 q; have e2 := Nat.div_add_mod y2 q
                rw [hz_eq, hm1] at e1; omega
              · intro y hy
                change y ∈ quadRoots q L a b c at hy
                have hmy := hall_y0 y hy
                rw [quadRoots_mem_iff] at hy
                have hy_eq : y = y0 + q * (y / q) := by
                  have := Nat.div_add_mod y q; omega
                have hz_lt : y / q < q ^ (L - 1) := by
                  have h1 : q ^ L = q * q ^ (L - 1) := by
                    calc q ^ L = q ^ ((L - 1) + 1) := congrArg (q ^ ·) (by omega)
                      _ = q ^ (L - 1) * q := Nat.pow_succ q (L - 1)
                      _ = q * q ^ (L - 1) := Nat.mul_comm _ _
                  rw [h1] at hy
                  exact Nat.div_lt_of_lt_mul hy.1
                have hw_lt : (y / q) / q ^ (L - 2) < q := by
                  have h1 : q ^ (L - 1) = q ^ (L - 2) * q := by
                    calc q ^ (L - 1) = q ^ ((L - 2) + 1) := congrArg (q ^ ·) (by omega)
                      _ = q ^ (L - 2) * q := Nat.pow_succ q (L - 2)
                  rw [h1] at hz_lt
                  exact Nat.div_lt_of_lt_mul hz_lt
                have hdiv_z : ((q ^ (L - 2) : Nat) : Int) ∣ (a * ((y / q : Nat) : Int) * ((y / q : Nat) : Int) +
                    b' * ((y / q : Nat) : Int) + c') := by
                  have hy2 := hy.2
                  rw [hy_eq, hexp_shift (y / q), hc', hqL_split, Int.natCast_mul] at hy2
                  have hfac : ((q * q : Nat) : Int) * c' + ((q * q : Nat) : Int) * (a * ((y / q : Nat) : Int) * ((y / q : Nat) : Int) + b' * ((y / q : Nat) : Int)) =
                      ((q * q : Nat) : Int) * (a * ((y / q : Nat) : Int) * ((y / q : Nat) : Int) + b' * ((y / q : Nat) : Int) + c') := by
                    rw [← Int.mul_add]; congr 1; omega
                  rw [hfac] at hy2
                  obtain ⟨u, hu⟩ := hy2
                  refine ⟨u, ?_⟩
                  have hq2_pos : (0 : Int) < ((q * q : Nat) : Int) := by
                    have : 0 < q * q := Nat.mul_pos (by omega) (by omega); omega
                  have hmul_eq : ((q * q : Nat) : Int) * (a * ((y / q : Nat) : Int) * ((y / q : Nat) : Int) + b' * ((y / q : Nat) : Int) + c') =
                      ((q * q : Nat) : Int) * (((q ^ (L - 2) : Nat) : Int) * u) := by
                    rw [hu, Int.mul_assoc]
                  exact Int.eq_of_mul_eq_mul_left (by omega : ((q * q : Nat) : Int) ≠ 0) hmul_eq
                have hz0_mem : (y / q) % q ^ (L - 2) ∈ sub := by
                  simp only [sub, quadRoots_mem_iff]
                  refine ⟨Nat.mod_lt _ (Nat.pow_pos (by omega)), ?_⟩
                  have hdm_z : ((y / q : Nat) : Int) = ((q ^ (L - 2) : Nat) : Int) * (((y / q) / q ^ (L - 2) : Nat) : Int) +
                      (((y / q) % q ^ (L - 2) : Nat) : Int) := by
                    have := Nat.div_add_mod (y / q) (q ^ (L - 2)); omega
                  have hdiff : ((q ^ (L - 2) : Nat) : Int) ∣
                      ((a * ((y / q : Nat) : Int) * ((y / q : Nat) : Int) + b' * ((y / q : Nat) : Int) + c') -
                       (a * (((y / q) % q ^ (L - 2) : Nat) : Int) * (((y / q) % q ^ (L - 2) : Nat) : Int) +
                        b' * (((y / q) % q ^ (L - 2) : Nat) : Int) + c')) := by
                    rw [quad_diff_factor]
                    refine ⟨(((y / q) / q ^ (L - 2) : Nat) : Int) *
                      (a * (((y / q : Nat) : Int) + (((y / q) % q ^ (L - 2) : Nat) : Int)) + b'), ?_⟩
                    have : ((y / q : Nat) : Int) - (((y / q) % q ^ (L - 2) : Nat) : Int) =
                        ((q ^ (L - 2) : Nat) : Int) * (((y / q) / q ^ (L - 2) : Nat) : Int) := by omega
                    rw [this, Int.mul_assoc]
                  obtain ⟨u1, hu1⟩ := hdiv_z; obtain ⟨u2, hu2⟩ := hdiff
                  exact ⟨u1 - u2, by rw [Int.mul_sub]; omega⟩
                simp only [tgt, List.mem_flatMap, List.mem_map, List.mem_range]
                exact ⟨(y / q) % q ^ (L - 2), hz0_mem, (y / q) / q ^ (L - 2), hw_lt, rfl⟩
            have hih := ih (L - 2) (by omega) (by omega) a b' c' (fun h => hna h.1)
            have hstep : sub.length * q ≤ (2 * q ^ ((L - 2) / 2)) * q := Nat.mul_le_mul_right q hih
            have heq_pow : (2 * q ^ ((L - 2) / 2)) * q = 2 * q ^ (L / 2) := by
              rw [Nat.mul_assoc, ← Nat.pow_succ]; congr 2; omega
            rw [htgt_len] at hle_tgt; omega
          · -- `q^2 ∤ f(y0)`: ZERO roots mod `q^L`!
            have hnil : quadRoots q L a b c = [] := by
              cases hqr : quadRoots q L a b c with
              | nil => rfl
              | cons y _ =>
                exfalso
                have hy : y ∈ quadRoots q L a b c := by rw [hqr]; exact List.mem_cons_self ..
                have hmy := hall_y0 y hy
                rw [quadRoots_mem_iff] at hy
                have hy_eq : y = y0 + q * (y / q) := by
                  have := Nat.div_add_mod y q; omega
                have hq2_dvd_qL : ((q * q : Nat) : Int) ∣ ((q ^ L : Nat) : Int) := by
                  have h1 := pow_dvd_pow_of_le q (show 2 ≤ L by omega)
                  rw [Nat.pow_succ, Nat.pow_one] at h1
                  obtain ⟨w, hw⟩ := h1
                  exact ⟨(w : Int), by rw [hw, Int.natCast_mul]⟩
                have hdiv2 := Int.dvd_trans hq2_dvd_qL hy.2
                rw [hy_eq, hexp_shift (y / q)] at hdiv2
                apply hnf0
                obtain ⟨u, hu⟩ := hdiv2
                exact ⟨u - (a * ((y / q : Nat) : Int) * ((y / q : Nat) : Int) + b' * ((y / q : Nat) : Int)),
                       by rw [Int.mul_sub]; omega⟩
            rw [hnil]; simp
      · -- No double root mod `q`: map `y ↦ y % q` is INJECTIVE into `quadRoots q 1 a b c`!
        have hle2 : (quadRoots q L a b c).length ≤ (quadRoots q 1 a b c).length := by
          apply nodup_len_le_of_inj (fun y => y % q) (list_nodup_filter _ List.nodup_range)
          · intro y1 hy1 y2 hy2 hm
            have hns : ¬((q : Int) ∣ 2 * a * ((y1 % q : Nat) : Int) + b) := fun hd =>
              hdouble ⟨y1 % q, hred_mem y1 hy1, hd⟩
            exact hsimple (y1 % q) y1 y2 hy1 hy2 rfl hm.symm hns
          · exact hred_mem
        have h1 := quadRoots_mod_q_le_two hq hprim
        have hqp : 1 ≤ q ^ (L / 2) := Nat.pow_pos (by omega)
        have h2 : 2 ≤ 2 * q ^ (L / 2) := by omega
        omega

/-! ### Block C3: Pure `QC` Cauchy–Schwarz & Weyl Differencing (`weyl_quad_sum_bound`) -/

private theorem ratQ_two_mul_le_sq_sum (a b : RatQ) (n : Nat) :
    (RatQ.ofNat 2 * RatQ.ofNat n) * (a * b) ≤
      (RatQ.ofNat n * RatQ.ofNat n) * (a * a) + b * b := by
  have hsq : (0 : RatQ) ≤ (RatQ.ofNat n * a - b) * (RatQ.ofNat n * a - b) :=
    RatQ.sq_nonneg _
  have hexp : (RatQ.ofNat n * a - b) * (RatQ.ofNat n * a - b) =
      ((RatQ.ofNat n * RatQ.ofNat n) * (a * a) + b * b) -
      (RatQ.ofNat 2 * RatQ.ofNat n) * (a * b) := by
    rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub]
    have e1 : RatQ.ofNat n * a * (RatQ.ofNat n * a) = (RatQ.ofNat n * RatQ.ofNat n) * (a * a) := by ac_rfl
    have e2 : RatQ.ofNat n * a * b + b * (RatQ.ofNat n * a) = (RatQ.ofNat 2 * RatQ.ofNat n) * (a * b) := by
      have h2 : RatQ.ofNat 2 = 1 + 1 := by
        rw [show (2 : Nat) = 1 + 1 from rfl, RatQ.ofNat_add, RatQ.ofNat_one]
      rw [h2, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul]
      have t1 : RatQ.ofNat n * (a * b) = RatQ.ofNat n * a * b := by ac_rfl
      have t2 : b * (RatQ.ofNat n * a) = RatQ.ofNat n * a * b := by ac_rfl
      rw [t1, t2]
    rw [e1, ← e2]
    simp only [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
    ac_rfl
  rw [hexp, RatQ.sub_nonneg] at hsq
  exact hsq

/-- **Pure `QC` Cauchy–Schwarz Inequality (zero `Real`, zero division!):**
    `normSq (sumList l) ≤ l.length · sumRat (l.map normSq)`. -/
theorem cauchy_schwarz_QC (l : List QC) :
    normSq (sumList l) ≤ RatQ.ofNat l.length * sumRat (l.map normSq) := by
  induction l with
  | nil =>
    simp only [sumList, List.length_nil, List.map_nil, sumRat, RatQ.ofNat_zero, RatQ.zero_mul]
    unfold normSq
    change (0 : RatQ) * 0 + 0 * 0 ≤ 0
    rw [RatQ.mul_zero, RatQ.add_zero]
    exact RatQ.le_refl 0
  | cons z zs ih =>
    simp only [sumList, List.length_cons, List.map_cons, sumRat]
    cases hzs : zs.length with
    | zero =>
      have hnil : zs = [] := List.eq_nil_of_length_eq_zero hzs
      subst hnil
      simp only [sumList, QC.add_zero, List.map_nil, sumRat, RatQ.add_zero,
          Nat.zero_add, RatQ.ofNat_one, RatQ.one_mul]
      exact RatQ.le_refl _
    | succ m =>
      let n := m + 1
      have hn_pos : (0 : RatQ) < RatQ.ofNat n := RatQ.ofNat_pos (by omega)
      have hzs_len : zs.length = n := hzs
      let S := sumList zs
      -- Show `n * normSq (z + S) ≤ n * ((n + 1) * (normSq z + sumRat (zs.map normSq)))`:
      have hre := ratQ_two_mul_le_sq_sum z.re S.re n
      have him := ratQ_two_mul_le_sq_sum z.im S.im n
      have hcross := RatQ.add_le_add hre him
      have hstep1 : RatQ.ofNat n * normSq (z + S) ≤
          RatQ.ofNat (n + 1) * (RatQ.ofNat n * normSq z + normSq S) := by
        have hLHS : RatQ.ofNat n * normSq (z + S) =
            RatQ.ofNat n * normSq z + RatQ.ofNat n * normSq S +
            ((RatQ.ofNat 2 * RatQ.ofNat n) * (z.re * S.re) + (RatQ.ofNat 2 * RatQ.ofNat n) * (z.im * S.im)) := by
          unfold normSq
          simp only [QC.add_re, QC.add_im]
          rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.add_mul, RatQ.mul_add, RatQ.mul_add,
              RatQ.mul_add, RatQ.mul_add, RatQ.mul_add, RatQ.mul_add, RatQ.mul_add, RatQ.mul_add,
              RatQ.mul_add, RatQ.mul_add, RatQ.mul_add]
          have h2 : RatQ.ofNat 2 = 1 + 1 := by
            rw [show (2 : Nat) = 1 + 1 from rfl, RatQ.ofNat_add, RatQ.ofNat_one]
          rw [h2, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul, RatQ.add_mul]
          have e1 : RatQ.ofNat n * (S.re * z.re) = RatQ.ofNat n * (z.re * S.re) := by ac_rfl
          have e2 : RatQ.ofNat n * (S.im * z.im) = RatQ.ofNat n * (z.im * S.im) := by ac_rfl
          rw [e1, e2]; ac_rfl
        have hRHS : RatQ.ofNat (n + 1) * (RatQ.ofNat n * normSq z + normSq S) =
            RatQ.ofNat n * normSq z + RatQ.ofNat n * normSq S +
            ((RatQ.ofNat n * RatQ.ofNat n) * (z.re * z.re) + S.re * S.re +
             ((RatQ.ofNat n * RatQ.ofNat n) * (z.im * z.im) + S.im * S.im)) := by
          rw [RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul, RatQ.mul_add]
          unfold normSq
          rw [RatQ.mul_add, RatQ.mul_add, RatQ.mul_add]
          have e1 : RatQ.ofNat n * (RatQ.ofNat n * (z.re * z.re)) = (RatQ.ofNat n * RatQ.ofNat n) * (z.re * z.re) := by ac_rfl
          have e2 : RatQ.ofNat n * (RatQ.ofNat n * (z.im * z.im)) = (RatQ.ofNat n * RatQ.ofNat n) * (z.im * z.im) := by ac_rfl
          rw [e1, e2]; ac_rfl
        rw [hLHS, hRHS]
        exact RatQ.add_le_add (RatQ.le_refl _) hcross
      have hstep2 : RatQ.ofNat (n + 1) * (RatQ.ofNat n * normSq z + normSq S) ≤
          RatQ.ofNat n * (RatQ.ofNat (n + 1) * (normSq z + sumRat (zs.map normSq))) := by
        rw [hzs_len] at ih
        have h1 := RatQ.add_le_add (RatQ.le_refl (RatQ.ofNat n * normSq z)) ih
        have h2 := RatQ.mul_le_mul_of_nonneg_left h1 (RatQ.ofNat_nonneg (n + 1))
        have hEq : RatQ.ofNat (n + 1) * (RatQ.ofNat n * normSq z + RatQ.ofNat n * sumRat (zs.map normSq)) =
            RatQ.ofNat n * (RatQ.ofNat (n + 1) * (normSq z + sumRat (zs.map normSq))) := by
          rw [← RatQ.mul_add (RatQ.ofNat n)]; ac_rfl
        rwa [hEq] at h2
      have hcomb := RatQ.le_trans hstep1 hstep2
      have hinv := RatQ.mul_le_mul_of_nonneg_left hcomb (RatQ.le_of_lt (RatQ.inv_pos hn_pos))
      rw [← RatQ.mul_assoc, ← RatQ.mul_assoc, RatQ.inv_mul_cancel _ (RatQ.ofNat_ne_zero (by omega)),
          RatQ.one_mul, RatQ.one_mul] at hinv
      exact hinv

/-- Cyclic-shift invariance of `sumList` over `List.range N`. -/
private theorem sumList_cyclic_shift (N y2 : Nat) (hy2 : y2 < N) (f : Nat → QC) :
    sumList ((List.range N).map f) =
      sumList ((List.range N).map (fun h => f ((y2 + h) % N))) := by
  have h1 : List.range N = List.range y2 ++ (List.range (N - y2)).map (fun j => y2 + j) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_range, List.getElem_append]
      simp only [List.length_range] at *
      split
      · simp
      · simp; omega
  have h2 : List.range N = List.range (N - y2) ++ (List.range y2).map (fun j => (N - y2) + j) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      rw [List.getElem_range, List.getElem_append]
      simp only [List.length_range] at *
      split
      · simp
      · simp; omega
  have hL : sumList ((List.range N).map f) =
      sumList ((List.range y2).map f) + sumList (((List.range (N - y2)).map (fun j => y2 + j)).map f) := by
    calc sumList ((List.range N).map f)
        = sumList ((List.range y2 ++ (List.range (N - y2)).map (fun j => y2 + j)).map f) := by rw [h1]
      _ = _ := by rw [List.map_append, QC.sumList_append]
  have hR : sumList ((List.range N).map (fun h => f ((y2 + h) % N))) =
      sumList ((List.range (N - y2)).map (fun h => f ((y2 + h) % N))) +
      sumList (((List.range y2).map (fun j => (N - y2) + j)).map (fun h => f ((y2 + h) % N))) := by
    calc sumList ((List.range N).map (fun h => f ((y2 + h) % N)))
        = sumList ((List.range (N - y2) ++ (List.range y2).map (fun j => (N - y2) + j)).map (fun h => f ((y2 + h) % N))) := by rw [h2]
      _ = _ := by rw [List.map_append, QC.sumList_append]
  have hA : (List.range (N - y2)).map (fun h => f ((y2 + h) % N)) =
      ((List.range (N - y2)).map (fun j => y2 + j)).map f := by
    rw [List.map_map]
    apply List.map_congr_left; intro j hj
    have := List.mem_range.mp hj
    simp only [Function.comp, Nat.mod_eq_of_lt (by omega : y2 + j < N)]
  have hB : ((List.range y2).map (fun j => (N - y2) + j)).map (fun h => f ((y2 + h) % N)) =
      (List.range y2).map f := by
    rw [List.map_map]
    apply List.map_congr_left; intro j hj
    have := List.mem_range.mp hj
    simp only [Function.comp, show y2 + (N - y2 + j) = N + j by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : j < N)]
  rw [hL, hR, hA, hB, QC.add_comm]

/-- Swap order of double `sumList`. -/
private theorem sumList_swap_QC {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → QC) :
    sumList (l1.map (fun a => sumList (l2.map (fun b => f a b)))) =
      sumList (l2.map (fun b => sumList (l1.map (fun a => f a b)))) := by
  induction l1 with
  | nil =>
    simp only [List.map_nil, sumList]
    have h0 : ∀ l : List β, sumList (l.map (fun _ => (0 : QC))) = 0 := by
      intro l; induction l with | nil => rfl | cons _ t iht => simp [sumList, iht, QC.zero_add]
    exact (h0 l2).symm
  | cons a t ih =>
    simp only [List.map_cons, sumList, ih]
    have hadd : ∀ (l : List β) (g1 g2 : β → QC),
        sumList (l.map (fun b => g1 b + g2 b)) = sumList (l.map g1) + sumList (l.map g2) := by
      intro l g1 g2; induction l with
      | nil => simp [sumList, QC.add_zero]
      | cons b r ihr => simp only [List.map_cons, sumList, ihr]; ac_rfl
    exact (hadd l2 (fun b => f a b) (fun b => sumList (t.map (fun x => f x b)))).symm

/-- Conjugate distributes over `sumList`. -/
private theorem conj_sumList (l : List QC) : conj (sumList l) = sumList (l.map conj) := by
  induction l with
  | nil =>
    apply QC.ext
    · rfl
    · change -(0 : RatQ) = 0
      rw [← RatQ.zero_add (-(0 : RatQ)), RatQ.add_neg_cancel]
  | cons a t ih =>
    simp only [List.map_cons, sumList, ← ih]
    apply QC.ext
    · rfl
    · simp only [QC.conj, QC.add_im, RatQ.neg_add]

/-- **UNIFIED WEYL DIFFERENCING BOUND (`weyl_quad_sum_bound`) IN PURE `QC`:**
    For odd `N ≥ 1`, `M = d * N`, approximate `M`-th root `ζ` (`ζN := pow ζ d`),
    ANY `c1, c2 : Int`, and `D_bad ≥ #{h < N : (c2 * h) % N = 0}`:
      `normSq (∑_{y < N} ζN^(c1·y + c2·tri y)) ≤ D_bad·N + 64·M³·(|c1| + |c2| + 1)·N² / L`. -/
theorem weyl_quad_sum_bound {M L N d : Nat} {ζ : QC}
    (hN : 1 ≤ N) (hN_odd : N % 2 = 1) (hd : 1 ≤ d) (hM_eq : M = d * N) (hLpos : 0 < L)
    (hns : normSq ζ = 1)
    (hM_err : NormLe (pow ζ M - 1) (RatQ.ofNat (4 * M) / RatQ.ofNat L))
    (hchord : ∀ a, 1 ≤ a → a < M →
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (Nat.min a (M - a)) / RatQ.ofNat M) *
        (RatQ.ofNat (Nat.min a (M - a)) / RatQ.ofNat M)) ≤ normSq (pow ζ a - 1))
    (c1 c2 : Int) (D_bad : Nat)
    (hD_bad : ((List.range N).filter (fun h : Nat => ((c2 * (h : Int)) % (N : Int)) == 0)).length ≤ D_bad)
    (hL_big : 512 * M * M * M * (c2.natAbs * N + 1) ≤ L) :
    let ζN := pow ζ d
    let I := sumList ((List.range N).map (fun y : Nat => zpow ζN (c1 * (y : Int) + c2 * (tri y : Int))))
    normSq I ≤ RatQ.ofNat (D_bad * N) +
      RatQ.ofNat (64 * M * M * M * (c1.natAbs + c2.natAbs + 1) * N * N) / RatQ.ofNat L := by
  intro ζN I
  obtain ⟨hζN_ns, _, hmulN, _⟩ := divisor_root_props hN hd hM_eq hns hM_err hchord hLpos
  have hN_le_M : N ≤ M := by
    rw [hM_eq]; exact Nat.le_mul_of_pos_left N hd
  let g : Nat → QC := fun y => zpow ζN (c1 * (y : Int) + c2 * (tri y : Int))
  -- Step 1: `I * conj I = ∑_{y2 < N} ∑_{h < N} g ((y2 + h) % N) * conj (g y2)`:
  have hI_sq : I * conj I = sumList ((List.range N).map (fun y2 =>
      sumList ((List.range N).map (fun h => g ((y2 + h) % N) * conj (g y2))))) := by
    have hmul_sum : I * conj I = sumList ((List.range N).map (fun y2 =>
        sumList ((List.range N).map (fun y1 => g y1 * conj (g y2))))) := by
      have hc : conj I = sumList ((List.range N).map (fun y2 => conj (g y2))) := by
        simp only [I, conj_sumList, List.map_map]; rfl
      rw [hc, QC.sumList_mul_left]
      have h1 : ∀ l : List Nat,
          sumList (l.map (fun y2 => I * conj (g y2))) =
          sumList (l.map (fun y2 => sumList ((List.range N).map (fun y1 => g y1 * conj (g y2))))) := by
        intro l; congr 1; apply List.map_congr_left; intro y2 _
        simp only [I, QC.sumList_mul_right, List.map_map]; rfl
      have h2 : ((List.range N).map (fun y2 => conj (g y2))).map (fun w => I * w) =
          (List.range N).map (fun y2 => I * conj (g y2)) := by rw [List.map_map]; rfl
      rw [h2, h1]
    rw [hmul_sum]
    congr 1; apply List.map_congr_left; intro y2 hy2
    exact sumList_cyclic_shift N y2 (List.mem_range.mp hy2) (fun y1 => g y1 * conj (g y2))
  -- Step 2: Compare `g ((y2 + h) % N) * conj (g y2)` against `main(y2, h) = zpow ζN (c1*h + c2*tri h) * zpow ζN ((c2*h)*y2)`:
  let mainTerm : Nat → Nat → QC := fun y2 h =>
    zpow ζN (c1 * (h : Int) + c2 * (tri h : Int)) * zpow ζN ((c2 * (h : Int)) * (y2 : Int))
  let eps_shift : RatQ := RatQ.ofNat (4 * M * (c1.natAbs + 2 * N * c2.natAbs)) / RatQ.ofNat L
  have heps_shift_nn : (0 : RatQ) ≤ eps_shift :=
    RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos)
  have hshift_err : ∀ y2 ∈ List.range N, ∀ h ∈ List.range N,
      NormLe (g ((y2 + h) % N) * conj (g y2) - mainTerm y2 h) eps_shift := by
    intro y2 hy2 h hh
    have hy2_lt := List.mem_range.mp hy2
    have hh_lt := List.mem_range.mp hh
    have hprod_lhs : g ((y2 + h) % N) * conj (g y2) =
        zpow ζN ((c1 * (((y2 + h) % N : Nat) : Int) + c2 * (tri ((y2 + h) % N) : Int)) -
                 (c1 * (y2 : Int) + c2 * (tri y2 : Int))) := by
      simp only [g]
      rw [← QC.zpow_neg, ← QC.zpow_add hζN_ns, ← Int.sub_eq_add_neg]
    have hprod_rhs : mainTerm y2 h =
        zpow ζN (c1 * (h : Int) + c2 * (tri h : Int) + (c2 * (h : Int)) * (y2 : Int)) := by
      simp only [mainTerm]
      rw [← QC.zpow_add hζN_ns]
    let eL : Int := (c1 * (((y2 + h) % N : Nat) : Int) + c2 * (tri ((y2 + h) % N) : Int)) -
                    (c1 * (y2 : Int) + c2 * (tri y2 : Int))
    let eR : Int := c1 * (h : Int) + c2 * (tri h : Int) + (c2 * (h : Int)) * (y2 : Int)
    -- Show `eL - eR = K * N` with `K.natAbs ≤ c1.natAbs + 2 * N * c2.natAbs`:
    have hexp_diff : ∃ K : Int, eL - eR = K * (N : Int) ∧ K.natAbs ≤ c1.natAbs + 2 * N * c2.natAbs := by
      by_cases hlt : y2 + h < N
      · refine ⟨0, ?_, Nat.zero_le _⟩
        have hm : (y2 + h) % N = y2 + h := Nat.mod_eq_of_lt hlt
        simp only [eL, eR, hm, tri_add, Int.natCast_add, Int.natCast_mul, Int.zero_mul]
        rw [Int.mul_add, Int.mul_add, Int.mul_add]
        have e1 : c2 * ((y2 : Int) * (h : Int)) = c2 * (h : Int) * (y2 : Int) := by ac_rfl
        rw [e1]; omega
      · let y1 := y2 + h - N
        have hm : (y2 + h) % N = y1 := by
          have heq : y2 + h = N + y1 := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have htri_y1 : tri (y2 + h) = tri y1 + tri N + y1 * N := by
          have heq : y2 + h = y1 + N := by omega
          rw [heq, tri_add]
        have htri_N_eq : tri N = ((N - 1) / 2) * N := by
          have h1 := tri_two_mul N
          have h2 : N - 1 = 2 * ((N - 1) / 2) := by omega
          rw [h2] at h1
          have h3 : N * (2 * ((N - 1) / 2)) = 2 * (((N - 1) / 2) * N) := by ac_rfl
          omega
        let K : Int := -c1 - c2 * ((((N - 1) / 2 + y1 : Nat) : Int))
        refine ⟨K, ?_, ?_⟩
        · have hy1_int : (y1 : Int) - (y2 : Int) - (h : Int) = -(N : Int) := by omega
          have htri_diff : (tri y1 : Int) - (tri y2 : Int) - ((tri h : Int) + (h : Int) * (y2 : Int)) =
              -((((N - 1) / 2 + y1 : Nat) : Int) * (N : Int)) := by
            have hta := tri_add y2 h
            rw [htri_y1, htri_N_eq] at hta
            have hc := congrArg (fun x : Nat => (x : Int)) hta
            simp only [Int.natCast_add, Int.natCast_mul] at hc
            rw [Int.natCast_add, Int.add_mul, Int.mul_comm (h : Int) (y2 : Int)]
            omega
          simp only [eL, eR, hm, K]
          have h1 : c1 * (y1 : Int) - c1 * (y2 : Int) - c1 * (h : Int) = (-c1) * (N : Int) := by
            rw [← Int.mul_sub, ← Int.mul_sub, hy1_int, Int.mul_neg, Int.neg_mul]
          have h2 : c2 * (tri y1 : Int) - c2 * (tri y2 : Int) - c2 * (tri h : Int) - c2 * (h : Int) * (y2 : Int) =
              -(c2 * (((N - 1) / 2 + y1 : Nat) : Int) * (N : Int)) := by
            have e0 : c2 * (h : Int) * (y2 : Int) = c2 * ((h : Int) * (y2 : Int)) := by ac_rfl
            rw [e0, ← Int.mul_sub, ← Int.mul_sub, ← Int.mul_sub,
                show (tri y1 : Int) - (tri y2 : Int) - (tri h : Int) - (h : Int) * (y2 : Int) =
                  (tri y1 : Int) - (tri y2 : Int) - ((tri h : Int) + (h : Int) * (y2 : Int)) by omega,
                htri_diff, Int.mul_neg, Int.mul_assoc]
          rw [Int.sub_mul]; omega
        · have htri_le : (N - 1) / 2 + y1 ≤ 2 * N := by omega
          have h1 : K.natAbs ≤ (-c1).natAbs + (-(c2 * ((((N - 1) / 2 + y1 : Nat) : Int)))).natAbs := by
            have hK : K = (-c1) + (-(c2 * ((((N - 1) / 2 + y1 : Nat) : Int)))) := by simp only [K]; omega
            rw [hK]; exact Int.natAbs_add_le _ _
          rw [Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at h1
          have h2 : c2.natAbs * ((N - 1) / 2 + y1) ≤ 2 * N * c2.natAbs := by
            rw [Nat.mul_comm (2 * N)]; exact Nat.mul_le_mul_left _ htri_le
          omega
    obtain ⟨K, hK_eq, hK_bd⟩ := hexp_diff
    rw [hprod_lhs, hprod_rhs]
    have hfac : zpow ζN eL - zpow ζN eR = zpow ζN eR * (zpow ζN (K * (N : Int)) - 1) := by
      rw [QC.mul_sub, QC.mul_one, ← QC.zpow_add hζN_ns, show eR + K * (N : Int) = eL by omega]
    rw [hfac]
    have h1 := QC.normLe_of_normSq_one (QC.normSq_zpow_one hζN_ns eR)
    have h2 := hmulN K
    have hm := QC.normLe_mul h1 h2
    rw [RatQ.one_mul] at hm
    apply QC.normLe_mono hm
    apply RatQ.div_le_div_of_pos _ (RatQ.ofNat_pos hLpos)
    rw [RatQ.ofNat_le_iff]
    exact Nat.mul_le_mul_left (4 * M) hK_bd
  -- Step 3: Bound `mainSum := ∑_{h < N} zpow ζN (c1*h + c2*tri h) * ∑_{y2 < N} zpow ζN ((c2*h)*y2)`:
  let mainSum : QC := sumList ((List.range N).map (fun h : Nat =>
    zpow ζN (c1 * (h : Int) + c2 * (tri h : Int)) *
    sumList ((List.range N).map (fun y2 : Nat => zpow ζN ((c2 * (h : Int)) * (y2 : Int))))))
  have hdiff_total : NormLe (I * conj I - mainSum) (RatQ.ofNat (N * N) * eps_shift) := by
    have hmain_eq : mainSum = sumList ((List.range N).map (fun y2 =>
        sumList ((List.range N).map (fun h => mainTerm y2 h)))) := by
      rw [sumList_swap_QC]
      simp only [mainSum]
      congr 1; apply List.map_congr_left; intro h _
      simp only [mainTerm, QC.sumList_mul_left, List.map_map]; rfl
    rw [hI_sq, hmain_eq]
    have hsub_sum : ∀ (l : List Nat) (f1 f2 : Nat → QC),
        sumList (l.map f1) - sumList (l.map f2) = sumList (l.map (fun x => f1 x - f2 x)) := by
      intro l f1 f2; induction l with
      | nil => apply QC.ext <;> simp [sumList, RatQ.sub_self]
      | cons u t ih =>
        simp only [List.map_cons, sumList, ← ih]
        apply QC.ext <;> simp only [QC.sub_re, QC.sub_im, QC.add_re, QC.add_im, RatQ.sub_eq_add_neg, RatQ.neg_add] <;> ac_rfl
    rw [hsub_sum]
    have houter := QC.normLe_sumList_const (List.range N)
      (fun y2 => sumList ((List.range N).map (fun h => g ((y2 + h) % N) * conj (g y2))) -
                 sumList ((List.range N).map (fun h => mainTerm y2 h)))
      (RatQ.ofNat N * eps_shift)
      (RatQ.mul_nonneg (RatQ.ofNat_nonneg N) heps_shift_nn)
      (by
        intro y2 hy2
        rw [hsub_sum]
        have hinner := QC.normLe_sumList_const (List.range N)
          (fun h => g ((y2 + h) % N) * conj (g y2) - mainTerm y2 h) eps_shift
          heps_shift_nn
          (fun h hh => hshift_err y2 hy2 h hh)
        rwa [List.length_range] at hinner)
    rw [List.length_range, ← RatQ.mul_assoc, ← RatQ.ofNat_mul] at houter
    exact houter
  -- Step 4: Bound `NormLe mainSum (D_bad * N + N * (32 * M^2 * (c2.natAbs * N) / L))`:
  let eps_geom : RatQ := RatQ.ofNat (32 * M * M * (c2.natAbs * N)) / RatQ.ofNat L
  have hmain_bd : NormLe mainSum (RatQ.ofNat (D_bad * N) + RatQ.ofNat N * eps_geom) := by
    let B : Nat → RatQ := fun h =>
      if ((c2 * (h : Int)) % (N : Int)) == 0 then RatQ.ofNat N else eps_geom
    have hpw : ∀ h ∈ List.range N,
        NormLe (zpow ζN (c1 * (h : Int) + c2 * (tri h : Int)) *
          sumList ((List.range N).map (fun y2 : Nat => zpow ζN ((c2 * (h : Int)) * (y2 : Int))))) (B h) := by
      intro h hh
      have hh_lt := List.mem_range.mp hh
      have hpref := QC.normLe_of_normSq_one (QC.normSq_zpow_one hζN_ns (c1 * (h : Int) + c2 * (tri h : Int)))
      by_cases h0 : (c2 * (h : Int)) % (N : Int) = 0
      · have hb : B h = RatQ.ofNat N := by simp [B, h0]
        rw [hb]
        have htriv := QC.normLe_sumList_const (List.range N)
          (fun y2 : Nat => zpow ζN ((c2 * (h : Int)) * (y2 : Int))) 1
          (RatQ.ofNat_nonneg 1)
          (fun y2 _ => QC.normLe_of_normSq_one (QC.normSq_zpow_one hζN_ns _))
        rw [List.length_range, RatQ.mul_one] at htriv
        have hm := QC.normLe_mul hpref htriv
        rwa [RatQ.one_mul] at hm
      · have hbeq : (((c2 * (h : Int)) % (N : Int)) == 0) = false := by
          cases hc : (((c2 * (h : Int)) % (N : Int)) == 0)
          · rfl
          · exfalso; exact h0 (by simpa using hc)
        have hb : B h = eps_geom := by simp only [B, hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [hb]
        have habs : (c2 * (h : Int)).natAbs ≤ c2.natAbs * N := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ (by omega)
        have hgc := geom_sum_cancel hN hd hM_eq hLpos hns hM_err hchord (c2 * (h : Int)) h0
          (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right habs 1)) hL_big)
        have hgc' : NormLe (sumList ((List.range N).map (fun y2 : Nat => zpow ζN ((c2 * (h : Int)) * (y2 : Int))))) eps_geom := by
          apply QC.normLe_mono hgc
          apply RatQ.div_le_div_of_pos _ (RatQ.ofNat_pos hLpos)
          rw [RatQ.ofNat_le_iff]; exact Nat.mul_le_mul_left _ habs
        have hm := QC.normLe_mul hpref hgc'
        rwa [RatQ.one_mul] at hm
    have hsum_b := QC.normLe_sumList (List.range N) _ B hpw
    apply QC.normLe_mono hsum_b
    have hsplit_B : ∀ l : List Nat,
        sumRat (l.map B) =
        RatQ.ofNat (l.filter (fun h : Nat => ((c2 * (h : Int)) % (N : Int)) == 0)).length * RatQ.ofNat N +
        RatQ.ofNat (l.filter (fun h : Nat => !(((c2 * (h : Int)) % (N : Int)) == 0))).length * eps_geom := by
      intro l; induction l with
      | nil => simp [sumRat, RatQ.ofNat_zero, RatQ.zero_mul, RatQ.add_zero]
      | cons a t iht =>
        simp only [List.map_cons, sumRat, List.filter_cons, iht, B]
        cases (((c2 * (a : Int)) % (N : Int)) == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]
          rw [RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul]; ac_rfl
        · simp only [↓reduceIte, Bool.not_true, List.length_cons]
          rw [RatQ.ofNat_add, RatQ.ofNat_one, RatQ.add_mul, RatQ.one_mul]; ac_rfl
    rw [hsplit_B]
    have hle1 : RatQ.ofNat ((List.range N).filter (fun h : Nat => ((c2 * (h : Int)) % (N : Int)) == 0)).length * RatQ.ofNat N ≤
        RatQ.ofNat (D_bad * N) := by
      rw [RatQ.ofNat_mul]
      exact RatQ.mul_le_mul_of_nonneg_right ((RatQ.ofNat_le_iff _ _).mpr hD_bad) (RatQ.ofNat_nonneg N)
    have hle2 : RatQ.ofNat ((List.range N).filter (fun h : Nat => !(((c2 * (h : Int)) % (N : Int)) == 0))).length * eps_geom ≤
        RatQ.ofNat N * eps_geom := by
      have hlen : ((List.range N).filter (fun h : Nat => !(((c2 * (h : Int)) % (N : Int)) == 0))).length ≤ N := by
        have := List.length_filter_le (fun h : Nat => !(((c2 * (h : Int)) % (N : Int)) == 0)) (List.range N)
        rwa [List.length_range] at this
      have heps_nn : (0 : RatQ) ≤ eps_geom :=
        RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos)
      exact RatQ.mul_le_mul_of_nonneg_right ((RatQ.ofNat_le_iff _ _).mpr hlen) heps_nn
    exact RatQ.add_le_add hle1 hle2
  -- Step 5: Combine via `I * conj I = mainSum + (I * conj I - mainSum)` and take `.re`:
  have hI_bd := QC.normLe_add hmain_bd hdiff_total
  have hsum_eq : mainSum + (I * conj I - mainSum) = I * conj I := by
    apply QC.ext <;> simp only [QC.add_re, QC.add_im, QC.sub_re, QC.sub_im, RatQ.sub_eq_add_neg]
    · rw [RatQ.add_left_comm, RatQ.add_neg_cancel, RatQ.add_zero]
    · rw [RatQ.add_left_comm, RatQ.add_neg_cancel, RatQ.add_zero]
  rw [hsum_eq, QC.mul_conj_self] at hI_bd
  have hre_bd := (QC.normLe_re_bounds hI_bd).2
  change normSq I ≤ _ at hre_bd
  apply RatQ.le_trans hre_bd
  rw [RatQ.add_assoc]
  apply RatQ.add_le_add (RatQ.le_refl _)
  -- Combine `N * eps_geom + (N*N) * eps_shift ≤ 64*M^3*(|c1| + |c2| + 1)*N^2 / L`:
  simp only [eps_geom, eps_shift]
  have hmul_div : ∀ a b : Nat, RatQ.ofNat a * (RatQ.ofNat b / RatQ.ofNat L) =
      RatQ.ofNat (a * b) / RatQ.ofNat L := fun a b => by
    change RatQ.ofNat a * (RatQ.ofNat b * (RatQ.ofNat L).inv) = RatQ.ofNat (a * b) * (RatQ.ofNat L).inv
    rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul]
  rw [hmul_div, hmul_div, ← RatQ.add_div, ← RatQ.ofNat_add]
  apply RatQ.div_le_div_of_pos _ (RatQ.ofNat_pos hLpos)
  rw [RatQ.ofNat_le_iff]
  have h1 : N * (32 * M * M * (c2.natAbs * N)) ≤ 32 * M * M * M * (c1.natAbs + c2.natAbs + 1) * N * N := by
    have e1 : N * (32 * M * M * (c2.natAbs * N)) = (32 * M * M) * c2.natAbs * (N * N) := by ac_rfl
    have e2 : 32 * M * M * M * (c1.natAbs + c2.natAbs + 1) * N * N =
        ((32 * M * M) * M) * (c1.natAbs + c2.natAbs + 1) * (N * N) := by ac_rfl
    rw [e1, e2]
    have hM1 : 1 ≤ M := Nat.le_trans hN hN_le_M
    have ha : 32 * M * M ≤ (32 * M * M) * M := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.mul_le_mul_right (N * N) (Nat.mul_le_mul ha (by omega))
  have h2 : N * N * (4 * M * (c1.natAbs + 2 * N * c2.natAbs)) ≤
      32 * M * M * M * (c1.natAbs + c2.natAbs + 1) * N * N := by
    have hM1 : 1 ≤ M := Nat.le_trans hN hN_le_M
    have hlin : c1.natAbs + 2 * N * c2.natAbs ≤ 2 * M * (c1.natAbs + c2.natAbs + 1) := by
      have h1' : 2 * N * c2.natAbs ≤ 2 * M * c2.natAbs :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hN_le_M)
      have h2' : c1.natAbs ≤ 2 * M * c1.natAbs := Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_add]; omega
    have h3 : 4 * M * (c1.natAbs + 2 * N * c2.natAbs) ≤ 32 * M * M * M * (c1.natAbs + c2.natAbs + 1) := by
      calc 4 * M * (c1.natAbs + 2 * N * c2.natAbs)
          ≤ 4 * M * (2 * M * (c1.natAbs + c2.natAbs + 1)) := Nat.mul_le_mul_left _ hlin
        _ = (8 * M * M) * (c1.natAbs + c2.natAbs + 1) := by
            have : 4 * M * (2 * M) = 8 * M * M := by
              calc 4 * M * (2 * M) = (4 * 2) * (M * M) := by ac_rfl
                _ = 8 * M * M := by rw [← Nat.mul_assoc]
            rw [← Nat.mul_assoc, this]
        _ ≤ (32 * M * M * M) * (c1.natAbs + c2.natAbs + 1) := by
            apply Nat.mul_le_mul_right
            have : 8 * M * M ≤ 32 * M * M := by
              have hle : 8 ≤ 32 := by omega
              exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right M hle)
            exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (by omega))
    have eL : N * N * (4 * M * (c1.natAbs + 2 * N * c2.natAbs)) =
        (4 * M * (c1.natAbs + 2 * N * c2.natAbs)) * (N * N) := by ac_rfl
    have eR : 32 * M * M * M * (c1.natAbs + c2.natAbs + 1) * N * N =
        (32 * M * M * M * (c1.natAbs + c2.natAbs + 1)) * (N * N) := by ac_rfl
    rw [eL, eR]; exact Nat.mul_le_mul_right (N * N) h3
  have h64 : 64 * M * M * M * (c1.natAbs + c2.natAbs + 1) * N * N =
      32 * M * M * M * (c1.natAbs + c2.natAbs + 1) * N * N +
      32 * M * M * M * (c1.natAbs + c2.natAbs + 1) * N * N := by
    rw [show (64 : Nat) = 32 + 32 from rfl, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        Nat.add_mul, Nat.add_mul, Nat.add_mul]
  omega

/-! ## Block C4: Shared `p`-adic / Reindexing Helpers, `char_sum_2d_bound`, and `char_sum_6d_bound` -/

/-- Exact `p`-adic valuation factoring for a nonzero integer `z`. -/
theorem exists_padic_factor {q : Nat} (hq : PrimeNat q) (z : Int) (hz : z ≠ 0) :
    ∃ v : Nat, ∃ z' : Int, z = ((q ^ v : Nat) : Int) * z' ∧ ¬((q : Int) ∣ z') ∧ q ^ v ≤ z.natAbs := by
  have hq2 : 2 ≤ q := hq.1
  suffices h : ∀ (n : Nat) (z : Int), z.natAbs = n → z ≠ 0 →
      ∃ v : Nat, ∃ z' : Int, z = ((q ^ v : Nat) : Int) * z' ∧ ¬((q : Int) ∣ z') ∧ q ^ v ≤ z.natAbs from
    h z.natAbs z rfl hz
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hn hz
    by_cases hd : ((q : Int)) ∣ z
    · obtain ⟨w, hw⟩ := hd
      have hw_ne : w ≠ 0 := by intro h0; rw [h0, Int.mul_zero] at hw; exact hz hw
      have hna : z.natAbs = q * w.natAbs := by
        rw [hw, Int.natAbs_mul, Int.natAbs_natCast]
      have hw_lt : w.natAbs < n := by
        have hwp : 1 ≤ w.natAbs := by omega
        have : w.natAbs < q * w.natAbs := by
          have : 1 * w.natAbs < q * w.natAbs := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          rwa [Nat.one_mul] at this
        omega
      obtain ⟨v, z', hz', hnd, hle⟩ := ih w.natAbs hw_lt w rfl hw_ne
      refine ⟨v + 1, z', ?_, hnd, ?_⟩
      · rw [hw, hz', Nat.pow_succ, Int.natCast_mul]; ac_rfl
      · rw [hna, Nat.pow_succ, Nat.mul_comm (q ^ v)]; exact Nat.mul_le_mul_left q hle
    · refine ⟨0, z, ?_, hd, ?_⟩
      · simp [Nat.pow_zero, Int.one_mul]
      · simp [Nat.pow_zero]; omega

/-- Common `p`-adic valuation factoring for a nonzero pair `(a, b)`. -/
theorem exists_padic_factor_pair {q : Nat} (hq : PrimeNat q) (a b : Int) (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ v : Nat, ∃ a' b' : Int,
      a = ((q ^ v : Nat) : Int) * a' ∧ b = ((q ^ v : Nat) : Int) * b' ∧
      ¬(((q : Int) ∣ a') ∧ ((q : Int) ∣ b')) ∧ (q ^ v ≤ a.natAbs ∨ q ^ v ≤ b.natAbs) := by
  have hq2 : 2 ≤ q := hq.1
  suffices h : ∀ (n : Nat) (a b : Int), a.natAbs + b.natAbs = n → (a ≠ 0 ∨ b ≠ 0) →
      ∃ v : Nat, ∃ a' b' : Int,
        a = ((q ^ v : Nat) : Int) * a' ∧ b = ((q ^ v : Nat) : Int) * b' ∧
        ¬(((q : Int) ∣ a') ∧ ((q : Int) ∣ b')) ∧ (q ^ v ≤ a.natAbs ∨ q ^ v ≤ b.natAbs) from
    h (a.natAbs + b.natAbs) a b rfl hne
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hn hne
    by_cases hd : ((q : Int) ∣ a) ∧ ((q : Int) ∣ b)
    · obtain ⟨⟨wa, hwa⟩, ⟨wb, hwb⟩⟩ := hd
      have hne' : wa ≠ 0 ∨ wb ≠ 0 := by
        rcases hne with ha | hb
        · left; intro h0; rw [h0, Int.mul_zero] at hwa; exact ha hwa
        · right; intro h0; rw [h0, Int.mul_zero] at hwb; exact hb hwb
      have ha_na : a.natAbs = q * wa.natAbs := by rw [hwa, Int.natAbs_mul, Int.natAbs_natCast]
      have hb_na : b.natAbs = q * wb.natAbs := by rw [hwb, Int.natAbs_mul, Int.natAbs_natCast]
      have hsum_pos : 1 ≤ wa.natAbs + wb.natAbs := by
        rcases hne' with h | h <;> omega
      have hlt : wa.natAbs + wb.natAbs < n := by
        have h1 : wa.natAbs + wb.natAbs < q * (wa.natAbs + wb.natAbs) := by
          have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < q) hsum_pos
          rwa [Nat.one_mul] at this
        rw [Nat.mul_add] at h1; omega
      obtain ⟨v, a', b', ha', hb', hprim, hle⟩ := ih (wa.natAbs + wb.natAbs) hlt wa wb rfl hne'
      refine ⟨v + 1, a', b', ?_, ?_, hprim, ?_⟩
      · rw [hwa, ha', Nat.pow_succ, Int.natCast_mul]; ac_rfl
      · rw [hwb, hb', Nat.pow_succ, Int.natCast_mul]; ac_rfl
      · rw [Nat.pow_succ, Nat.mul_comm (q ^ v), ha_na, hb_na]
        rcases hle with h1 | h2
        · exact Or.inl (Nat.mul_le_mul_left q h1)
        · exact Or.inr (Nat.mul_le_mul_left q h2)
    · refine ⟨0, a, b, ?_, ?_, hd, ?_⟩
      · simp [Nat.pow_zero, Int.one_mul]
      · simp [Nat.pow_zero, Int.one_mul]
      · simp only [Nat.pow_zero]; rcases hne with h | h
        · left; omega
        · right; omega

/-- Common `p`-adic valuation factoring for a nonzero triple `(a, b, c)`. -/
theorem exists_padic_factor_triple {q : Nat} (hq : PrimeNat q) (a b c : Int)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ v : Nat, ∃ a' b' c' : Int,
      a = ((q ^ v : Nat) : Int) * a' ∧ b = ((q ^ v : Nat) : Int) * b' ∧ c = ((q ^ v : Nat) : Int) * c' ∧
      ¬(((q : Int) ∣ a') ∧ ((q : Int) ∣ b') ∧ ((q : Int) ∣ c')) ∧
      (q ^ v ≤ a.natAbs ∨ q ^ v ≤ b.natAbs ∨ q ^ v ≤ c.natAbs) := by
  have hq2 : 2 ≤ q := hq.1
  suffices h : ∀ (n : Nat) (a b c : Int), a.natAbs + b.natAbs + c.natAbs = n → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ∃ v : Nat, ∃ a' b' c' : Int,
        a = ((q ^ v : Nat) : Int) * a' ∧ b = ((q ^ v : Nat) : Int) * b' ∧ c = ((q ^ v : Nat) : Int) * c' ∧
        ¬(((q : Int) ∣ a') ∧ ((q : Int) ∣ b') ∧ ((q : Int) ∣ c')) ∧
        (q ^ v ≤ a.natAbs ∨ q ^ v ≤ b.natAbs ∨ q ^ v ≤ c.natAbs) from
    h (a.natAbs + b.natAbs + c.natAbs) a b c rfl hne
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c hn hne
    by_cases hd : ((q : Int) ∣ a) ∧ ((q : Int) ∣ b) ∧ ((q : Int) ∣ c)
    · obtain ⟨⟨wa, hwa⟩, ⟨wb, hwb⟩, ⟨wc, hwc⟩⟩ := hd
      have hne' : wa ≠ 0 ∨ wb ≠ 0 ∨ wc ≠ 0 := by
        rcases hne with ha | hb | hc
        · left; intro h0; rw [h0, Int.mul_zero] at hwa; exact ha hwa
        · right; left; intro h0; rw [h0, Int.mul_zero] at hwb; exact hb hwb
        · right; right; intro h0; rw [h0, Int.mul_zero] at hwc; exact hc hwc
      have ha_na : a.natAbs = q * wa.natAbs := by rw [hwa, Int.natAbs_mul, Int.natAbs_natCast]
      have hb_na : b.natAbs = q * wb.natAbs := by rw [hwb, Int.natAbs_mul, Int.natAbs_natCast]
      have hc_na : c.natAbs = q * wc.natAbs := by rw [hwc, Int.natAbs_mul, Int.natAbs_natCast]
      have hsum_pos : 1 ≤ wa.natAbs + wb.natAbs + wc.natAbs := by
        rcases hne' with h | h | h <;> omega
      have hlt : wa.natAbs + wb.natAbs + wc.natAbs < n := by
        have h1 : wa.natAbs + wb.natAbs + wc.natAbs < q * (wa.natAbs + wb.natAbs + wc.natAbs) := by
          have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < q) hsum_pos
          rwa [Nat.one_mul] at this
        rw [Nat.mul_add, Nat.mul_add] at h1; omega
      obtain ⟨v, a', b', c', ha', hb', hc', hprim, hle⟩ :=
        ih (wa.natAbs + wb.natAbs + wc.natAbs) hlt wa wb wc rfl hne'
      refine ⟨v + 1, a', b', c', ?_, ?_, ?_, hprim, ?_⟩
      · rw [hwa, ha', Nat.pow_succ, Int.natCast_mul]; ac_rfl
      · rw [hwb, hb', Nat.pow_succ, Int.natCast_mul]; ac_rfl
      · rw [hwc, hc', Nat.pow_succ, Int.natCast_mul]; ac_rfl
      · rw [Nat.pow_succ, Nat.mul_comm (q ^ v), ha_na, hb_na, hc_na]
        rcases hle with h1 | h2 | h3
        · exact Or.inl (Nat.mul_le_mul_left q h1)
        · exact Or.inr (Or.inl (Nat.mul_le_mul_left q h2))
        · exact Or.inr (Or.inr (Nat.mul_le_mul_left q h3))
    · refine ⟨0, a, b, c, ?_, ?_, ?_, hd, ?_⟩
      · simp [Nat.pow_zero, Int.one_mul]
      · simp [Nat.pow_zero, Int.one_mul]
      · simp [Nat.pow_zero, Int.one_mul]
      · simp only [Nat.pow_zero]; rcases hne with h | h | h
        · left; omega
        · right; left; omega
        · right; right; omega

/-- Number of solutions `h < q^e` to `c2 * h ≡ 0 (mod q^e)` when `q^t ∤ c2`. -/
theorem mul_mod_zero_count_le {q e t : Nat} (hq : PrimeNat q) (ht1 : 1 ≤ t) (hte : t ≤ e)
    (c2 : Int) (hnd : ¬(((q ^ t : Nat) : Int) ∣ c2)) :
    ((List.range (q ^ e)).filter (fun h : Nat => ((c2 * (h : Int)) % ((q ^ e : Nat) : Int)) == 0)).length ≤
      q ^ (t - 1) := by
  have hq2 : 2 ≤ q := hq.1
  have hc2_ne : c2 ≠ 0 := by intro h0; exact hnd ⟨0, by rw [h0, Int.mul_zero]⟩
  obtain ⟨v, c2', hc2_eq, hnd', _⟩ := exists_padic_factor hq c2 hc2_ne
  have hv_le : v ≤ t - 1 := by
    by_cases hle : v ≤ t - 1
    · exact hle
    · exfalso
      have htv : t ≤ v := by omega
      obtain ⟨w, hw⟩ := pow_dvd_pow_of_le q htv
      exact hnd ⟨(w : Int) * c2', by rw [hc2_eq, hw, Int.natCast_mul, Int.mul_assoc]⟩
  have hnd_nat : ¬(q ∣ c2'.natAbs) := by
    intro ⟨w, hw⟩
    apply hnd'
    by_cases hneg : 0 ≤ c2'
    · refine ⟨(w : Int), ?_⟩
      have h1 : c2' = (c2'.natAbs : Int) := by omega
      rw [h1, hw, Int.natCast_mul]
    · refine ⟨-((w : Int)), ?_⟩
      have h1 : c2' = -((c2'.natAbs : Int)) := by omega
      rw [h1, hw, Int.natCast_mul, Int.mul_neg]
  have hdiv_of : ∀ h : Nat, ((c2 * (h : Int)) % ((q ^ e : Nat) : Int) == 0) = true → q ^ (e - v) ∣ h := by
    intro h hcond
    have hmod0 : (c2 * (h : Int)) % ((q ^ e : Nat) : Int) = 0 := by simpa using hcond
    obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hmod0
    have hqe_split : q ^ e = q ^ v * q ^ (e - v) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hna : (c2 * (h : Int)).natAbs = q ^ e * u.natAbs := by rw [hu, Int.natAbs_mul, Int.natAbs_natCast]
    rw [hc2_eq, Int.mul_assoc, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, hqe_split] at hna
    have hmul : c2'.natAbs * h = q ^ (e - v) * u.natAbs :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < q)) (by rw [hna]; ac_rfl)
    exact (Nat.Coprime.pow_left (e - v) (primeNat_gcd_eq_one hq hnd_nat)).dvd_of_dvd_mul_left ⟨u.natAbs, hmul⟩
  have hlen : ((List.range (q ^ e)).filter (fun h : Nat => ((c2 * (h : Int)) % ((q ^ e : Nat) : Int)) == 0)).length ≤
      (List.range (q ^ v)).length := by
    apply nodup_len_le_of_inj (f := fun h => h / q ^ (e - v))
    · exact list_nodup_filter _ List.nodup_range
    · intro h1 hh1 h2 hh2 hdiv
      rw [List.mem_filter, List.mem_range] at hh1 hh2
      have hd1 := Nat.mod_eq_zero_of_dvd (hdiv_of h1 hh1.2)
      have hd2 := Nat.mod_eq_zero_of_dvd (hdiv_of h2 hh2.2)
      have e1 := Nat.div_add_mod h1 (q ^ (e - v))
      have e2 := Nat.div_add_mod h2 (q ^ (e - v))
      rw [hd1, Nat.add_zero] at e1
      rw [hd2, Nat.add_zero] at e2
      rw [← e1, ← e2, hdiv]
    · intro h hh
      rw [List.mem_filter, List.mem_range] at hh
      rw [List.mem_range]
      have hqe_split : q ^ e = q ^ v * q ^ (e - v) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hlt_mul : h < q ^ v * q ^ (e - v) := hqe_split ▸ hh.1
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hlt_mul)
  rw [List.length_range] at hlen
  exact Nat.le_trans hlen (Nat.pow_le_pow_right (by omega) hv_le)

/-- Lifting quadratic roots mod `q^L` up to `[0, q^R)` (`1 ≤ L ≤ R`). -/
theorem quad_root_lift_count {q L R : Nat} (hq : PrimeNat q) (hq5 : 5 ≤ q)
    (hL : 1 ≤ L) (hLR : L ≤ R) (a b c : Int)
    (hprim : ¬(((q : Int) ∣ a) ∧ ((q : Int) ∣ b) ∧ ((q : Int) ∣ c))) :
    ((List.range (q ^ R)).filter (fun x : Nat =>
      ((a * (x : Int) * (x : Int) + b * (x : Int) + c) % ((q ^ L : Nat) : Int)) == 0)).length ≤
    2 * q ^ (L / 2) * q ^ (R - L) := by
  let targets := (quadRoots q L a b c).flatMap (fun r0 => (List.range (q ^ (R - L))).map (fun j => (r0, j)))
  have htlen : targets.length = (quadRoots q L a b c).length * q ^ (R - L) := by
    have hfl : ∀ (l : List Nat),
        (l.flatMap (fun r0 => (List.range (q ^ (R - L))).map (fun j => (r0, j)))).length =
        l.length * q ^ (R - L) := by
      intro l; induction l with
      | nil => simp
      | cons u t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, List.length_cons, ih]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact hfl (quadRoots q L a b c)
  have hle : ((List.range (q ^ R)).filter (fun x : Nat =>
      ((a * (x : Int) * (x : Int) + b * (x : Int) + c) % ((q ^ L : Nat) : Int)) == 0)).length ≤ targets.length := by
    apply nodup_len_le_of_inj (f := fun x => (x % q ^ L, x / q ^ L))
    · exact list_nodup_filter _ List.nodup_range
    · intro x1 _ x2 _ heq
      have h1 : x1 % q ^ L = x2 % q ^ L := congrArg Prod.fst heq
      have h2 : x1 / q ^ L = x2 / q ^ L := congrArg Prod.snd heq
      have e1 := Nat.div_add_mod x1 (q ^ L)
      have e2 := Nat.div_add_mod x2 (q ^ L)
      rw [← e1, ← e2, h1, h2]
    · intro x hx
      rw [List.mem_filter, List.mem_range] at hx
      have hmod0 : (a * (x : Int) * (x : Int) + b * (x : Int) + c) % ((q ^ L : Nat) : Int) = 0 := by simpa using hx.2
      have hqL_pos : 0 < q ^ L := Nat.pow_pos (by omega)
      have hrem_mem : x % q ^ L ∈ quadRoots q L a b c := by
        rw [quadRoots_mem_iff]
        refine ⟨Nat.mod_lt x hqL_pos, ?_⟩
        have heq_mod : (a * ((x % q ^ L : Nat) : Int) * ((x % q ^ L : Nat) : Int) +
            b * ((x % q ^ L : Nat) : Int) + c) % ((q ^ L : Nat) : Int) =
            (a * (x : Int) * (x : Int) + b * (x : Int) + c) % ((q ^ L : Nat) : Int) := by
          have hx_split : (x : Int) = ((x % q ^ L : Nat) : Int) + ((x / q ^ L : Nat) : Int) * ((q ^ L : Nat) : Int) := by
            have := Nat.div_add_mod x (q ^ L)
            have hc := congrArg (fun n : Nat => (n : Int)) this
            simp only [Int.natCast_add, Int.natCast_mul] at hc
            rw [Int.mul_comm ((q ^ L : Nat) : Int)] at hc; omega
          have hd := quad_diff_factor a b c ((x % q ^ L : Nat) : Int) (x : Int)
          have hdiff : (a * (x : Int) * (x : Int) + b * (x : Int) + c) -
              (a * ((x % q ^ L : Nat) : Int) * ((x % q ^ L : Nat) : Int) + b * ((x % q ^ L : Nat) : Int) + c) =
              ((q ^ L : Nat) : Int) * (((x / q ^ L : Nat) : Int) *
                (a * ((x : Int) + ((x % q ^ L : Nat) : Int)) + b)) := by
            rw [hd, show (x : Int) - ((x % q ^ L : Nat) : Int) =
              ((q ^ L : Nat) : Int) * ((x / q ^ L : Nat) : Int) by rw [hx_split, Int.mul_comm]; omega,
              Int.mul_assoc]
          have hsum : a * (x : Int) * (x : Int) + b * (x : Int) + c =
              (a * ((x % q ^ L : Nat) : Int) * ((x % q ^ L : Nat) : Int) + b * ((x % q ^ L : Nat) : Int) + c) +
              ((q ^ L : Nat) : Int) * (((x / q ^ L : Nat) : Int) *
                (a * ((x : Int) + ((x % q ^ L : Nat) : Int)) + b)) := by omega
          rw [hsum, Int.add_mul_emod_self_left]
        exact Int.dvd_of_emod_eq_zero (by rw [heq_mod, hmod0])
      have hdiv_lt : x / q ^ L < q ^ (R - L) := by
        have hR_split : q ^ R = q ^ L * q ^ (R - L) := by rw [← Nat.pow_add, Nat.add_sub_of_le hLR]
        have hxlt : x < q ^ L * q ^ (R - L) := hR_split ▸ hx.1
        exact Nat.div_lt_of_lt_mul hxlt
      simp only [targets, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨x % q ^ L, hrem_mem, x / q ^ L, hdiv_lt, rfl⟩
  rw [htlen] at hle
  exact Nat.le_trans hle (Nat.mul_le_mul_right _ (quad_root_bound hq hq5 L hL a b c hprim))

/-- `zpow (pow z d) a = zpow z (d * a)` for unit `z`. -/
theorem zpow_pow_nat {z : QC} (hz : normSq z = 1) (d : Nat) (a : Int) :
    zpow (pow z d) a = zpow z ((d : Int) * a) := by
  have hp : pow z d = zpow z (d : Int) := rfl
  rw [hp, QC.zpow_mul hz]

/-- Comparing two `zpow ζN` values whose exponents differ by `K * N`. -/
theorem zpow_mod_approx {M L N d : Nat} {ζ : QC}
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hM_eq : M = d * N) (hLpos : 0 < L)
    (hns : normSq ζ = 1)
    (hM_err : NormLe (pow ζ M - 1) (RatQ.ofNat (4 * M) / RatQ.ofNat L))
    (hchord : ∀ a, 1 ≤ a → a < M →
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (Nat.min a (M - a)) / RatQ.ofNat M) *
        (RatQ.ofNat (Nat.min a (M - a)) / RatQ.ofNat M)) ≤ normSq (pow ζ a - 1))
    (e1 e2 K : Int) (hdiff : e1 - e2 = K * (N : Int)) :
    NormLe (zpow (pow ζ d) e1 - zpow (pow ζ d) e2) (RatQ.ofNat (4 * M * K.natAbs) / RatQ.ofNat L) := by
  obtain ⟨hζN_ns, _, hmulN, _⟩ := divisor_root_props hN hd hM_eq hns hM_err hchord hLpos
  have hfac : zpow (pow ζ d) e1 - zpow (pow ζ d) e2 =
      zpow (pow ζ d) e2 * (zpow (pow ζ d) (K * (N : Int)) - 1) := by
    rw [QC.mul_sub, QC.mul_one, ← QC.zpow_add hζN_ns, show e2 + K * (N : Int) = e1 by omega]
  rw [hfac]
  have h1 := QC.normLe_of_normSq_one (QC.normSq_zpow_one hζN_ns e2)
  have hm := QC.normLe_mul h1 (hmulN K)
  rwa [RatQ.one_mul] at hm

/-- Subtractive linearity of `sumList` on mapped lists. -/
theorem sumList_sub_map {α : Type} (l : List α) (f1 f2 : α → QC) :
    sumList (l.map f1) - sumList (l.map f2) = sumList (l.map (fun x => f1 x - f2 x)) := by
  induction l with
  | nil => apply QC.ext <;> simp [sumList, RatQ.sub_self]
  | cons u t ih =>
    simp only [List.map_cons, sumList, ← ih]
    apply QC.ext <;>
      simp only [QC.sub_re, QC.sub_im, QC.add_re, QC.add_im, RatQ.sub_eq_add_neg, RatQ.neg_add] <;> ac_rfl

/-- Pointwise approximation bound for `sumList`. -/
theorem normLe_sumList_approx {α : Type} (l : List α) (f1 f2 : α → QC) (δ : RatQ) (hδ : 0 ≤ δ)
    (hpw : ∀ x ∈ l, NormLe (f1 x - f2 x) δ) :
    NormLe (sumList (l.map f1) - sumList (l.map f2)) (RatQ.ofNat l.length * δ) := by
  rw [sumList_sub_map]
  exact QC.normLe_sumList_const l (fun x => f1 x - f2 x) δ hδ hpw

/-- Bijective reindexing invariance for `sumList` over nodup lists. -/
theorem sumList_perm_bij {α β : Type} (l1 : List α) (l2 : List β) (f : α → β) (g : β → QC)
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (hmap : ∀ x ∈ l1, f x ∈ l2)
    (hinj : ∀ x1 ∈ l1, ∀ x2 ∈ l1, f x1 = f x2 → x1 = x2)
    (hsurj : ∀ y ∈ l2, ∃ x ∈ l1, f x = y) :
    sumList (l1.map (fun x => g (f x))) = sumList (l2.map g) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y _ =>
      obtain ⟨x, hx, _⟩ := hsurj y (List.mem_cons_self ..)
      cases hx
  | cons a t ih =>
    have ⟨ha_not, ht_nd⟩ := List.nodup_cons.mp hnd1
    have hfa_mem : f a ∈ l2 := hmap a (List.mem_cons_self ..)
    obtain ⟨lA, lB, rfl⟩ := List.mem_iff_append.mp hfa_mem
    have hsplit_nd : ∀ (p q : List β) (v : β), (p ++ v :: q).Nodup → (p ++ q).Nodup ∧ v ∉ p ++ q := by
      intro p q v hnd
      induction p with
      | nil =>
        have ⟨hv, hq⟩ := List.nodup_cons.mp hnd
        exact ⟨hq, hv⟩
      | cons u us ihp =>
        have hnd' : (u :: (us ++ v :: q)).Nodup := hnd
        have ⟨hu, hus⟩ := List.nodup_cons.mp hnd'
        have ⟨hnd_us, hv_us⟩ := ihp hus
        refine ⟨List.nodup_cons.mpr ⟨?_, hnd_us⟩, ?_⟩
        · intro hm; apply hu
          have hm' : u ∈ us ++ q := hm
          rw [List.mem_append] at hm' ⊢
          rcases hm' with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
        · intro hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hu (List.mem_append.mpr (Or.inr (List.mem_cons_self ..)))
          · exact hv_us hm'
    have ⟨hnd_rest, hfa_not_rest⟩ := hsplit_nd lA lB (f a) hnd2
    have hrec : sumList (t.map (fun x => g (f x))) = sumList ((lA ++ lB).map g) := by
      apply ih (lA ++ lB) ht_nd hnd_rest
      · intro x hx
        have hfx := hmap x (List.mem_cons_of_mem _ hx)
        rw [List.mem_append] at hfx ⊢
        rcases hfx with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with heq | hb
          · exfalso; exact ha_not ((hinj x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) heq) ▸ hx)
          · exact Or.inr hb
      · intro x1 hx1 x2 hx2 heq
        exact hinj x1 (List.mem_cons_of_mem _ hx1) x2 (List.mem_cons_of_mem _ hx2) heq
      · intro y hy
        have hym : y ∈ lA ++ f a :: lB := by
          rw [List.mem_append] at hy ⊢
          rcases hy with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
        obtain ⟨x, hx, hfx⟩ := hsurj y hym
        rcases List.mem_cons.mp hx with rfl | hxt
        · exfalso; exact hfa_not_rest (hfx ▸ hy)
        · exact ⟨x, hxt, hfx⟩
    simp only [List.map_cons, sumList, List.map_append, QC.sumList_append]
    rw [hrec, List.map_append, QC.sumList_append]
    apply QC.ext <;> simp only [QC.add_re, QC.add_im] <;> ac_rfl

/-- `sumList` over a `flatMap` equals nested `sumList`! -/
theorem sumList_flatMap_QC {α β : Type} (l : List α) (F : α → List β) (g : β → QC) :
    sumList ((l.flatMap F).map g) = sumList (l.map (fun a => sumList ((F a).map g))) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, QC.sumList_append, List.map_cons, sumList, ih]

/-- Outer Cauchy–Schwarz helper: if `l.length ≤ R_cnt` and every `normSq (g x) ≤ B_sq` (`0 ≤ B_sq`),
    then `normSq (sumList (l.map g)) ≤ R_cnt² * B_sq`. -/
theorem weyl_cs_outer {α : Type} (l : List α) (g : α → QC) (R_cnt : Nat) (B_sq : RatQ)
    (hlen : l.length ≤ R_cnt) (hB_nn : 0 ≤ B_sq) (hpw : ∀ x ∈ l, normSq (g x) ≤ B_sq) :
    normSq (sumList (l.map g)) ≤ RatQ.ofNat (R_cnt * R_cnt) * B_sq := by
  have hcs := cauchy_schwarz_QC (l.map g)
  rw [List.length_map, List.map_map] at hcs
  have hsum_le : sumRat (l.map (fun x => normSq (g x))) ≤ RatQ.ofNat l.length * B_sq := by
    have h1 := QC.sumRat_le_sumRat l (fun x => normSq (g x)) (fun _ => B_sq) hpw
    rwa [QC.sumRat_const] at h1
  have hmul := RatQ.mul_le_mul_of_nonneg_left hsum_le (RatQ.ofNat_nonneg l.length)
  apply RatQ.le_trans hcs
  apply RatQ.le_trans hmul
  rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul]
  exact RatQ.mul_le_mul_of_nonneg_right
    ((RatQ.ofNat_le_iff _ _).mpr (Nat.mul_le_mul hlen hlen)) hB_nn

/-- Two-term telescoping product difference bound for unit-norm `QC` values. -/
theorem normLe_mul_sub_unit {a1 a2 b1 b2 : QC} {d1 d2 : RatQ}
    (ha2 : normSq a2 = 1) (hb1 : normSq b1 = 1)
    (h1 : NormLe (a1 - a2) d1) (h2 : NormLe (b1 - b2) d2) :
    NormLe (a1 * b1 - a2 * b2) (d1 + d2) := by
  have hsplit : a1 * b1 - a2 * b2 = (a1 - a2) * b1 + a2 * (b1 - b2) := by
    rw [QC.sub_mul, QC.mul_sub]
    apply QC.ext <;>
      simp only [QC.add_re, QC.add_im, QC.sub_re, QC.sub_im, RatQ.sub_eq_add_neg]
    · rw [RatQ.add_assoc, ← RatQ.add_assoc (-_), RatQ.add_comm (-_), RatQ.add_neg_cancel, RatQ.zero_add]
    · rw [RatQ.add_assoc, ← RatQ.add_assoc (-_), RatQ.add_comm (-_), RatQ.add_neg_cancel, RatQ.zero_add]
  rw [hsplit]
  have hm1 := QC.normLe_mul h1 (QC.normLe_of_normSq_one hb1)
  have hm2 := QC.normLe_mul (QC.normLe_of_normSq_one ha2) h2
  rw [RatQ.mul_one] at hm1
  rw [RatQ.one_mul] at hm2
  exact QC.normLe_add hm1 hm2

/-- `normLe` from a squared bound `normSq z ≤ B * B` with `0 ≤ B`. -/
theorem normLe_of_normSq_le {z : QC} {B : RatQ} (hB : 0 ≤ B) (hsq : normSq z ≤ B * B) :
    NormLe z B := ⟨hB, hsq⟩

/-- Cross-multiplication comparison for `RatQ` fractions with positive denominators. -/
theorem ratQ_div_le_div_of_mul {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    RatQ.ofNat a / RatQ.ofNat b ≤ RatQ.ofNat c / RatQ.ofNat d := by
  rw [RatQ.div_le_iff (RatQ.ofNat_pos hb)]
  have h1 : RatQ.ofNat a ≤ RatQ.ofNat (c * b) / RatQ.ofNat d := by
    rw [RatQ.le_div_iff (RatQ.ofNat_pos hd), ← RatQ.ofNat_mul, RatQ.ofNat_le_iff]
    exact h
  have h2 : (RatQ.ofNat c / RatQ.ofNat d) * RatQ.ofNat b = RatQ.ofNat (c * b) / RatQ.ofNat d := by
    change (RatQ.ofNat c * (RatQ.ofNat d).inv) * RatQ.ofNat b = RatQ.ofNat (c * b) * (RatQ.ofNat d).inv
    rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.ofNat d).inv, ← RatQ.mul_assoc, ← RatQ.ofNat_mul]
  rwa [h2]

/-- Cross-multiplication equality for `RatQ` fractions with positive denominators. -/
theorem ratQ_div_eq_div_of_mul {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d = c * b) :
    RatQ.ofNat a / RatQ.ofNat b = RatQ.ofNat c / RatQ.ofNat d :=
  RatQ.le_antisymm (ratQ_div_le_div_of_mul hb hd (by omega)) (ratQ_div_le_div_of_mul hd hb (by omega))

/-- **2D CHARACTER-SUM POWER-SAVING BOUND (`char_sum_2d_bound`):**
    For EVERY qualifying prime `q`, `k ≥ 24`, `1 ≤ H` with `2 * H ≤ q ^ (k / 24)`,
    approximate `M = (q - 1) * q^k`-th root `ζ` at precision `L ≥ 1000 * M^7 * H^2`,
    and ANY nonzero frequency `[k1, k2]` (`|k1|, |k2| < H`):
      `NormLe (∑_{t < φ} ζ_φ^(k1·t) · ζ_m^(k2·iSeq m t)) (2 · φ / q^(k / 24))`! -/
theorem char_sum_2d_bound {q k H L : Nat} {ζ : QC}
    (hq : IsQualifyingPrime q) (hk : 24 ≤ k) (hH : 1 ≤ H)
    (hH_small : 2 * H ≤ q ^ (k / 24))
    (hns : normSq ζ = 1)
    (hL_big : 1000 * ((q - 1) * q ^ k) ^ 7 * H * H ≤ L)
    (hM_err : NormLe (pow ζ ((q - 1) * q ^ k) - 1) (RatQ.ofNat (4 * ((q - 1) * q ^ k)) / RatQ.ofNat L))
    (hchord : ∀ a, 1 ≤ a → a < (q - 1) * q ^ k →
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (Nat.min a ((q - 1) * q ^ k - a)) / RatQ.ofNat ((q - 1) * q ^ k)) *
        (RatQ.ofNat (Nat.min a ((q - 1) * q ^ k - a)) / RatQ.ofNat ((q - 1) * q ^ k))) ≤ normSq (pow ζ a - 1))
    (k1 k2 : Int) (hne : k1 ≠ 0 ∨ k2 ≠ 0) (hk1 : k1.natAbs < H) (hk2 : k2.natAbs < H) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    let ζ_φ := pow ζ q
    let ζ_m := pow ζ (q - 1)
    NormLe (sumList ((List.range φ).map (fun t : Nat => zpow ζ_φ (k1 * (t : Int)) * zpow ζ_m (k2 * (iSeq m t : Int)))))
      (RatQ.ofNat (2 * φ) / RatQ.ofNat (q ^ (k / 24))) := by
  intro m φ ζ_φ ζ_m
  have hq5 := IsQualifyingPrime_ge5 hq
  have hk1_ge : 1 ≤ k := by omega
  have hk4 : 4 ≤ k := by omega
  let M := (q - 1) * q ^ k
  let r := (k + 2) / 3
  let φ_r := (q - 1) * q ^ (r - 1)
  let Ny := q ^ (k - r)
  let B := q ^ (k / 24)
  let ζ_Ny := pow ζ ((q - 1) * q ^ r)
  have hr2 : 2 ≤ r := by omega
  have h2r_le : 2 * r ≤ k := by omega
  have hM_pos : 1 ≤ M := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hφ_pos : 1 ≤ φ := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hm_pos : 1 ≤ m := Nat.pow_pos (by omega)
  have hNy_pos : 1 ≤ Ny := Nat.pow_pos (by omega)
  have hNy_odd : Ny % 2 = 1 := pow_odd_of_prime hq (k - r)
  have hB_pos : 1 ≤ B := Nat.pow_pos (by omega)
  have hLpos : 0 < L := by
    have hM7 : 1 ≤ ((q - 1) * q ^ k) ^ 7 := Nat.pow_pos hM_pos
    have : 1 ≤ 1000 * ((q - 1) * q ^ k) ^ 7 * H * H :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hM7) hH) hH
    omega
  have hM_φ : M = q * φ := by
    simp only [M, φ]
    have hqk : q ^ k = q * q ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      calc q ^ k = q ^ ((k - 1) + 1) := congrArg (q ^ ·) this
        _ = q ^ (k - 1) * q := Nat.pow_succ q (k - 1)
        _ = q * q ^ (k - 1) := Nat.mul_comm _ _
    rw [hqk]; ac_rfl
  have hM_m : M = (q - 1) * m := rfl
  have hM_Ny : M = ((q - 1) * q ^ r) * Ny := by
    simp only [M, Ny]
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hφ_fac : φ = φ_r * Ny := by
    simp only [φ, φ_r, Ny]
    rw [Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  have hm_fac : m = q ^ r * Ny := by
    simp only [m, Ny]; rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hφ_le_M : φ ≤ M := by rw [hM_φ]; exact Nat.le_mul_of_pos_left φ (by omega)
  have hNy_le_M : Ny ≤ M := by rw [hM_Ny]; exact Nat.le_mul_of_pos_left Ny (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  have hB_le_M : B ≤ M := by
    have h1 : B ≤ m := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : m ≤ M := Nat.le_mul_of_pos_left m (by omega)
    omega
  have hζφ_ns : normSq ζ_φ = 1 := QC.normSq_pow_one hns q
  have hζm_ns : normSq ζ_m = 1 := QC.normSq_pow_one hns (q - 1)
  have hζNy_ns : normSq ζ_Ny = 1 := QC.normSq_pow_one hns ((q - 1) * q ^ r)
  have hζφ_pow_φr : pow ζ_φ φ_r = ζ_Ny := by
    simp only [ζ_φ, ζ_Ny, ← QC.pow_mul]
    congr 1
    have hqr : q * q ^ (r - 1) = q ^ r := by
      have : r = (r - 1) + 1 := by omega
      calc q * q ^ (r - 1) = q ^ (r - 1) * q := Nat.mul_comm _ _
        _ = q ^ ((r - 1) + 1) := (Nat.pow_succ q (r - 1)).symm
        _ = q ^ r := congrArg (q ^ ·) this.symm
    simp only [φ_r]
    calc q * ((q - 1) * q ^ (r - 1)) = (q - 1) * (q * q ^ (r - 1)) := by ac_rfl
      _ = (q - 1) * q ^ r := by rw [hqr]
  have hζm_pow_qr : pow ζ_m (q ^ r) = ζ_Ny := by
    simp only [ζ_m, ζ_Ny, ← QC.pow_mul]
  -- Bijective reindexing `t ∈ List.range φ` ↔ `(i0, y) ∈ units_r × List.range Ny` via `x = i0 + y * q^r`:
  let units_r := (List.range (q ^ r)).filter (fun i0 : Nat => i0 % q != 0)
  let pairs_r := units_r.flatMap (fun i0 => (List.range Ny).map (fun y => (i0, y)))
  have hunits_len : units_r.length = φ_r := by
    have := unitList_length (q := q) (k := r) (by omega) (by omega)
    simpa [units_r, unitList, φ_r] using this
  have hq_dvd_qr : q ∣ q ^ r := by
    have : q ^ 1 ∣ q ^ r := pow_dvd_pow_of_le q (by omega)
    rwa [Nat.pow_one] at this
  have hdlog := dlog_props hq hk1_ge
  have hi_p := iSeq_props hq hk1_ge
  let fBij : Nat × Nat → Nat := fun p => dlog hq hk1_ge (p.1 + p.2 * q ^ r)
  have hpairs_nd : pairs_r.Nodup := by
    have hnd_fm : ∀ (l : List Nat), l.Nodup →
        (l.flatMap (fun i0 => (List.range Ny).map (fun y => (i0, y)))).Nodup := by
      intro l hl; induction l with
      | nil => exact List.nodup_nil
      | cons u t iht =>
        have ⟨hu, ht⟩ := List.nodup_cons.mp hl
        rw [List.flatMap_cons]
        apply list_nodup_append
        · have hmap_nd : ∀ (ys : List Nat), ys.Nodup → (ys.map (fun y => (u, y))).Nodup := by
            intro ys hys; induction ys with
            | nil => exact List.nodup_nil
            | cons y0 yt ihy =>
              have ⟨hy0, hyt⟩ := List.nodup_cons.mp hys
              refine List.nodup_cons.mpr ⟨?_, ihy hyt⟩
              intro hm; obtain ⟨y', hy', heq⟩ := List.mem_map.mp hm
              have hyeq : y' = y0 := congrArg Prod.snd heq
              subst hyeq; exact hy0 hy'
          exact hmap_nd _ List.nodup_range
        · exact iht ht
        · intro p hp hm
          obtain ⟨y1, _, rfl⟩ := List.mem_map.mp hp
          simp only [List.mem_flatMap, List.mem_map] at hm
          obtain ⟨u2, hu2, y2, _, heq⟩ := hm
          have hueq : u2 = u := congrArg Prod.fst heq
          subst hueq; exact hu hu2
    exact hnd_fm units_r (list_nodup_filter _ List.nodup_range)
  have hbij_sum :
      sumList ((List.range φ).map (fun t : Nat => zpow ζ_φ (k1 * (t : Int)) * zpow ζ_m (k2 * (iSeq m t : Int)))) =
      sumList (units_r.map (fun i0 => sumList ((List.range Ny).map (fun y =>
        zpow ζ_φ (k1 * (fBij (i0, y) : Int)) * zpow ζ_m (k2 * ((i0 + y * q ^ r : Nat) : Int)))))) := by
    let gTerm : Nat → QC := fun t => zpow ζ_φ (k1 * (t : Int)) * zpow ζ_m (k2 * (iSeq m t : Int))
    have h1 : sumList (pairs_r.map (fun p => gTerm (fBij p))) = sumList ((List.range φ).map gTerm) := by
      apply sumList_perm_bij pairs_r (List.range φ) fBij gTerm hpairs_nd List.nodup_range
      · intro p hp
        simp only [pairs_r, List.mem_flatMap, List.mem_map, List.mem_range, units_r, List.mem_filter] at hp
        obtain ⟨i0, ⟨_, hi0c⟩, y, _, rfl⟩ := hp
        have hx_c : (i0 + y * q ^ r) % q ≠ 0 := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hq_dvd_qr, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
          simpa using hi0c
        exact List.mem_range.mpr (hdlog.1 _ hx_c).1
      · intro p1 hp1 p2 hp2 heq
        simp only [pairs_r, List.mem_flatMap, List.mem_map, List.mem_range, units_r, List.mem_filter] at hp1 hp2
        obtain ⟨i1, ⟨hi1_lt, hi1c⟩, y1, hy1_lt, rfl⟩ := hp1
        obtain ⟨i2, ⟨hi2_lt, hi2c⟩, y2, hy2_lt, rfl⟩ := hp2
        have hx1_lt : i1 + y1 * q ^ r < m := by
          rw [hm_fac]
          have : y1 * q ^ r + q ^ r ≤ q ^ r * Ny := by
            rw [Nat.mul_comm y1, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          omega
        have hx2_lt : i2 + y2 * q ^ r < m := by
          rw [hm_fac]
          have : y2 * q ^ r + q ^ r ≤ q ^ r * Ny := by
            rw [Nat.mul_comm y2, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          omega
        have hx1_c : (i1 + y1 * q ^ r) % q ≠ 0 := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hq_dvd_qr, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
          simpa using hi1c
        have hx2_c : (i2 + y2 * q ^ r) % q ≠ 0 := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hq_dvd_qr, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
          simpa using hi2c
        have hiseq_eq : i1 + y1 * q ^ r = i2 + y2 * q ^ r := by
          have h1 := (hdlog.1 _ hx1_c).2
          have h2 := (hdlog.1 _ hx2_c).2
          rw [Nat.mod_eq_of_lt hx1_lt] at h1
          rw [Nat.mod_eq_of_lt hx2_lt] at h2
          have h3 : iSeq m (fBij (i1, y1)) = iSeq m (fBij (i2, y2)) := congrArg (iSeq m) heq
          dsimp only [fBij] at h3; rw [h1, h2] at h3; exact h3
        have hqr_pos : 0 < q ^ r := Nat.pow_pos (by omega)
        have hi_eq : i1 = i2 := by
          have := congrArg (· % q ^ r) hiseq_eq
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi1_lt, Nat.mod_eq_of_lt hi2_lt] at this
          exact this
        have hy_eq : y1 = y2 := by
          have : y1 * q ^ r = y2 * q ^ r := by omega
          exact Nat.eq_of_mul_eq_mul_right hqr_pos this
        rw [hi_eq, hy_eq]
      · intro t ht
        have ht_lt := List.mem_range.mp ht
        let x := iSeq m t
        have hx_p := hi_p.1 t
        let i0 := x % q ^ r
        let y := x / q ^ r
        have hqr_pos : 0 < q ^ r := Nat.pow_pos (by omega)
        have hi0_lt : i0 < q ^ r := Nat.mod_lt x hqr_pos
        have hy_lt : y < Ny := by
          have hxlt : x < q ^ r * Ny := by rw [← hm_fac]; exact hx_p.2.1
          exact Nat.div_lt_of_lt_mul hxlt
        have hi0_c : i0 % q ≠ 0 := by
          simp only [i0]; rw [Nat.mod_mod_of_dvd x hq_dvd_qr]; exact hx_p.2.2
        have hsum_x : i0 + y * q ^ r = x := by
          dsimp only [i0, y]
          have := Nat.div_add_mod x (q ^ r); rw [Nat.mul_comm (q ^ r)] at this; omega
        refine ⟨(i0, y), ?_, ?_⟩
        · simp only [pairs_r, List.mem_flatMap, List.mem_map, List.mem_range, units_r, List.mem_filter]
          exact ⟨i0, ⟨hi0_lt, by simpa using hi0_c⟩, y, hy_lt, rfl⟩
        · dsimp only [fBij]; rw [hsum_x]; exact hdlog.2.1 t ht_lt
    change sumList ((List.range φ).map gTerm) = _
    rw [← h1, sumList_flatMap_QC]
    congr 1; apply List.map_congr_left; intro i0 hi0
    rw [List.mem_filter, List.mem_range] at hi0
    rw [List.map_map]; congr 1; apply List.map_congr_left; intro y hy
    have hy_lt := List.mem_range.mp hy
    have hx_lt : i0 + y * q ^ r < m := by
      rw [hm_fac]
      have : y * q ^ r + q ^ r ≤ q ^ r * Ny := by
        rw [Nat.mul_comm y, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hx_c : (i0 + y * q ^ r) % q ≠ 0 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hq_dvd_qr, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
      simpa using hi0.2
    have hiseq : iSeq m (fBij (i0, y)) = i0 + y * q ^ r := by
      dsimp only [fBij]; rw [(hdlog.1 _ hx_c).2, Nat.mod_eq_of_lt hx_lt]
    simp only [Function.comp, gTerm, hiseq]
  rw [hbij_sum]
  -- Now compare each inner `y`-sum against `phase i0 * I_quad i0`:
  let phase : Nat → QC := fun i0 =>
    zpow ζ_φ (k1 * (dlog hq hk1_ge i0 : Int)) * zpow ζ_m (k2 * (i0 : Int))
  let c1Of : Nat → Int := fun i0 => k1 * (linCoeff q k i0 1 : Int) + k2
  let c2Of : Nat → Int := fun i0 => k1 * (quadCoeff q k i0 1 : Int)
  let Iquad : Nat → QC := fun i0 =>
    sumList ((List.range Ny).map (fun y : Nat => zpow ζ_Ny (c1Of i0 * (y : Int) + c2Of i0 * (tri y : Int))))
  have hphase_ns : ∀ i0, normSq (phase i0) = 1 := fun i0 => by
    simp only [phase, QC.normSq_mul, QC.normSq_zpow_one hζφ_ns, QC.normSq_zpow_one hζm_ns, RatQ.one_mul]
  let eps_approx : RatQ := RatQ.ofNat (8 * M * M * M * H) / RatQ.ofNat L
  have heps_approx_nn : (0 : RatQ) ≤ eps_approx :=
    RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos)
  have happrox_pw : ∀ i0 ∈ units_r, ∀ y ∈ List.range Ny,
      NormLe (zpow ζ_φ (k1 * (fBij (i0, y) : Int)) * zpow ζ_m (k2 * ((i0 + y * q ^ r : Nat) : Int)) -
              phase i0 * zpow ζ_Ny (c1Of i0 * (y : Int) + c2Of i0 * (tri y : Int))) eps_approx := by
    intro i0 hi0 y hy
    rw [List.mem_filter, List.mem_range] at hi0
    have hy_lt := List.mem_range.mp hy
    have hi0_c : i0 % q ≠ 0 := by simpa using hi0.2
    have hi0_pos : 1 ≤ i0 := by
      by_cases h0 : i0 = 0
      · subst h0; exact absurd (Nat.zero_mod q) hi0_c
      · omega
    have hi0_m : i0 < m := Nat.lt_of_lt_of_le hi0.1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hx_lt : i0 + y * q ^ r < m := by
      rw [hm_fac]
      have : y * q ^ r + q ^ r ≤ q ^ r * Ny := by
        rw [Nat.mul_comm y, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hpd := padic_dlog_quad (b_step := 1) (y := y) hq hk4 hi0_pos hi0_m hi0_c
    dsimp only at hpd
    rw [Nat.one_mul, Nat.mod_eq_of_lt hx_lt] at hpd
    let s := linCoeff q k i0 1 * y + quadCoeff q k i0 1 * tri y
    let t0 := dlog hq hk1_ge i0
    let Q := (t0 + φ_r * s) / φ
    have hfBij_eq : fBij (i0, y) = (t0 + φ_r * s) % φ := hpd
    have hmod_int : ((fBij (i0, y) : Nat) : Int) = (t0 : Int) + ((φ_r * s : Nat) : Int) - (Q : Int) * (φ : Int) := by
      have hdiv := Nat.div_add_mod (t0 + φ_r * s) φ
      have hc := congrArg (fun n : Nat => (n : Int)) hdiv
      simp only [Int.natCast_add, Int.natCast_mul] at hc
      rw [hfBij_eq]; simp only [Q]; rw [Int.mul_comm (φ : Int)] at hc; omega
    have hQ_le : Q ≤ 2 * M * M := by
      have hlin_lt : linCoeff q k i0 1 < Ny := Nat.mod_lt _ hNy_pos
      have hquad_lt : quadCoeff q k i0 1 < Ny := Nat.mod_lt _ hNy_pos
      have htri_le : tri y ≤ Ny * Ny := by
        have h2 := tri_two_mul y
        have : y * (y - 1) ≤ Ny * Ny := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hs_le : s ≤ Ny * Ny + Ny * (Ny * Ny) :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) htri_le)
      have hs_le2 : s + Ny ≤ 2 * Ny * Ny * Ny := by
        have hNy2 : 1 ≤ Ny * Ny := Nat.mul_pos hNy_pos hNy_pos
        have hNy5 : 5 ≤ Ny := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ q) (show 1 ≤ k - r by omega)
          rw [Nat.pow_one] at this; omega
        have h1 : 2 * (Ny * Ny) ≤ Ny * (Ny * Ny) := Nat.mul_le_mul_right _ (by omega)
        have h2 : Ny ≤ Ny * Ny := Nat.le_mul_of_pos_left Ny hNy_pos
        have e1 : 2 * Ny * Ny * Ny = Ny * (Ny * Ny) + Ny * (Ny * Ny) := by
          calc 2 * Ny * Ny * Ny = 2 * (Ny * (Ny * Ny)) := by ac_rfl
            _ = Ny * (Ny * Ny) + Ny * (Ny * Ny) := by rw [Nat.two_mul]
        omega
      have ht0_lt : t0 < φ := (hdlog.1 i0 hi0_c).1
      have hnum : t0 + φ_r * s < φ * (2 * Ny * Ny) := by
        rw [hφ_fac] at ht0_lt ⊢
        have h1 : φ_r * s + φ_r * Ny ≤ φ_r * (2 * Ny * Ny * Ny) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left φ_r hs_le2
        have e2 : φ_r * Ny * (2 * Ny * Ny) = φ_r * (2 * Ny * Ny * Ny) := by ac_rfl
        rw [e2]; omega
      have hQ1 : Q < 2 * Ny * Ny := Nat.div_lt_of_lt_mul hnum
      have hNyM : 2 * Ny * Ny ≤ 2 * M * M := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hNy_le_M) hNy_le_M
      omega
    have hrhs_eq : phase i0 * zpow ζ_Ny (c1Of i0 * (y : Int) + c2Of i0 * (tri y : Int)) =
        zpow ζ_φ (k1 * ((t0 : Int) + ((φ_r * s : Nat) : Int))) * zpow ζ_m (k2 * ((i0 + y * q ^ r : Nat) : Int)) := by
      have hz_i : zpow ζ_m (k2 * ((i0 + y * q ^ r : Nat) : Int)) =
          zpow ζ_m (k2 * (i0 : Int)) * zpow ζ_Ny (k2 * (y : Int)) := by
        rw [Int.natCast_add, Int.natCast_mul, Int.mul_add, QC.zpow_add hζm_ns,
            ← hζm_pow_qr, zpow_pow_nat hζm_ns]
        congr 2; ac_rfl
      have hz_t : zpow ζ_φ (k1 * ((t0 : Int) + ((φ_r * s : Nat) : Int))) =
          zpow ζ_φ (k1 * (t0 : Int)) * zpow ζ_Ny (k1 * (s : Int)) := by
        rw [Int.natCast_mul, Int.mul_add, QC.zpow_add hζφ_ns, ← hζφ_pow_φr, zpow_pow_nat hζφ_ns]
        congr 2; ac_rfl
      rw [hz_i, hz_t]
      simp only [phase, c1Of, c2Of, s]
      have hmul_assoc4 : ∀ a b c d : QC, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
        rw [QC.mul_assoc, ← QC.mul_assoc b c d, QC.mul_comm b c, QC.mul_assoc c b d, ← QC.mul_assoc]
      rw [hmul_assoc4 (zpow ζ_φ (k1 * (t0 : Int))) (zpow ζ_Ny (k1 * _)) (zpow ζ_m (k2 * (i0 : Int))),
          ← QC.mul_assoc (zpow ζ_φ _ * zpow ζ_m _), QC.mul_assoc (zpow ζ_φ _ * zpow ζ_m _),
          ← QC.zpow_add hζNy_ns]
      congr 2
      simp only [Int.natCast_add, Int.natCast_mul]
      rw [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc]; omega
    rw [hrhs_eq, ← QC.sub_mul]
    have hdiff_t := zpow_mod_approx hφ_pos (by omega : 1 ≤ q) hM_φ hLpos hns hM_err hchord
      (k1 * (fBij (i0, y) : Int)) (k1 * ((t0 : Int) + ((φ_r * s : Nat) : Int))) (-(k1 * (Q : Int)))
      (by rw [hmod_int, Int.mul_sub, Int.neg_mul, Int.mul_assoc]; omega)
    have hm := QC.normLe_mul hdiff_t
      (QC.normLe_of_normSq_one (QC.normSq_zpow_one hζm_ns (k2 * ((i0 + y * q ^ r : Nat) : Int))))
    rw [RatQ.mul_one] at hm
    apply QC.normLe_mono hm
    apply RatQ.div_le_div_of_pos _ (RatQ.ofNat_pos hLpos)
    rw [RatQ.ofNat_le_iff]
    have hna : (-(k1 * (Q : Int))).natAbs ≤ 2 * M * M * H := by
      rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
      exact Nat.mul_le_mul hQ_le (by omega)
    calc 4 * M * (-(k1 * (Q : Int))).natAbs
        ≤ 4 * M * (2 * M * M * H) := Nat.mul_le_mul_left _ hna
      _ = 8 * M * M * M * H := by ac_rfl
  -- Sum approximation error across all `(i0, y)`:
  have htotal_approx : NormLe
      (sumList (units_r.map (fun i0 => sumList ((List.range Ny).map (fun y =>
          zpow ζ_φ (k1 * (fBij (i0, y) : Int)) * zpow ζ_m (k2 * ((i0 + y * q ^ r : Nat) : Int)))))) -
       sumList (units_r.map (fun i0 => phase i0 * Iquad i0)))
      (RatQ.ofNat φ * eps_approx) := by
    have hpull : ∀ i0, phase i0 * Iquad i0 =
        sumList ((List.range Ny).map (fun y : Nat => phase i0 * zpow ζ_Ny (c1Of i0 * (y : Int) + c2Of i0 * (tri y : Int)))) := by
      intro i0; simp only [Iquad, QC.sumList_mul_left, List.map_map]; rfl
    have h1 := normLe_sumList_approx units_r
      (fun i0 => sumList ((List.range Ny).map (fun y =>
          zpow ζ_φ (k1 * (fBij (i0, y) : Int)) * zpow ζ_m (k2 * ((i0 + y * q ^ r : Nat) : Int)))))
      (fun i0 => phase i0 * Iquad i0)
      (RatQ.ofNat Ny * eps_approx)
      (RatQ.mul_nonneg (RatQ.ofNat_nonneg Ny) heps_approx_nn)
      (fun i0 hi0 => by
        rw [hpull i0]
        have hi := normLe_sumList_approx (List.range Ny) _ _ eps_approx heps_approx_nn (happrox_pw i0 hi0)
        rwa [List.length_range] at hi)
    rw [hunits_len, ← RatQ.mul_assoc, ← RatQ.ofNat_mul, ← hφ_fac] at h1
    exact h1
  -- Bound `RatQ.ofNat φ * eps_approx ≤ RatQ.ofNat φ / RatQ.ofNat B`:
  have happrox_small : RatQ.ofNat φ * eps_approx ≤ RatQ.ofNat φ / RatQ.ofNat B := by
    simp only [eps_approx]
    have hmul_div : RatQ.ofNat φ * (RatQ.ofNat (8 * M * M * M * H) / RatQ.ofNat L) =
        RatQ.ofNat (φ * (8 * M * M * M * H)) / RatQ.ofNat L := by
      change RatQ.ofNat φ * (RatQ.ofNat _ * (RatQ.ofNat L).inv) = RatQ.ofNat _ * (RatQ.ofNat L).inv
      rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul]
    rw [hmul_div]
    apply ratQ_div_le_div_of_mul hLpos hB_pos
    have h1 : 8 * M * M * M * H * B ≤ L := by
      have hM4 : M * M * M * B ≤ M ^ 7 := by
        have hM1 : 1 ≤ M := hM_pos
        have e7 : M ^ 7 = M * M * M * M * (M * M * M) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
        rw [e7]
        have h4 : M * M * M * B ≤ M * M * M * M := Nat.mul_le_mul_left _ hB_le_M
        exact Nat.le_trans h4 (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos hM1 hM1) hM1))
      have hH2 : H ≤ H * H := Nat.le_mul_of_pos_right H hH
      have hstep : 8 * M * M * M * H * B ≤ 1000 * M ^ 7 * H * H := by
        calc 8 * M * M * M * H * B
            = 8 * (M * M * M * B) * H := by ac_rfl
          _ ≤ 1000 * M ^ 7 * (H * H) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hM4) hH2
          _ = 1000 * M ^ 7 * H * H := by ac_rfl
      exact Nat.le_trans hstep hL_big
    calc φ * (8 * M * M * M * H) * B = φ * (8 * M * M * M * H * B) := by ac_rfl
      _ ≤ φ * L := Nat.mul_le_mul_left φ h1
  -- Now bound `main := sumList (units_r.map (fun i0 => phase i0 * Iquad i0))` by `RatQ.ofNat φ / RatQ.ofNat B`:
  have hmain_bd : NormLe (sumList (units_r.map (fun i0 => phase i0 * Iquad i0))) (RatQ.ofNat φ / RatQ.ofNat B) := by
    by_cases hk1_zero : k1 = 0
    · have hk2_ne : k2 ≠ 0 := by rcases hne with h | h; exact absurd hk1_zero h; exact h
      have hk2_mod : k2 % (Ny : Int) ≠ 0 := by
        have hH_lt_Ny : H < Ny := by
          have : q ^ (k / 24) ≤ Ny := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        intro h0
        obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero h0
        have hw_ne : w ≠ 0 := by intro hw0; rw [hw0, Int.mul_zero] at hw; exact hk2_ne hw
        have hna : k2.natAbs = Ny * w.natAbs := by rw [hw, Int.natAbs_mul, Int.natAbs_natCast]
        have : Ny ≤ k2.natAbs := by rw [hna]; exact Nat.le_mul_of_pos_right Ny (by omega)
        omega
      have hL_gc : 512 * M * M * M * (k2.natAbs + 1) ≤ L := by
        have h1 : 512 * M * M * M * (k2.natAbs + 1) ≤ 1000 * M ^ 7 * H * H := by
          have hM3 : M * M * M ≤ M ^ 7 := by
            have e7 : M ^ 7 = M * M * M * (M * M * M * M) := by
              simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
            rw [e7]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM_pos hM_pos) hM_pos) hM_pos)
          have hH2 : k2.natAbs + 1 ≤ H * H := by
            have : k2.natAbs + 1 ≤ H := by omega
            exact Nat.le_trans this (Nat.le_mul_of_pos_right H hH)
          calc 512 * M * M * M * (k2.natAbs + 1)
              = 512 * (M * M * M) * (k2.natAbs + 1) := by ac_rfl
            _ ≤ 1000 * M ^ 7 * (H * H) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hM3) hH2
            _ = 1000 * M ^ 7 * H * H := by ac_rfl
        exact Nat.le_trans h1 hL_big
      have hgc := geom_sum_cancel hNy_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
        hM_Ny hLpos hns hM_err hchord k2 hk2_mod hL_gc
      have hI_eq : ∀ i0, Iquad i0 = sumList ((List.range Ny).map (fun y : Nat => zpow ζ_Ny (k2 * (y : Int)))) := by
        intro i0; simp only [Iquad, c1Of, c2Of, hk1_zero, Int.zero_mul, Int.zero_add, Int.add_zero]
      have hsum_bd := QC.normLe_sumList_const units_r (fun i0 => phase i0 * Iquad i0)
        (RatQ.ofNat (32 * M * M * k2.natAbs) / RatQ.ofNat L)
        (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos))
        (fun i0 _ => by
          rw [hI_eq i0]
          have hm := QC.normLe_mul (QC.normLe_of_normSq_one (hphase_ns i0)) hgc
          rwa [RatQ.one_mul] at hm)
      apply QC.normLe_mono hsum_bd
      rw [hunits_len]
      have hmul_div : RatQ.ofNat φ_r * (RatQ.ofNat (32 * M * M * k2.natAbs) / RatQ.ofNat L) =
          RatQ.ofNat (φ_r * (32 * M * M * k2.natAbs)) / RatQ.ofNat L := by
        change RatQ.ofNat φ_r * (RatQ.ofNat _ * (RatQ.ofNat L).inv) = RatQ.ofNat _ * (RatQ.ofNat L).inv
        rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul]
      rw [hmul_div]
      apply ratQ_div_le_div_of_mul hLpos hB_pos
      have hφr_le : φ_r ≤ φ := by rw [hφ_fac]; exact Nat.le_mul_of_pos_right φ_r hNy_pos
      have h1 : 32 * M * M * k2.natAbs * B ≤ L := by
        have hM3 : M * M * B ≤ M ^ 7 := by
          have e7 : M ^ 7 = M * M * M * (M * M * M * M) := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
          rw [e7]
          exact Nat.le_trans (Nat.mul_le_mul_left (M * M) hB_le_M)
            (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM_pos hM_pos) hM_pos) hM_pos))
        have hH2 : k2.natAbs ≤ H * H := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right H hH)
        have hstep : 32 * M * M * k2.natAbs * B ≤ 1000 * M ^ 7 * H * H := by
          calc 32 * M * M * k2.natAbs * B
              = 32 * (M * M * B) * k2.natAbs := by ac_rfl
            _ ≤ 1000 * M ^ 7 * (H * H) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hM3) hH2
            _ = 1000 * M ^ 7 * H * H := by ac_rfl
        exact Nat.le_trans hstep hL_big
      calc φ_r * (32 * M * M * k2.natAbs) * B
          = φ_r * (32 * M * M * k2.natAbs * B) := by ac_rfl
        _ ≤ φ * L := Nat.mul_le_mul hφr_le h1
    · obtain ⟨v, k1', hk1_eq, hk1_nd, hqv_le⟩ := exists_padic_factor hq.1 k1 hk1_zero
      have hv_lt : v < k / 24 := by
        by_cases hlt : v < k / 24
        · exact hlt
        · exfalso
          have h1 : q ^ (k / 24) ≤ q ^ v := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      have hrv_lt : r + v + 1 ≤ k - r := by omega
      have ha_p := aStep_props hq hk4
      dsimp only at ha_p
      have hu_inv := invUnit_props hq hk1_ge ha_p.2.1
      dsimp only at hu_inv
      have hpw_weyl : ∀ i0 ∈ units_r,
          normSq (phase i0 * Iquad i0) ≤
            RatQ.ofNat (q ^ (r + v) * Ny) +
            RatQ.ofNat (64 * M * M * M * (3 * H * M + 1) * Ny * Ny) / RatQ.ofNat L := by
        intro i0 hi0
        rw [List.mem_filter, List.mem_range] at hi0
        have hi0_c : i0 % q ≠ 0 := by simpa using hi0.2
        have hx_inv := invUnit_props hq hk1_ge hi0_c
        dsimp only at hx_inv
        have hC_nd : cCoeff q k i0 1 % q ≠ 0 := by
          unfold cCoeff; dsimp only
          rw [Nat.mul_one]
          have hq_dvd_m : q ∣ m := by
            have : q ^ 1 ∣ q ^ k := pow_dvd_pow_of_le q hk1_ge; rwa [Nat.pow_one] at this
          rw [Nat.mod_mod_of_dvd _ hq_dvd_m]
          intro h0
          have hd : q ∣ invUnit m φ (uStep q k) * invUnit m φ i0 := Nat.dvd_of_mod_eq_zero h0
          rcases primeNat_dvd_mul hq.1 hd with h1 | h2
          · exact hu_inv.2.1 (Nat.mod_eq_zero_of_dvd h1)
          · exact hx_inv.2.1 (Nat.mod_eq_zero_of_dvd h2)
        have hquad_nd : ¬(q ^ (r + 1) ∣ quadCoeff q k i0 1) := by
          intro hdiv
          unfold quadCoeff at hdiv; dsimp only at hdiv
          have hqr1_dvd_Ny : q ^ (r + 1) ∣ Ny := pow_dvd_pow_of_le q (by omega)
          have hmod0 : ((Ny - (uStep q k * cCoeff q k i0 1 * cCoeff q k i0 1 * q ^ r) % Ny) % Ny) % q ^ (r + 1) = 0 :=
            Nat.mod_eq_zero_of_dvd hdiv
          rw [Nat.mod_mod_of_dvd _ hqr1_dvd_Ny] at hmod0
          have hlt := Nat.mod_lt (uStep q k * cCoeff q k i0 1 * cCoeff q k i0 1 * q ^ r) hNy_pos
          have hadd_eq : (Ny - (uStep q k * cCoeff q k i0 1 * cCoeff q k i0 1 * q ^ r) % Ny) +
              (uStep q k * cCoeff q k i0 1 * cCoeff q k i0 1 * q ^ r) % Ny = Ny := by omega
          have hX0 : (uStep q k * cCoeff q k i0 1 * cCoeff q k i0 1 * q ^ r) % q ^ (r + 1) = 0 := by
            have h1 := congrArg (· % q ^ (r + 1)) hadd_eq
            rw [Nat.add_mod, hmod0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_zero_of_dvd hqr1_dvd_Ny] at h1
            rwa [Nat.mod_mod_of_dvd _ hqr1_dvd_Ny] at h1
          have hqr1_dvd_X : q ^ (r + 1) ∣ uStep q k * cCoeff q k i0 1 * cCoeff q k i0 1 * q ^ r :=
            Nat.dvd_of_mod_eq_zero hX0
          rw [Nat.pow_succ, Nat.mul_comm (q ^ r)] at hqr1_dvd_X
          obtain ⟨w, hw⟩ := hqr1_dvd_X
          have hq_dvd_uCC : q ∣ uStep q k * cCoeff q k i0 1 * cCoeff q k i0 1 := by
            refine ⟨w, ?_⟩
            have hqr_pos : 0 < q ^ r := Nat.pow_pos (by omega)
            have : q ^ r * (uStep q k * cCoeff q k i0 1 * cCoeff q k i0 1) = q ^ r * (q * w) := by
              rw [Nat.mul_comm (q ^ r), hw]; ac_rfl
            exact Nat.eq_of_mul_eq_mul_left hqr_pos this
          rcases primeNat_dvd_mul hq.1 hq_dvd_uCC with h1 | h2
          · rcases primeNat_dvd_mul hq.1 h1 with h1a | h1b
            · exact ha_p.2.1 (Nat.mod_eq_zero_of_dvd h1a)
            · exact hC_nd (Nat.mod_eq_zero_of_dvd h1b)
          · exact hC_nd (Nat.mod_eq_zero_of_dvd h2)
        have hc2_nd : ¬(((q ^ (r + v + 1) : Nat) : Int) ∣ c2Of i0) := by
          intro hdiv
          apply hquad_nd
          obtain ⟨w, hw⟩ := hdiv
          simp only [c2Of, hk1_eq] at hw
          have hpow : q ^ (r + v + 1) = q ^ v * q ^ (r + 1) := by
            rw [← Nat.pow_add]; congr 1; omega
          have h1 : q ^ v * (k1'.natAbs * quadCoeff q k i0 1) = q ^ v * (q ^ (r + 1) * w.natAbs) := by
            have hna := congrArg Int.natAbs hw
            rw [Int.mul_assoc, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast,
                Int.natAbs_mul, Int.natAbs_natCast, hpow, Nat.mul_assoc] at hna
            exact hna
          have hmul : k1'.natAbs * quadCoeff q k i0 1 = q ^ (r + 1) * w.natAbs :=
            Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < q)) h1
          have hk1'_nd_nat : ¬(q ∣ k1'.natAbs) := by
            intro ⟨u, hu⟩; apply hk1_nd
            by_cases h0 : 0 ≤ k1'
            · refine ⟨(u : Int), ?_⟩
              have : k1' = (k1'.natAbs : Int) := by omega
              rw [this, hu, Int.natCast_mul]
            · refine ⟨-((u : Int)), ?_⟩
              have : k1' = -((k1'.natAbs : Int)) := by omega
              rw [this, hu, Int.natCast_mul, Int.mul_neg]
          exact (Nat.Coprime.pow_left (r + 1) (primeNat_gcd_eq_one hq.1 hk1'_nd_nat)).dvd_of_dvd_mul_left ⟨w.natAbs, hmul⟩
        have hD_bad := mul_mod_zero_count_le hq.1 (show 1 ≤ r + v + 1 by omega) hrv_lt (c2Of i0) hc2_nd
        simp only [Nat.add_sub_cancel] at hD_bad
        have hc2_le : (c2Of i0).natAbs ≤ H * M := by
          simp only [c2Of, Int.natAbs_mul, Int.natAbs_natCast]
          have hqlt : quadCoeff q k i0 1 < Ny := Nat.mod_lt _ hNy_pos
          exact Nat.mul_le_mul (by omega) (by omega)
        have hc1_le : (c1Of i0).natAbs ≤ 2 * H * M := by
          simp only [c1Of]
          have h1 := Int.natAbs_add_le (k1 * (linCoeff q k i0 1 : Int)) k2
          rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
          have hllt : linCoeff q k i0 1 < Ny := Nat.mod_lt _ hNy_pos
          have h2 : k1.natAbs * linCoeff q k i0 1 ≤ H * M := Nat.mul_le_mul (by omega) (by omega)
          have h3 : k2.natAbs ≤ H * M := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right H hM_pos)
          have e2 : 2 * H * M = H * M + H * M := by rw [Nat.two_mul, Nat.add_mul]
          omega
        have hL_w : 512 * M * M * M * ((c2Of i0).natAbs * Ny + 1) ≤ L := by
          have h1 : (c2Of i0).natAbs * Ny + 1 ≤ 2 * H * M * M := by
            have ha : (c2Of i0).natAbs * Ny ≤ H * M * M :=
              Nat.mul_le_mul hc2_le hNy_le_M
            have hb : 1 ≤ H * M * M := Nat.mul_pos (Nat.mul_pos hH hM_pos) hM_pos
            have e2 : 2 * H * M * M = H * M * M + H * M * M := by rw [Nat.two_mul, Nat.add_mul, Nat.add_mul]
            omega
          have hstep : 512 * M * M * M * ((c2Of i0).natAbs * Ny + 1) ≤ 1000 * M ^ 7 * H * H := by
            have h512 : 512 * 2 ≤ 1000 * M * M := by
              have hM5 : 5 ≤ M := by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk1_ge; rw [Nat.pow_one] at this
                have := Nat.le_mul_of_pos_left (q ^ k) (by omega : 0 < q - 1); omega
              have h25 : 25 ≤ M * M := Nat.mul_le_mul hM5 hM5
              have : 1000 * 25 ≤ 1000 * (M * M) := Nat.mul_le_mul_left 1000 h25
              rw [← Nat.mul_assoc] at this; omega
            have hH2 : H ≤ H * H := Nat.le_mul_of_pos_right H hH
            have e7 : M ^ 7 = (M * M * M * (M * M)) * (M * M) := by
              simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
            calc 512 * M * M * M * ((c2Of i0).natAbs * Ny + 1)
                ≤ 512 * M * M * M * (2 * H * M * M) := Nat.mul_le_mul_left _ h1
              _ = (512 * 2) * (M * M * M * (M * M)) * H := by ac_rfl
              _ ≤ (1000 * M * M) * (M * M * M * (M * M)) * (H * H) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_right _ h512) hH2
              _ = 1000 * M ^ 7 * H * H := by rw [e7]; ac_rfl
          exact Nat.le_trans hstep hL_big
        have hw := weyl_quad_sum_bound hNy_pos hNy_odd (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
          hM_Ny hLpos hns hM_err hchord (c1Of i0) (c2Of i0) (q ^ (r + v)) hD_bad hL_w
        rw [QC.normSq_mul, hphase_ns i0, RatQ.one_mul]
        apply RatQ.le_trans hw
        apply RatQ.add_le_add (RatQ.le_refl _)
        apply RatQ.div_le_div_of_pos _ (RatQ.ofNat_pos hLpos)
        rw [RatQ.ofNat_le_iff]
        have hsum_c : (c1Of i0).natAbs + (c2Of i0).natAbs + 1 ≤ 3 * H * M + 1 := by
          have e3 : 3 * H * M = 2 * H * M + H * M := by
            rw [show (3 : Nat) = 2 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]
          omega
        exact Nat.mul_le_mul_right Ny (Nat.mul_le_mul_right Ny (Nat.mul_le_mul_left (64 * M * M * M) hsum_c))
      let B_sq := RatQ.ofNat (q ^ (r + v) * Ny) +
          RatQ.ofNat (64 * M * M * M * (3 * H * M + 1) * Ny * Ny) / RatQ.ofNat L
      have hB_sq_nn : (0 : RatQ) ≤ B_sq := by
        rw [← RatQ.add_zero (0 : RatQ)]
        exact RatQ.add_le_add (RatQ.ofNat_nonneg _) (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos))
      have hcs := weyl_cs_outer units_r (fun i0 => phase i0 * Iquad i0) φ_r B_sq (by rw [hunits_len]; exact Nat.le_refl _) hB_sq_nn hpw_weyl
      apply normLe_of_normSq_le (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hB_pos))
      apply RatQ.le_trans hcs
      have hsq_eq : (RatQ.ofNat φ / RatQ.ofNat B) * (RatQ.ofNat φ / RatQ.ofNat B) =
          RatQ.ofNat (φ_r * φ_r) * (RatQ.ofNat (Ny * Ny) / RatQ.ofNat (B * B)) := by
        have h1 : (RatQ.ofNat φ / RatQ.ofNat B) * (RatQ.ofNat φ / RatQ.ofNat B) =
            RatQ.ofNat (φ * φ) / RatQ.ofNat (B * B) := by
          rw [RatQ.div_mul_div _ _ _ _ (RatQ.ofNat_ne_zero hB_pos) (RatQ.ofNat_ne_zero hB_pos),
              ← RatQ.ofNat_mul, ← RatQ.ofNat_mul]
        have h2 : RatQ.ofNat (φ_r * φ_r) * (RatQ.ofNat (Ny * Ny) / RatQ.ofNat (B * B)) =
            RatQ.ofNat (φ_r * φ_r * (Ny * Ny)) / RatQ.ofNat (B * B) := by
          change RatQ.ofNat _ * (RatQ.ofNat _ * (RatQ.ofNat _).inv) = RatQ.ofNat _ * (RatQ.ofNat _).inv
          rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul]
        rw [h1, h2, hφ_fac]
        congr 2; ac_rfl
      rw [hsq_eq]
      apply RatQ.mul_le_mul_of_nonneg_left _ (RatQ.ofNat_nonneg _)
      have h2BB_pos : 0 < 2 * B * B := Nat.mul_pos (Nat.mul_pos (by omega) hB_pos) hB_pos
      have hterm1 : RatQ.ofNat (q ^ (r + v) * Ny) ≤ RatQ.ofNat (Ny * Ny) / RatQ.ofNat (2 * B * B) := by
        rw [RatQ.le_div_iff (RatQ.ofNat_pos h2BB_pos), ← RatQ.ofNat_mul, RatQ.ofNat_le_iff]
        have hexp : r + v + 2 * (k / 24) + 1 ≤ k - r := by omega
        have hpow_le : q ^ (r + v) * (2 * B * B) ≤ Ny := by
          have h2_le_q : 2 ≤ q := by omega
          have hq1 : q ^ (r + v) * (B * B) * q ≤ Ny := by
            have eL : q ^ (r + v) * (B * B) * q = q ^ (r + v + 2 * (k / 24) + 1) := by
              simp only [B]
              rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_succ]; congr 1; omega
            rw [eL]; exact Nat.pow_le_pow_right (by omega) hexp
          calc q ^ (r + v) * (2 * B * B)
              = q ^ (r + v) * (B * B) * 2 := by ac_rfl
            _ ≤ q ^ (r + v) * (B * B) * q := Nat.mul_le_mul_left _ h2_le_q
            _ ≤ Ny := hq1
        calc q ^ (r + v) * Ny * (2 * B * B)
            = (q ^ (r + v) * (2 * B * B)) * Ny := by ac_rfl
          _ ≤ Ny * Ny := Nat.mul_le_mul_right Ny hpow_le
      have hterm2 : RatQ.ofNat (64 * M * M * M * (3 * H * M + 1) * Ny * Ny) / RatQ.ofNat L ≤
          RatQ.ofNat (Ny * Ny) / RatQ.ofNat (2 * B * B) := by
        apply ratQ_div_le_div_of_mul hLpos h2BB_pos
        have h1 : 64 * M * M * M * (3 * H * M + 1) * (2 * B * B) ≤ L := by
          have h3HM : 3 * H * M + 1 ≤ 4 * H * M := by
            have : 1 ≤ H * M := Nat.mul_pos hH hM_pos
            have e4 : 4 * H * M = 3 * H * M + H * M := by
              rw [show (4 : Nat) = 3 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]
            omega
          have hM6 : M * M * M * M * (B * B) ≤ M ^ 7 := by
            have hBB : B * B ≤ M * M := Nat.mul_le_mul hB_le_M hB_le_M
            have e7 : M ^ 7 = M * M * M * M * (M * M) * M := by
              simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
            rw [e7]
            exact Nat.le_trans (Nat.mul_le_mul_left _ hBB) (Nat.le_mul_of_pos_right _ hM_pos)
          have hH2 : H ≤ H * H := Nat.le_mul_of_pos_right H hH
          have hstep : 64 * M * M * M * (3 * H * M + 1) * (2 * B * B) ≤ 1000 * M ^ 7 * H * H := by
            calc 64 * M * M * M * (3 * H * M + 1) * (2 * B * B)
                ≤ 64 * M * M * M * (4 * H * M) * (2 * B * B) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3HM)
              _ = 512 * (M * M * M * M * (B * B)) * H := by ac_rfl
              _ ≤ 1000 * M ^ 7 * (H * H) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hM6) hH2
              _ = 1000 * M ^ 7 * H * H := by ac_rfl
          exact Nat.le_trans hstep hL_big
        calc 64 * M * M * M * (3 * H * M + 1) * Ny * Ny * (2 * B * B)
            = (Ny * Ny) * (64 * M * M * M * (3 * H * M + 1) * (2 * B * B)) := by ac_rfl
          _ ≤ (Ny * Ny) * L := Nat.mul_le_mul_left _ h1
      have hhalf_sum : RatQ.ofNat (Ny * Ny) / RatQ.ofNat (2 * B * B) +
          RatQ.ofNat (Ny * Ny) / RatQ.ofNat (2 * B * B) = RatQ.ofNat (Ny * Ny) / RatQ.ofNat (B * B) := by
        rw [← RatQ.add_div, ← RatQ.ofNat_add]
        have hBB_pos : 0 < B * B := Nat.mul_pos hB_pos hB_pos
        apply ratQ_div_eq_div_of_mul h2BB_pos hBB_pos
        rw [← Nat.two_mul]; ac_rfl
      rw [← hhalf_sum]
      exact RatQ.add_le_add hterm1 hterm2
  -- Combine `main + (actual - main)`!
  have hcomb := QC.normLe_add hmain_bd (QC.normLe_mono htotal_approx happrox_small)
  have heq_sum : sumList (units_r.map (fun i0 => phase i0 * Iquad i0)) +
      (sumList (units_r.map (fun i0 => sumList ((List.range Ny).map (fun y =>
          zpow ζ_φ (k1 * (fBij (i0, y) : Int)) * zpow ζ_m (k2 * ((i0 + y * q ^ r : Nat) : Int)))))) -
       sumList (units_r.map (fun i0 => phase i0 * Iquad i0))) =
      sumList (units_r.map (fun i0 => sumList ((List.range Ny).map (fun y =>
          zpow ζ_φ (k1 * (fBij (i0, y) : Int)) * zpow ζ_m (k2 * ((i0 + y * q ^ r : Nat) : Int)))))) := by
    apply QC.ext <;> simp only [QC.add_re, QC.add_im, QC.sub_re, QC.sub_im, RatQ.sub_eq_add_neg]
    · rw [RatQ.add_left_comm, RatQ.add_neg_cancel, RatQ.add_zero]
    · rw [RatQ.add_left_comm, RatQ.add_neg_cancel, RatQ.add_zero]
  rw [heq_sum] at hcomb
  have h2φ : RatQ.ofNat φ / RatQ.ofNat B + RatQ.ofNat φ / RatQ.ofNat B =
      RatQ.ofNat (2 * φ) / RatQ.ofNat B := by
    rw [← RatQ.add_div, ← RatQ.ofNat_add, ← Nat.two_mul]
  rwa [h2φ] at hcomb

/-! ### Block C4b: 6D Character-Sum Affine Formula, Reindexing, and `char_sum_6d_bound` -/

/-- Exact affine coefficients `(α, β)` for `jVal m φ e t d = (α + β * iSeq m t) % m`. -/
def alphaVal (q k e d : Nat) : Nat :=
  let m := q ^ k
  let φ := (q - 1) * q ^ (k - 1)
  let invD := invUnit m φ (denomVal m e (lamVal m d))
  if e == 1 then invD % m else ((m - 1) * invD) % m

def betaVal (q k e d : Nat) : Nat :=
  let m := q ^ k
  let φ := (q - 1) * q ^ (k - 1)
  let lam := lamVal m d
  let invD := invUnit m φ (denomVal m e lam)
  ((m - (1 + lam) % m) * invD) % m

/-- `jVal` is an exact unit-slope affine function of `iSeq m t` modulo `m = q^k`! -/
theorem jVal_affine_form {q k e d : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k)
    (he : e = 1 ∨ e = 2) (hd : d ∈ lambdaSet q ((q - 1) * q ^ (k - 1)) e) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    let lam := lamVal m d
    let denom := denomVal m e lam
    let α := alphaVal q k e d
    let β := betaVal q k e d
    α < m ∧ β < m ∧ α % q ≠ 0 ∧ β % q ≠ 0 ∧
    (β * denom + (1 + lam)) % m = 0 ∧
    (∀ t, jVal m φ e t d = (α + β * iSeq m t) % m) := by
  intro m φ lam denom α β
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm5 : 5 ≤ m := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hm_pos : 0 < m := by omega
  have hq_dvd_m : q ∣ m := by
    have : q ^ 1 ∣ q ^ k := pow_dvd_pow_of_le q hk; rwa [Nat.pow_one] at this
  have hd_filt := List.mem_filter.mp hd
  have hg1 : goodCross q d = true := (Bool.and_eq_true _ _).mp hd_filt.2 |>.1
  have hg2 : goodCross q (d + e) = true := (Bool.and_eq_true _ _).mp hd_filt.2 |>.2
  have hdenom_c : denom % q ≠ 0 := denomVal_coprime hq hk he hg2
  have hinv := invUnit_props hq hk hdenom_c
  dsimp only at hinv
  have h1lam_c : (1 + lam) % q ≠ 0 := by
    intro h0
    have hgu := goodCross_unit hq hk hg1
    dsimp only at hgu
    apply hgu
    have hmod_eq : ((m - 2) ^ d + 1) % q = (1 + lam) % q := by
      simp only [lam, lamVal]
      rw [Nat.add_comm ((m - 2) ^ d) 1, Nat.add_mod 1, Nat.add_mod 1, Nat.mod_mod_of_dvd _ hq_dvd_m]
    exact Nat.dvd_of_mod_eq_zero (by rw [hmod_eq, h0])
  have hα_lt : α < m := by
    simp only [α, alphaVal]; split <;> exact Nat.mod_lt _ hm_pos
  have hβ_lt : β < m := by
    simp only [β, betaVal]; exact Nat.mod_lt _ hm_pos
  have hα_c : α % q ≠ 0 := by
    simp only [α, alphaVal]
    rcases he with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte]
      rw [Nat.mod_mod_of_dvd _ hq_dvd_m]; exact hinv.2.1
    · simp only [show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_mod_of_dvd _ hq_dvd_m]
      intro h0
      rcases primeNat_dvd_mul hq.1 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
      · have hmq : m % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd_m
        have hm1q : (m - 1) % q = 0 := Nat.mod_eq_zero_of_dvd h1
        have hadd : (m - 1) + 1 = m := by omega
        have h1q : 1 % q = 0 := by
          have := congrArg (· % q) hadd
          rw [Nat.add_mod, hm1q, Nat.zero_add, Nat.mod_mod, hmq] at this
          exact this
        rw [Nat.mod_eq_of_lt (by omega)] at h1q; omega
      · exact hinv.2.1 (Nat.mod_eq_zero_of_dvd h2)
  have hβ_c : β % q ≠ 0 := by
    simp only [β, betaVal]
    rw [Nat.mod_mod_of_dvd _ hq_dvd_m]
    intro h0
    rcases primeNat_dvd_mul hq.1 (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
    · apply h1lam_c
      have hsubq : (m - (1 + lam) % m) % q = 0 := Nat.mod_eq_zero_of_dvd h1
      have hlt : (1 + lam) % m < m := Nat.mod_lt _ hm_pos
      have hadd : (m - (1 + lam) % m) + (1 + lam) % m = m := by omega
      have hmod := congrArg (· % q) hadd
      rw [Nat.add_mod, hsubq, Nat.zero_add, Nat.mod_mod, Nat.mod_mod_of_dvd _ hq_dvd_m,
          Nat.mod_eq_zero_of_dvd hq_dvd_m] at hmod
      exact hmod
    · exact hinv.2.1 (Nat.mod_eq_zero_of_dvd h2)
  have hβ_denom : (β * denom + (1 + lam)) % m = 0 := by
    simp only [β, betaVal]
    have hmul : (((m - (1 + lam) % m) * invUnit m φ denom) % m * denom) % m =
        ((m - (1 + lam) % m) % m) := by
      have e1 : (((m - (1 + lam) % m) * invUnit m φ denom) % m * denom) % m =
          ((m - (1 + lam) % m) * (denom * invUnit m φ denom)) % m := by
        rw [Nat.mul_mod (_ % m), Nat.mod_mod, ← Nat.mul_mod]
        congr 1; ac_rfl
      rw [e1, Nat.mul_mod (m - _), hinv.1, Nat.mul_one, Nat.mod_mod]
    have hlt : (1 + lam) % m < m := Nat.mod_lt _ hm_pos
    have hadd : (m - (1 + lam) % m) + (1 + lam) % m = m := by omega
    have hlt2 : m - (1 + lam) % m < m := by
      have hne0 : (1 + lam) % m ≠ 0 := by
        intro h0; exact h1lam_c (by rw [← Nat.mod_mod_of_dvd (1 + lam) hq_dvd_m, h0, Nat.zero_mod])
      omega
    rw [Nat.add_mod, hmul, Nat.mod_eq_of_lt hlt2, hadd, Nat.mod_self]
  refine ⟨hα_lt, hβ_lt, hα_c, hβ_c, hβ_denom, ?_⟩
  intro t
  have hi_p := (iSeq_props hq hk).1 t
  let i := iSeq m t
  let ip := (i * lam) % m
  have hip_lt : ip < m := Nat.mod_lt _ hm_pos
  have hi_lt : i < m := hi_p.2.1
  -- Show `(rhs - (c_e + (m - (1 + lam) % m) * i)) ≡ 0 (mod m)`:
  have hmod_inv : ∀ X Y : Nat, X % m = Y % m →
      (X % m * invUnit m φ denom) % m = (Y * invUnit m φ denom) % m := fun X Y hXY => by
    rw [Nat.mul_mod (X % m), Nat.mod_mod, hXY, ← Nat.mul_mod]
  have h1lam_lt : (1 + lam) % m < m := Nat.mod_lt _ hm_pos
  have hneg_i : ((m - (1 + lam) % m) * i + (i + ip)) % m = 0 := by
    have hip_eq : (i + ip) % m = ((1 + lam) * i) % m := by
      simp only [ip]
      rw [Nat.add_mod i, Nat.mod_mod, ← Nat.add_mod, Nat.add_mul, Nat.one_mul, Nat.mul_comm lam i]
    have hstep : ((1 + lam) * i) % m = (((1 + lam) % m) * i) % m := by
      rw [Nat.mul_mod (1 + lam) i, Nat.mul_mod ((1 + lam) % m) i, Nat.mod_mod]
    rw [Nat.add_mod, hip_eq, hstep, ← Nat.add_mod, ← Nat.add_mul,
        show (m - (1 + lam) % m) + (1 + lam) % m = m by omega, Nat.mul_mod_right]
  have hαβ_eq : (α + β * i) % m =
      (((if e == 1 then 1 else m - 1) + (m - (1 + lam) % m) * i) * invUnit m φ denom) % m := by
    simp only [α, alphaVal, β, betaVal]
    rcases he with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod (_ % m), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      congr 1
      rw [Nat.add_mul, Nat.one_mul]
      have : (m - (1 + lam) % m) * invUnit m φ denom * i = (m - (1 + lam) % m) * i * invUnit m φ denom := by ac_rfl
      rw [this]
    · simp only [show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod (_ % m), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      congr 1
      rw [Nat.add_mul]
      have : (m - (1 + lam) % m) * invUnit m φ denom * i = (m - (1 + lam) % m) * i * invUnit m φ denom := by ac_rfl
      rw [this]
  rw [hαβ_eq]
  unfold jVal; dsimp only
  change ((if e == 1 then (1 + 2 * m - i - ip) % m else (3 * m - 1 - i - ip) % m) * invUnit m φ denom) % m = _
  rcases he with rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte]
    apply hmod_inv
    apply mod_add_cancel_right hm_pos (c := i + ip)
    have hL : (1 + 2 * m - i - ip) + (i + ip) = 1 + 2 * m := by omega
    rw [hL, show 1 + 2 * m = 1 + m * 2 by ac_rfl, Nat.add_mul_mod_self_left,
        Nat.add_assoc, Nat.add_mod 1, hneg_i, Nat.add_zero, Nat.mod_mod]
  · simp only [show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    apply hmod_inv
    apply mod_add_cancel_right hm_pos (c := i + ip)
    have hL : (3 * m - 1 - i - ip) + (i + ip) = (m - 1) + m * 2 := by omega
    rw [hL, Nat.add_mul_mod_self_left, Nat.add_assoc, Nat.add_mod (m - 1), hneg_i, Nat.add_zero, Nat.mod_mod]

/-- Injectivity of `d ↦ lamVal m d` on `d < φ`. -/
theorem lamVal_inj {q k d1 d2 : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k)
    (hd1 : d1 < (q - 1) * q ^ (k - 1)) (hd2 : d2 < (q - 1) * q ^ (k - 1))
    (heq : lamVal (q ^ k) d1 = lamVal (q ^ k) d2) : d1 = d2 := by
  have hi_p := iSeq_props hq hk
  dsimp only at hi_p
  apply hi_p.2.1 d1 d2 hd1 hd2
  simp only [iSeq, Nat.pow_succ]
  rw [Nat.mul_mod, Nat.mul_mod ((q ^ k - 2) ^ d2)]
  change (lamVal (q ^ k) d1 * ((q ^ k - 2) % q ^ k)) % q ^ k =
         (lamVal (q ^ k) d2 * ((q ^ k - 2) % q ^ k)) % q ^ k
  rw [heq]

/-- Constant count of valid `t < φ` for every `d ∈ lambdaSet`: exactly `(q - 2) * q^(k - 1)`! -/
theorem validT_card {q k e d : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k)
    (he : e = 1 ∨ e = 2) (hd : d ∈ lambdaSet q ((q - 1) * q ^ (k - 1)) e) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    ((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).length = (q - 2) * q ^ (k - 1) := by
  intro m φ
  have hq5 := IsQualifyingPrime_ge5 hq
  have hq_pos : 0 < q := by omega
  have hq_dvd_m : q ∣ m := by
    have : q ^ 1 ∣ q ^ k := pow_dvd_pow_of_le q hk; rwa [Nat.pow_one] at this
  obtain ⟨_, _, hα_c, hβ_c, _, hj_eq⟩ := jVal_affine_form hq hk he hd
  let α := alphaVal q k e d
  let β := betaVal q k e d
  let hi_p := iSeq_props hq hk
  let hdlog := dlog_props hq hk
  let goodA := (List.range q).filter (fun a => (a != 0) && ((α + β * a) % q != 0))
  have hgoodA_len : goodA.length = q - 2 := by
    have hβ_inv : ∃ b_inv : Nat, b_inv < q ∧ (β * b_inv) % q = 1 := by
      have hi1 := invUnit_props (q := q) (k := 1) hq (by omega) hβ_c
      simp only [Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hi1
      exact ⟨invUnit q (q - 1) β, hi1.2.2, hi1.1⟩
    obtain ⟨b_inv, _, hb_inv⟩ := hβ_inv
    let a0 := ((q - α % q) * b_inv) % q
    have ha0_lt : a0 < q := Nat.mod_lt _ hq_pos
    have ha0_root : (α + β * a0) % q = 0 := by
      have h1 : (β * a0) % q = (q - α % q) % q := by
        simp only [a0]
        rw [Nat.mul_mod β, Nat.mod_mod, ← Nat.mul_mod,
            show β * ((q - α % q) * b_inv) = (q - α % q) * (β * b_inv) by ac_rfl,
            Nat.mul_mod (q - _), hb_inv, Nat.mul_one, Nat.mod_mod]
      have hlt : α % q < q := Nat.mod_lt α hq_pos
      have hadd : α % q + (q - α % q) = q := by omega
      have hα_c' : α % q ≠ 0 := hα_c
      have hlt2 : q - α % q < q := by omega
      rw [Nat.add_mod, h1, Nat.mod_eq_of_lt hlt2, hadd, Nat.mod_self]
    have ha0_ne0 : a0 ≠ 0 := by
      intro h0; rw [h0, Nat.mul_zero, Nat.add_zero] at ha0_root; exact hα_c ha0_root
    have huniq : ∀ a, a < q → (α + β * a) % q = 0 → a = a0 := by
      intro a ha hroot
      have hdiff_0 : ((β * (if a ≤ a0 then a0 - a else a - a0)) % q) = 0 := by
        by_cases hle : a ≤ a0
        · simp only [hle, ↓reduceIte]
          rw [← Nat.zero_mod q]
          apply mod_add_cancel_right hq_pos (c := α + β * a)
          have heq : β * (a0 - a) + (α + β * a) = α + β * a0 := by
            have := Nat.mul_sub_left_distrib β a0 a
            have hle2 : β * a ≤ β * a0 := Nat.mul_le_mul_left β hle
            omega
          rw [heq, ha0_root, Nat.zero_add, hroot]
        · simp only [hle, ↓reduceIte]
          rw [← Nat.zero_mod q]
          apply mod_add_cancel_right hq_pos (c := α + β * a0)
          have heq : β * (a - a0) + (α + β * a0) = α + β * a := by
            have := Nat.mul_sub_left_distrib β a a0
            have hle2 : β * a0 ≤ β * a := Nat.mul_le_mul_left β (by omega)
            omega
          rw [heq, hroot, Nat.zero_add, ha0_root]
      rcases primeNat_dvd_mul hq.1 (Nat.dvd_of_mod_eq_zero hdiff_0) with hβd | hdd
      · exact absurd (Nat.mod_eq_zero_of_dvd hβd) hβ_c
      · by_cases hle : a ≤ a0
        · simp only [hle, ↓reduceIte] at hdd
          obtain ⟨w, hw⟩ := hdd
          have hw0 : w = 0 := by
            by_cases h0 : w = 0
            · exact h0
            · have : q ≤ q * w := Nat.le_mul_of_pos_right q (by omega); omega
          have : a0 - a = 0 := by rw [hw, hw0, Nat.mul_zero]
          omega
        · simp only [hle, ↓reduceIte] at hdd
          obtain ⟨w, hw⟩ := hdd
          have hw0 : w = 0 := by
            by_cases h0 : w = 0
            · exact h0
            · have : q ≤ q * w := Nat.le_mul_of_pos_right q (by omega); omega
          have : a - a0 = 0 := by rw [hw, hw0, Nat.mul_zero]
          omega
    have hsplit : ∀ (l : List Nat), l.length =
        (l.filter (fun a => (a != 0) && ((α + β * a) % q != 0))).length +
        (l.filter (fun a => !((a != 0) && ((α + β * a) % q != 0)))).length := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.length_cons, List.filter_cons]
        cases ((x != 0) && ((α + β * x) % q != 0)) <;> simp [ih] <;> omega
    have hcomp_len : ((List.range q).filter (fun a => !((a != 0) && ((α + β * a) % q != 0)))).length = 2 := by
      have hle2 : ((List.range q).filter (fun a => !((a != 0) && ((α + β * a) % q != 0)))).length ≤ [0, a0].length := by
        apply nodup_len_le_of_inj (f := id)
        · exact list_nodup_filter _ List.nodup_range
        · intro _ _ _ _ h; exact h
        · intro a ha
          rw [List.mem_filter, List.mem_range] at ha
          have hor : a = 0 ∨ (α + β * a) % q = 0 := by
            by_cases h1 : a = 0
            · exact Or.inl h1
            · right; by_cases h2 : (α + β * a) % q = 0
              · exact h2
              · exfalso; have htrue : ((a != 0) && ((α + β * a) % q != 0)) = true := by
                  simp [h1, h2]
                rw [htrue] at ha; cases ha.2
          rcases hor with rfl | hroot
          · exact List.mem_cons_self ..
          · rw [huniq a ha.1 hroot]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hge2 : [0, a0].length ≤ ((List.range q).filter (fun a => !((a != 0) && ((α + β * a) % q != 0)))).length := by
        apply nodup_len_le_of_inj (f := id)
        · exact List.nodup_cons.mpr ⟨by simp [ha0_ne0.symm], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
        · intro _ _ _ _ h; exact h
        · intro a ha
          rw [List.mem_filter, List.mem_range]
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨hq_pos, by simp⟩
          · rcases List.mem_cons.mp ha' with rfl | hnil
            · exact ⟨ha0_lt, by simp [ha0_root]⟩
            · cases hnil
      simp only [List.length_cons, List.length_nil] at hle2 hge2; omega
    have htot := hsplit (List.range q)
    rw [List.length_range, hcomp_len] at htot
    change q = goodA.length + 2 at htot
    omega
  -- Biject `t ∈ validT` with `(a, b) ∈ goodA × List.range (q^(k-1))` via `x = a + q * b`:
  let pairsAB := goodA.flatMap (fun a => (List.range (q ^ (k - 1))).map (fun b => (a, b)))
  have hpairsAB_len : pairsAB.length = (q - 2) * q ^ (k - 1) := by
    have hfl : ∀ (l : List Nat),
        (l.flatMap (fun a => (List.range (q ^ (k - 1))).map (fun b => (a, b)))).length =
        l.length * q ^ (k - 1) := by
      intro l; induction l with
      | nil => simp
      | cons u t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, List.length_cons, ih]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hfl goodA, hgoodA_len]
  have hpairsAB_nd : pairsAB.Nodup := by
    have hnd : ∀ (l : List Nat), l.Nodup →
        (l.flatMap (fun a => (List.range (q ^ (k - 1))).map (fun b => (a, b)))).Nodup := by
      intro l hl; induction l with
      | nil => exact List.nodup_nil
      | cons u t ih =>
        have ⟨hu, ht⟩ := List.nodup_cons.mp hl
        rw [List.flatMap_cons]
        apply list_nodup_append
        · have hm : ∀ (ys : List Nat), ys.Nodup → (ys.map (fun b => (u, b))).Nodup := by
            intro ys hys; induction ys with
            | nil => exact List.nodup_nil
            | cons y0 yt ihy =>
              have ⟨hy0, hyt⟩ := List.nodup_cons.mp hys
              refine List.nodup_cons.mpr ⟨?_, ihy hyt⟩
              intro hm; obtain ⟨y', hy', heq⟩ := List.mem_map.mp hm
              have hyeq : y' = y0 := congrArg Prod.snd heq; subst hyeq; exact hy0 hy'
          exact hm _ List.nodup_range
        · exact ih ht
        · intro p hp hm
          obtain ⟨y1, _, rfl⟩ := List.mem_map.mp hp
          simp only [List.mem_flatMap, List.mem_map] at hm
          obtain ⟨u2, hu2, _, _, heq⟩ := hm
          have hueq : u2 = u := congrArg Prod.fst heq; subst hueq; exact hu hu2
    exact hnd goodA (list_nodup_filter _ List.nodup_range)
  have hm_split : m = q * q ^ (k - 1) := by
    simp only [m]
    have hk1 : k = (k - 1) + 1 := by omega
    calc q ^ k = q ^ ((k - 1) + 1) := congrArg (q ^ ·) hk1
      _ = q ^ (k - 1) * q := Nat.pow_succ q (k - 1)
      _ = q * q ^ (k - 1) := Nat.mul_comm _ _
  have hle1 : ((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).length ≤ pairsAB.length := by
    apply nodup_len_le_of_inj (f := fun t => (iSeq m t % q, iSeq m t / q))
    · exact list_nodup_filter _ List.nodup_range
    · intro t1 ht1 t2 ht2 heq
      rw [List.mem_filter, List.mem_range] at ht1 ht2
      have h1 : iSeq m t1 % q = iSeq m t2 % q := congrArg Prod.fst heq
      have h2 : iSeq m t1 / q = iSeq m t2 / q := congrArg Prod.snd heq
      have hiseq : iSeq m t1 = iSeq m t2 := by
        have e1 := Nat.div_add_mod (iSeq m t1) q
        have e2 := Nat.div_add_mod (iSeq m t2) q
        rw [← e1, ← e2, h1, h2]
      exact hi_p.2.1 t1 t2 ht1.1 ht2.1 hiseq
    · intro t ht
      rw [List.mem_filter, List.mem_range] at ht
      have hp := hi_p.1 t
      have hi_c : iSeq m t % q ≠ 0 := hp.2.2
      have hjc : jVal m φ e t d % q ≠ 0 := by simpa using ht.2
      have hab_c : (α + β * (iSeq m t % q)) % q ≠ 0 := by
        have hjq : jVal m φ e t d % q = (α + β * (iSeq m t % q)) % q := by
          rw [hj_eq t, Nat.mod_mod_of_dvd _ hq_dvd_m]
          change (α + β * iSeq m t) % q = (α + β * (iSeq m t % q)) % q
          rw [Nat.add_mod α, Nat.mul_mod β (iSeq m t), ← Nat.mod_mod (iSeq m t) q, ← Nat.mul_mod β, ← Nat.add_mod α, Nat.mod_mod]
        rwa [← hjq]
      simp only [pairsAB, List.mem_flatMap, List.mem_map, List.mem_range, goodA, List.mem_filter]
      refine ⟨iSeq m t % q, ⟨Nat.mod_lt _ hq_pos, by simp [hi_c, hab_c]⟩,
              iSeq m t / q, ?_, rfl⟩
      have hxlt : iSeq m t < q * q ^ (k - 1) := hm_split ▸ hp.2.1
      exact Nat.div_lt_of_lt_mul hxlt
  have hle2 : pairsAB.length ≤ ((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).length := by
    apply nodup_len_le_of_inj (f := fun p => dlog hq hk (p.1 + q * p.2))
    · exact hpairsAB_nd
    · intro p1 hp1 p2 hp2 heq
      simp only [pairsAB, List.mem_flatMap, List.mem_map, List.mem_range, goodA, List.mem_filter] at hp1 hp2
      obtain ⟨a1, ⟨ha1_lt, ha1_c⟩, b1, hb1_lt, rfl⟩ := hp1
      obtain ⟨a2, ⟨ha2_lt, ha2_c⟩, b2, hb2_lt, rfl⟩ := hp2
      have ha1_ne0 : a1 ≠ 0 := by have := (Bool.and_eq_true _ _).mp ha1_c |>.1; simpa using this
      have ha2_ne0 : a2 ≠ 0 := by have := (Bool.and_eq_true _ _).mp ha2_c |>.1; simpa using this
      have hx1_lt : a1 + q * b1 < m := by
        rw [hm_split]
        have : q * b1 + q ≤ q * q ^ (k - 1) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left q (by omega)
        omega
      have hx2_lt : a2 + q * b2 < m := by
        rw [hm_split]
        have : q * b2 + q ≤ q * q ^ (k - 1) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left q (by omega)
        omega
      have hx1_c : (a1 + q * b1) % q ≠ 0 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1_lt]; exact ha1_ne0
      have hx2_c : (a2 + q * b2) % q ≠ 0 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha2_lt]; exact ha2_ne0
      have hxeq : a1 + q * b1 = a2 + q * b2 := by
        have h1 := (hdlog.1 _ hx1_c).2; rw [Nat.mod_eq_of_lt hx1_lt] at h1
        have h2 := (hdlog.1 _ hx2_c).2; rw [Nat.mod_eq_of_lt hx2_lt] at h2
        have h3 := congrArg (iSeq m) heq; rw [h1, h2] at h3; exact h3
      have haeq : a1 = a2 := by
        have := congrArg (· % q) hxeq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1_lt, Nat.mod_eq_of_lt ha2_lt] at this
        exact this
      have hbeq : b1 = b2 := Nat.eq_of_mul_eq_mul_left hq_pos (by omega)
      rw [haeq, hbeq]
    · intro p hp
      simp only [pairsAB, List.mem_flatMap, List.mem_map, List.mem_range, goodA, List.mem_filter] at hp
      obtain ⟨a, ⟨ha_lt, ha_c⟩, b, hb_lt, rfl⟩ := hp
      have ha_ne0 : a ≠ 0 := by have := (Bool.and_eq_true _ _).mp ha_c |>.1; simpa using this
      have hab_c : (α + β * a) % q ≠ 0 := by have := (Bool.and_eq_true _ _).mp ha_c |>.2; simpa using this
      have hx_lt : a + q * b < m := by
        rw [hm_split]
        have : q * b + q ≤ q * q ^ (k - 1) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left q (by omega)
        omega
      have hx_c : (a + q * b) % q ≠ 0 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt]; exact ha_ne0
      rw [List.mem_filter, List.mem_range]
      refine ⟨(hdlog.1 _ hx_c).1, ?_⟩
      have hiseq : iSeq m (dlog hq hk (a + q * b)) = a + q * b := by
        rw [(hdlog.1 _ hx_c).2, Nat.mod_eq_of_lt hx_lt]
      have hjq : jVal m φ e (dlog hq hk (a + q * b)) d % q = (α + β * a) % q := by
        rw [hj_eq, hiseq, Nat.mod_mod_of_dvd _ hq_dvd_m, Nat.add_mod α, Nat.mul_mod β,
            Nat.add_mul_mod_self_left, ← Nat.mul_mod, ← Nat.add_mod]
      simp [hjq, hab_c]
  omega

/-- Reindex `validPairs q k e` as outer sum over `d ∈ lambdaSet`, inner sum over valid `t`. -/
theorem sumList_validPairs_swap (q k e : Nat) (g : Nat × Nat → QC) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    sumList ((validPairs q k e).map g) =
    sumList ((lambdaSet q φ e).map (fun d =>
      sumList (((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).map (fun t => g (t, d))))) := by
  intro m φ
  let rhsList := (lambdaSet q φ e).flatMap (fun d =>
    ((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).map (fun t => (t, d)))
  have hnd_lam : (lambdaSet q φ e).Nodup := list_nodup_filter _ List.nodup_range
  have hnd_vp : (validPairs q k e).Nodup := by
    apply list_nodup_filter
    have hnd_fm : ∀ (l : List Nat), l.Nodup →
        (l.flatMap (fun t => (lambdaSet q φ e).map (fun d => (t, d)))).Nodup := by
      intro l hl; induction l with
      | nil => exact List.nodup_nil
      | cons u t ih =>
        have ⟨hu, ht⟩ := List.nodup_cons.mp hl
        rw [List.flatMap_cons]
        apply list_nodup_append
        · have hm : ∀ (ds : List Nat), ds.Nodup → (ds.map (fun d => (u, d))).Nodup := by
            intro ds hds; induction ds with
            | nil => exact List.nodup_nil
            | cons d0 dt ihd =>
              have ⟨hd0, hdt⟩ := List.nodup_cons.mp hds
              refine List.nodup_cons.mpr ⟨?_, ihd hdt⟩
              intro hm; obtain ⟨d', hd', heq⟩ := List.mem_map.mp hm
              have hdeq : d' = d0 := congrArg Prod.snd heq; subst hdeq; exact hd0 hd'
          exact hm _ hnd_lam
        · exact ih ht
        · intro p hp hm
          obtain ⟨d1, _, rfl⟩ := List.mem_map.mp hp
          simp only [List.mem_flatMap, List.mem_map] at hm
          obtain ⟨u2, hu2, _, _, heq⟩ := hm
          have hueq : u2 = u := congrArg Prod.fst heq; subst hueq; exact hu hu2
    exact hnd_fm (List.range φ) List.nodup_range
  have hnd_rhs : rhsList.Nodup := by
    have hnd_fm : ∀ (ds : List Nat), ds.Nodup →
        (ds.flatMap (fun d => ((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).map (fun t => (t, d)))).Nodup := by
      intro ds hds; induction ds with
      | nil => exact List.nodup_nil
      | cons d0 dt ihd =>
        have ⟨hd0, hdt⟩ := List.nodup_cons.mp hds
        rw [List.flatMap_cons]
        apply list_nodup_append
        · have hm : ∀ (ts : List Nat), ts.Nodup → (ts.map (fun t => (t, d0))).Nodup := by
            intro ts hts; induction ts with
            | nil => exact List.nodup_nil
            | cons t0 tt iht =>
              have ⟨ht0, htt⟩ := List.nodup_cons.mp hts
              refine List.nodup_cons.mpr ⟨?_, iht htt⟩
              intro hm; obtain ⟨t', ht', heq⟩ := List.mem_map.mp hm
              have hteq : t' = t0 := congrArg Prod.fst heq; subst hteq; exact ht0 ht'
          exact hm _ (list_nodup_filter _ List.nodup_range)
        · exact ihd hdt
        · intro p hp hm
          obtain ⟨t1, _, rfl⟩ := List.mem_map.mp hp
          simp only [List.mem_flatMap, List.mem_map] at hm
          obtain ⟨d2, hd2, _, _, heq⟩ := hm
          have hdeq : d2 = d0 := congrArg Prod.snd heq; subst hdeq; exact hd0 hd2
    exact hnd_fm (lambdaSet q φ e) hnd_lam
  have hbij : sumList ((validPairs q k e).map (fun p => g (id p))) = sumList (rhsList.map g) := by
    apply sumList_perm_bij (validPairs q k e) rhsList id g hnd_vp hnd_rhs
    · intro p hp
      simp only [validPairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range] at hp
      obtain ⟨⟨t, ht, d, hd, rfl⟩, hj⟩ := hp
      simp only [rhsList, id, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨d, hd, t, ⟨ht, hj⟩, rfl⟩
    · intro _ _ _ _ h; exact h
    · intro p hp
      simp only [rhsList, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hp
      obtain ⟨d, hd, t, ⟨ht, hj⟩, rfl⟩ := hp
      refine ⟨(t, d), ?_, rfl⟩
      simp only [validPairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨⟨t, ht, d, hd, rfl⟩, hj⟩
  change sumList ((validPairs q k e).map (fun p => g (id p))) = _
  rw [hbij, sumList_flatMap_QC]
  congr 1; apply List.map_congr_left; intro d _
  rw [List.map_map]; rfl

/-- The 6D character function for a point `(t, d) ∈ validPairs q k e`. -/
noncomputable def char6Term {q k : Nat} (hq : IsQualifyingPrime q) (hk1 : 1 ≤ k)
    (e : Nat) (ζ_φ ζ_m : QC) (k1 k2 k3 k4 k5 k6 : Int) (p : Nat × Nat) : QC :=
  let m := q ^ k
  let φ := (q - 1) * q ^ (k - 1)
  let t := p.1
  let d := p.2
  let j := jVal m φ e t d
  zpow ζ_φ (k1 * (t : Int)) *
  zpow ζ_φ (k2 * (((t + d) % φ : Nat) : Int)) *
  zpow ζ_φ (k3 * (dlog hq hk1 j : Int)) *
  zpow ζ_m (k4 * (iSeq m t : Int)) *
  zpow ζ_m (k5 * (iSeq m (t + d) : Int)) *
  zpow ζ_m (k6 * (j : Int))

/-- **SHARED 6D INNER-`t` QUADRATIC PHASE APPROXIMATION (`char_sum_6d_inner_approx`):**
    For fixed `d ∈ lambdaSet q φ e`, reindexes `t ∈ validT d` bijectively by
    `(i0, y) ∈ goodI0 d × List.range Ny` and approximates the inner `t`-sum by
    `∑_{i0 ∈ goodI0 d} phase(d, i0) * ∑_{y < Ny} ζ_Ny^(c1(d,i0)*y + c2(d,i0)*tri y)`
    with total error `≤ φ * (64 * M³ * H / L)`! -/
theorem char_sum_6d_inner_approx {q k e d H L : Nat} {ζ : QC}
    (hq : IsQualifyingPrime q) (hk : 4 ≤ k) (he : e = 1 ∨ e = 2)
    (hd : d ∈ lambdaSet q ((q - 1) * q ^ (k - 1)) e)
    (_hH : 1 ≤ H) (hLpos : 0 < L) (hns : normSq ζ = 1)
    (hM_err : NormLe (pow ζ ((q - 1) * q ^ k) - 1) (RatQ.ofNat (4 * ((q - 1) * q ^ k)) / RatQ.ofNat L))
    (hchord : ∀ a, 1 ≤ a → a < (q - 1) * q ^ k →
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (Nat.min a ((q - 1) * q ^ k - a)) / RatQ.ofNat ((q - 1) * q ^ k)) *
        (RatQ.ofNat (Nat.min a ((q - 1) * q ^ k - a)) / RatQ.ofNat ((q - 1) * q ^ k))) ≤ normSq (pow ζ a - 1))
    (k1 k2 k3 k4 k5 k6 : Int)
    (hk1 : k1.natAbs < H) (hk2 : k2.natAbs < H) (hk3 : k3.natAbs < H)
    (_hk4 : k4.natAbs < H) (hk5 : k5.natAbs < H) (hk6 : k6.natAbs < H) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    let M := (q - 1) * m
    let r := (k + 2) / 3
    let Ny := q ^ (k - r)
    let ζ_φ := pow ζ q
    let ζ_m := pow ζ (q - 1)
    let ζ_Ny := pow ζ ((q - 1) * q ^ r)
    let α := alphaVal q k e d
    let β := betaVal q k e d
    let lam := lamVal m d
    let goodI0 := (List.range (q ^ r)).filter (fun i0 : Nat => (i0 % q != 0) && (((α + β * i0) % q) != 0))
    let K12 := k1 + k2
    let j0Of : Nat → Nat := fun i0 => (α + β * i0) % m
    let c1Of : Nat → Int := fun i0 =>
      K12 * (linCoeff q k i0 1 : Int) + k3 * (linCoeff q k (j0Of i0) β : Int) +
      k4 + k5 * (lam : Int) + k6 * (β : Int)
    let c2Of : Nat → Int := fun i0 =>
      K12 * (quadCoeff q k i0 1 : Int) + k3 * (quadCoeff q k (j0Of i0) β : Int)
    let phase6 : Nat → QC := fun i0 =>
      zpow ζ_φ (k2 * (d : Int) + K12 * (dlog hq (show 1 ≤ k by omega) i0 : Int) +
                k3 * (dlog hq (show 1 ≤ k by omega) (j0Of i0) : Int)) *
      zpow ζ_m (k4 * (i0 : Int) + k5 * ((i0 * lam : Nat) : Int) + k6 * (j0Of i0 : Int))
    NormLe
      (sumList (((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).map
          (fun t => char6Term hq (show 1 ≤ k by omega) e ζ_φ ζ_m k1 k2 k3 k4 k5 k6 (t, d))) -
       sumList (goodI0.map (fun i0 => phase6 i0 *
          sumList ((List.range Ny).map (fun y : Nat => zpow ζ_Ny (c1Of i0 * (y : Int) + c2Of i0 * (tri y : Int)))))))
      (RatQ.ofNat φ * (RatQ.ofNat (64 * M * M * M * H) / RatQ.ofNat L)) := by
  intro m φ M r Ny ζ_φ ζ_m ζ_Ny α β lam goodI0 K12 j0Of c1Of c2Of phase6
  have hq5 := IsQualifyingPrime_ge5 hq
  have hk1_ge : 1 ≤ k := by omega
  have hr2 : 2 ≤ r := by omega
  have h2r_le : 2 * r ≤ k := by omega
  let φ_r := (q - 1) * q ^ (r - 1)
  have hm_pos : 1 ≤ m := Nat.pow_pos (by omega)
  have hφ_pos : 1 ≤ φ := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hNy_pos : 1 ≤ Ny := Nat.pow_pos (by omega)
  have hqr_pos : 1 ≤ q ^ r := Nat.pow_pos (by omega)
  have hM_pos : 1 ≤ M := Nat.mul_pos (by omega) hm_pos
  have hM_φ : M = q * φ := by
    simp only [M, m, φ]
    have hqk : q ^ k = q * q ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      calc q ^ k = q ^ ((k - 1) + 1) := congrArg (q ^ ·) this
        _ = q ^ (k - 1) * q := Nat.pow_succ q (k - 1)
        _ = q * q ^ (k - 1) := Nat.mul_comm _ _
    rw [hqk]; ac_rfl
  have hM_m : M = (q - 1) * m := rfl
  have hφ_fac : φ = φ_r * Ny := by
    simp only [φ, φ_r, Ny]; rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have hm_fac : m = q ^ r * Ny := by
    simp only [m, Ny]; rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hNy_le_M : Ny ≤ M := by
    have : Ny ≤ m := Nat.pow_le_pow_right (by omega) (by omega)
    have : m ≤ M := Nat.le_mul_of_pos_left m (by omega); omega
  have hm_le_M : m ≤ M := Nat.le_mul_of_pos_left m (by omega)
  have hζφ_ns : normSq ζ_φ = 1 := QC.normSq_pow_one hns q
  have hζm_ns : normSq ζ_m = 1 := QC.normSq_pow_one hns (q - 1)
  have hζNy_ns : normSq ζ_Ny = 1 := QC.normSq_pow_one hns ((q - 1) * q ^ r)
  have hζφ_pow_φr : pow ζ_φ φ_r = ζ_Ny := by
    simp only [ζ_φ, ζ_Ny, ← QC.pow_mul]; congr 1
    have hqr : q * q ^ (r - 1) = q ^ r := by
      have : r = (r - 1) + 1 := by omega
      calc q * q ^ (r - 1) = q ^ (r - 1) * q := Nat.mul_comm _ _
        _ = q ^ ((r - 1) + 1) := (Nat.pow_succ q (r - 1)).symm
        _ = q ^ r := congrArg (q ^ ·) this.symm
    simp only [φ_r]
    calc q * ((q - 1) * q ^ (r - 1)) = (q - 1) * (q * q ^ (r - 1)) := by ac_rfl
      _ = (q - 1) * q ^ r := by rw [hqr]
  have hζm_pow_qr : pow ζ_m (q ^ r) = ζ_Ny := by simp only [ζ_m, ζ_Ny, ← QC.pow_mul]
  have hq_dvd_qr : q ∣ q ^ r := by
    have : q ^ 1 ∣ q ^ r := pow_dvd_pow_of_le q (by omega); rwa [Nat.pow_one] at this
  have hq_dvd_m : q ∣ m := by
    have : q ^ 1 ∣ q ^ k := pow_dvd_pow_of_le q hk1_ge; rwa [Nat.pow_one] at this
  obtain ⟨_, hβ_lt, _, _, _, hj_eq⟩ := jVal_affine_form hq hk1_ge he hd
  have hdlog := dlog_props hq hk1_ge
  have hi_p := iSeq_props hq hk1_ge
  -- Reindex `t ∈ validT d` ↔ `(i0, y) ∈ goodI0 × List.range Ny`:
  let validT := (List.range φ).filter (fun t => jVal m φ e t d % q != 0)
  let pairs6 := goodI0.flatMap (fun i0 => (List.range Ny).map (fun y => (i0, y)))
  let fBij : Nat × Nat → Nat := fun p => dlog hq hk1_ge (p.1 + p.2 * q ^ r)
  have hpairs6_nd : pairs6.Nodup := by
    have hnd_fm : ∀ (l : List Nat), l.Nodup →
        (l.flatMap (fun i0 => (List.range Ny).map (fun y => (i0, y)))).Nodup := by
      intro l hl; induction l with
      | nil => exact List.nodup_nil
      | cons u t iht =>
        have ⟨hu, ht⟩ := List.nodup_cons.mp hl
        rw [List.flatMap_cons]
        apply list_nodup_append
        · have hm : ∀ (ys : List Nat), ys.Nodup → (ys.map (fun y => (u, y))).Nodup := by
            intro ys hys; induction ys with
            | nil => exact List.nodup_nil
            | cons y0 yt ihy =>
              have ⟨hy0, hyt⟩ := List.nodup_cons.mp hys
              refine List.nodup_cons.mpr ⟨?_, ihy hyt⟩
              intro hm; obtain ⟨y', hy', heq⟩ := List.mem_map.mp hm
              have hyeq : y' = y0 := congrArg Prod.snd heq; subst hyeq; exact hy0 hy'
          exact hm _ List.nodup_range
        · exact iht ht
        · intro p hp hm
          obtain ⟨y1, _, rfl⟩ := List.mem_map.mp hp
          simp only [List.mem_flatMap, List.mem_map] at hm
          obtain ⟨u2, hu2, _, _, heq⟩ := hm
          have hueq : u2 = u := congrArg Prod.fst heq; subst hueq; exact hu hu2
    exact hnd_fm goodI0 (list_nodup_filter _ List.nodup_range)
  have hgoodI0_le : goodI0.length ≤ φ_r := by
    have hsub : goodI0.length ≤ ((List.range (q ^ r)).filter (fun i0 : Nat => i0 % q != 0)).length := by
      apply nodup_len_le_of_inj (f := id)
      · exact list_nodup_filter _ List.nodup_range
      · intro _ _ _ _ h; exact h
      · intro i0 hi0
        rw [List.mem_filter] at hi0 ⊢
        exact ⟨hi0.1, ((Bool.and_eq_true _ _).mp hi0.2).1⟩
    have hu := unitList_length (q := q) (k := r) (by omega) (by omega)
    simpa [unitList, φ_r] using Nat.le_trans hsub (Nat.le_of_eq hu)
  let gT : Nat → QC := fun t => char6Term hq hk1_ge e ζ_φ ζ_m k1 k2 k3 k4 k5 k6 (t, d)
  have hbij_sum :
      sumList (validT.map gT) =
      sumList (goodI0.map (fun i0 => sumList ((List.range Ny).map (fun y => gT (fBij (i0, y)))))) := by
    have h1 : sumList (pairs6.map (fun p => gT (fBij p))) = sumList (validT.map gT) := by
      apply sumList_perm_bij pairs6 validT fBij gT hpairs6_nd (list_nodup_filter _ List.nodup_range)
      · intro p hp
        simp only [pairs6, List.mem_flatMap, List.mem_map, List.mem_range, goodI0, List.mem_filter] at hp
        obtain ⟨i0, ⟨hi0_lt, hi0_both⟩, y, hy_lt, rfl⟩ := hp
        have hi0_c : i0 % q ≠ 0 := by have := ((Bool.and_eq_true _ _).mp hi0_both).1; simpa using this
        have hj0_c : (α + β * i0) % q ≠ 0 := by have := ((Bool.and_eq_true _ _).mp hi0_both).2; simpa using this
        have hx_lt : i0 + y * q ^ r < m := by
          rw [hm_fac]
          have : y * q ^ r + q ^ r ≤ q ^ r * Ny := by
            rw [Nat.mul_comm y, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          omega
        have hx_c : (i0 + y * q ^ r) % q ≠ 0 := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hq_dvd_qr, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
          exact hi0_c
        rw [List.mem_filter, List.mem_range]
        refine ⟨(hdlog.1 _ hx_c).1, ?_⟩
        have hiseq : iSeq m (fBij (i0, y)) = i0 + y * q ^ r := by
          dsimp only [fBij]; rw [(hdlog.1 _ hx_c).2, Nat.mod_eq_of_lt hx_lt]
        have hjq : jVal m φ e (fBij (i0, y)) d % q = (α + β * i0) % q := by
          rw [hj_eq, hiseq, Nat.mod_mod_of_dvd _ hq_dvd_m, Nat.add_mod α, Nat.mul_mod β,
              Nat.add_mod i0, Nat.mul_mod y, Nat.mod_eq_zero_of_dvd hq_dvd_qr, Nat.mul_zero,
              Nat.zero_mod, Nat.add_zero, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        simp [hjq, hj0_c]
      · intro p1 hp1 p2 hp2 heq
        simp only [pairs6, List.mem_flatMap, List.mem_map, List.mem_range, goodI0, List.mem_filter] at hp1 hp2
        obtain ⟨i1, ⟨hi1_lt, hi1_b⟩, y1, hy1_lt, rfl⟩ := hp1
        obtain ⟨i2, ⟨hi2_lt, hi2_b⟩, y2, hy2_lt, rfl⟩ := hp2
        have hi1_c : i1 % q ≠ 0 := by have := ((Bool.and_eq_true _ _).mp hi1_b).1; simpa using this
        have hi2_c : i2 % q ≠ 0 := by have := ((Bool.and_eq_true _ _).mp hi2_b).1; simpa using this
        have hx1_lt : i1 + y1 * q ^ r < m := by
          rw [hm_fac]
          have : y1 * q ^ r + q ^ r ≤ q ^ r * Ny := by rw [Nat.mul_comm y1, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          omega
        have hx2_lt : i2 + y2 * q ^ r < m := by
          rw [hm_fac]
          have : y2 * q ^ r + q ^ r ≤ q ^ r * Ny := by rw [Nat.mul_comm y2, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          omega
        have hx1_c : (i1 + y1 * q ^ r) % q ≠ 0 := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hq_dvd_qr, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]; exact hi1_c
        have hx2_c : (i2 + y2 * q ^ r) % q ≠ 0 := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hq_dvd_qr, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]; exact hi2_c
        have hxeq : i1 + y1 * q ^ r = i2 + y2 * q ^ r := by
          have h1 := (hdlog.1 _ hx1_c).2; rw [Nat.mod_eq_of_lt hx1_lt] at h1
          have h2 := (hdlog.1 _ hx2_c).2; rw [Nat.mod_eq_of_lt hx2_lt] at h2
          have h3 := congrArg (iSeq m) heq; dsimp only [fBij] at h3; rw [h1, h2] at h3; exact h3
        have hi_eq : i1 = i2 := by
          have := congrArg (· % q ^ r) hxeq
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi1_lt, Nat.mod_eq_of_lt hi2_lt] at this
          exact this
        have hy_eq : y1 = y2 := Nat.eq_of_mul_eq_mul_right hqr_pos (by omega)
        rw [hi_eq, hy_eq]
      · intro t ht
        rw [List.mem_filter, List.mem_range] at ht
        let x := iSeq m t
        have hx_p := hi_p.1 t
        let i0 := x % q ^ r
        let y := x / q ^ r
        have hi0_lt : i0 < q ^ r := Nat.mod_lt x hqr_pos
        have hy_lt : y < Ny := Nat.div_lt_of_lt_mul (hm_fac ▸ hx_p.2.1)
        have hi0_c : i0 % q ≠ 0 := by simp only [i0]; rw [Nat.mod_mod_of_dvd x hq_dvd_qr]; exact hx_p.2.2
        have hj0_c : (α + β * i0) % q ≠ 0 := by
          have hjc : jVal m φ e t d % q ≠ 0 := by simpa using ht.2
          have hjq : jVal m φ e t d % q = (α + β * i0) % q := by
            rw [hj_eq, Nat.mod_mod_of_dvd _ hq_dvd_m, Nat.add_mod α, Nat.mul_mod β]
            change (α % q + (β % q * (x % q)) % q) % q = _
            have : x % q = i0 % q := by simp only [i0]; rw [Nat.mod_mod_of_dvd x hq_dvd_qr]
            rw [this, ← Nat.mul_mod, ← Nat.add_mod]
          rwa [← hjq]
        have hsum_x : i0 + y * q ^ r = x := by
          dsimp only [i0, y]; have := Nat.div_add_mod x (q ^ r); rw [Nat.mul_comm (q ^ r)] at this; omega
        refine ⟨(i0, y), ?_, ?_⟩
        · simp only [pairs6, List.mem_flatMap, List.mem_map, List.mem_range, goodI0, List.mem_filter]
          exact ⟨i0, ⟨hi0_lt, by simp [hi0_c, hj0_c]⟩, y, hy_lt, rfl⟩
        · dsimp only [fBij]; rw [hsum_x]; exact hdlog.2.1 t ht.1
    rw [← h1, sumList_flatMap_QC]
    congr 1; apply List.map_congr_left; intro i0 _
    rw [List.map_map]; rfl
  change NormLe (sumList (validT.map gT) - _) _
  rw [hbij_sum]
  -- Pointwise comparison for each `i0 ∈ goodI0` and `y < Ny`:
  let eps6 : RatQ := RatQ.ofNat (64 * M * M * M * H) / RatQ.ofNat L
  have heps6_nn : (0 : RatQ) ≤ eps6 := RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos)
  have hpw6 : ∀ i0 ∈ goodI0, ∀ y ∈ List.range Ny,
      NormLe (gT (fBij (i0, y)) - phase6 i0 * zpow ζ_Ny (c1Of i0 * (y : Int) + c2Of i0 * (tri y : Int))) eps6 := by
    intro i0 hi0 y hy
    rw [List.mem_filter, List.mem_range] at hi0
    have hy_lt := List.mem_range.mp hy
    have hi0_c : i0 % q ≠ 0 := by have := ((Bool.and_eq_true _ _).mp hi0.2).1; simpa using this
    have hj0_c : (α + β * i0) % q ≠ 0 := by have := ((Bool.and_eq_true _ _).mp hi0.2).2; simpa using this
    have hi0_pos : 1 ≤ i0 := by
      by_cases h0 : i0 = 0
      · subst h0; exact absurd (Nat.zero_mod q) hi0_c
      · omega
    have hi0_m : i0 < m := Nat.lt_of_lt_of_le hi0.1 (Nat.pow_le_pow_right (by omega) (by omega))
    have hx_lt : i0 + y * q ^ r < m := by
      rw [hm_fac]
      have : y * q ^ r + q ^ r ≤ q ^ r * Ny := by rw [Nat.mul_comm y, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hx_c : (i0 + y * q ^ r) % q ≠ 0 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hq_dvd_qr, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
      exact hi0_c
    let t := fBij (i0, y)
    have ht_lt : t < φ := (hdlog.1 _ hx_c).1
    have hiseq_t : iSeq m t = i0 + y * q ^ r := by
      dsimp only [t, fBij]; rw [(hdlog.1 _ hx_c).2, Nat.mod_eq_of_lt hx_lt]
    -- Check `j0 := j0Of i0`:
    let j0 := j0Of i0
    have hj0_lt : j0 < m := Nat.mod_lt _ hm_pos
    have hj0_c' : j0 % q ≠ 0 := by simp only [j0, j0Of]; rwa [Nat.mod_mod_of_dvd _ hq_dvd_m]
    have hj0_pos : 1 ≤ j0 := by
      by_cases h0 : j0 = 0
      · rw [h0] at hj0_c'; exact absurd (Nat.zero_mod q) hj0_c'
      · omega
    -- Check `ip = iSeq m (t + d) = ((i0 + y * q^r) * lam) % m` and `j = (j0 + β * y * q^r) % m`:
    have hip_eq : iSeq m (t + d) = (i0 * lam + (lam * y) * q ^ r) % m := by
      have hlt_ip : iSeq m (t + d) < m := (hi_p.1 (t + d)).2.1
      rw [← Nat.mod_eq_of_lt hlt_ip, iSeq_add_mod, hiseq_t, Nat.mul_mod _ ((m - 2) ^ d)]
      change ((i0 + y * q ^ r) % m * lam) % m = _
      rw [Nat.mod_eq_of_lt hx_lt, Nat.add_mul]
      congr 1; congr 1; ac_rfl
    have hj_step : jVal m φ e t d = (j0 + β * y * q ^ r) % m := by
      rw [hj_eq t, hiseq_t, Nat.mul_add, ← Nat.add_assoc]
      simp only [j0, j0Of]
      rw [Nat.add_mod ((α + β * i0) % m), Nat.mod_mod, ← Nat.add_mod]
      have hre : β * (y * q ^ r) = β * y * q ^ r := by ac_rfl
      change (α + β * i0 + β * (y * q ^ r)) % m = _
      rw [hre]
    -- Apply `padic_dlog_quad` to `t` (`x = i0, b_step = 1`) and `tj = dlog(j)` (`x = j0, b_step = β`):
    let si := linCoeff q k i0 1 * y + quadCoeff q k i0 1 * tri y
    let sj := linCoeff q k j0 β * y + quadCoeff q k j0 β * tri y
    let t0 := dlog hq hk1_ge i0
    let tj0 := dlog hq hk1_ge j0
    have hpd_i : t = (t0 + φ_r * si) % φ := by
      have h := padic_dlog_quad (b_step := 1) (y := y) hq hk hi0_pos hi0_m hi0_c
      dsimp only at h; rwa [Nat.one_mul, Nat.mod_eq_of_lt hx_lt] at h
    have hpd_j : dlog hq hk1_ge (jVal m φ e t d) = (tj0 + φ_r * sj) % φ := by
      rw [hj_step]
      have h := padic_dlog_quad (b_step := β) (y := y) hq hk hj0_pos hj0_lt hj0_c'
      dsimp only at h; exact h
    -- Helper bound for `Q = (a + φ_r * s) / φ ≤ 2 * M * M` when `a < φ` and `s = l*y + qd*tri y`:
    have hQ_s_bound : ∀ (a l qd : Nat), a < φ → l < Ny → qd < Ny →
        (a + φ_r * (l * y + qd * tri y)) / φ ≤ 2 * M * M := by
      intro a l qd ha hl hqd
      have htri_le : tri y ≤ Ny * Ny := by
        have h2 := tri_two_mul y
        have : y * (y - 1) ≤ Ny * Ny := Nat.mul_le_mul (by omega) (by omega); omega
      have hs_le : l * y + qd * tri y ≤ Ny * Ny + Ny * (Ny * Ny) :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) htri_le)
      have hs_le2 : l * y + qd * tri y + Ny ≤ 2 * Ny * Ny * Ny := by
        have hNy5 : 5 ≤ Ny := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ q) (show 1 ≤ k - r by omega)
          rw [Nat.pow_one] at this; omega
        have h1 : 2 * (Ny * Ny) ≤ Ny * (Ny * Ny) := Nat.mul_le_mul_right _ (by omega)
        have h2 : Ny ≤ Ny * Ny := Nat.le_mul_of_pos_left Ny hNy_pos
        have e1 : 2 * Ny * Ny * Ny = Ny * (Ny * Ny) + Ny * (Ny * Ny) := by
          calc 2 * Ny * Ny * Ny = 2 * (Ny * (Ny * Ny)) := by ac_rfl
            _ = Ny * (Ny * Ny) + Ny * (Ny * Ny) := by rw [Nat.two_mul]
        omega
      have hnum : a + φ_r * (l * y + qd * tri y) < φ * (2 * Ny * Ny) := by
        rw [hφ_fac] at ha ⊢
        have h1 : φ_r * (l * y + qd * tri y) + φ_r * Ny ≤ φ_r * (2 * Ny * Ny * Ny) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left φ_r hs_le2
        have e2 : φ_r * Ny * (2 * Ny * Ny) = φ_r * (2 * Ny * Ny * Ny) := by ac_rfl
        rw [e2]; omega
      have hQ1 : (a + φ_r * (l * y + qd * tri y)) / φ < 2 * Ny * Ny := Nat.div_lt_of_lt_mul hnum
      have hNyM : 2 * Ny * Ny ≤ 2 * M * M := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hNy_le_M) hNy_le_M
      omega
    -- Collect the 2 exact integer exponent differences (one for `ζ_φ` mod `φ`, one for `ζ_m` mod `m`)!
    let Q_td := (t + d) / φ
    let Q_i := (t0 + φ_r * si) / φ
    let Q_j := (tj0 + φ_r * sj) / φ
    let Q_ip := (i0 * lam + (lam * y) * q ^ r) / m
    let Q_jm := (j0 + β * y * q ^ r) / m
    have hd_lt : d < φ := List.mem_range.mp (List.mem_filter.mp hd).1
    have hQ_td_le : Q_td ≤ 1 := by
      have : t + d < φ * 2 := by omega
      have := Nat.div_lt_of_lt_mul this; omega
    have hQ_i_le : Q_i ≤ 2 * M * M := hQ_s_bound t0 _ _ (hdlog.1 i0 hi0_c).1 (Nat.mod_lt _ hNy_pos) (Nat.mod_lt _ hNy_pos)
    have hQ_j_le : Q_j ≤ 2 * M * M := hQ_s_bound tj0 _ _ (hdlog.1 j0 hj0_c').1 (Nat.mod_lt _ hNy_pos) (Nat.mod_lt _ hNy_pos)
    have hQ_ip_le : Q_ip ≤ M := by
      have hlam_lt : lam < m := Nat.mod_lt _ hm_pos
      have hprod : i0 * lam + (lam * y) * q ^ r = (i0 + y * q ^ r) * lam := by rw [Nat.add_mul]; congr 1; ac_rfl
      have hlt : i0 * lam + (lam * y) * q ^ r < m * m := by
        rw [hprod]; exact Nat.mul_lt_mul_of_lt_of_le hx_lt (by omega) (by omega)
      have := Nat.div_lt_of_lt_mul hlt; omega
    have hQ_jm_le : Q_jm ≤ M := by
      have hprod : j0 + β * y * q ^ r < m * m := by
        have h1 : β * (y * q ^ r) ≤ (m - 1) * (m - 1) := by
          have : y * q ^ r < m := by omega
          exact Nat.mul_le_mul (by omega) (by omega)
        have e1 : β * y * q ^ r = β * (y * q ^ r) := by ac_rfl
        have e2 : m * m = m + (m - 1) * m := by
          have := Nat.add_mul 1 (m - 1) m; rw [Nat.one_mul, show 1 + (m - 1) = m by omega] at this; omega
        have h2 : (m - 1) * (m - 1) ≤ (m - 1) * m := Nat.mul_le_mul_left _ (by omega)
        omega
      have := Nat.div_lt_of_lt_mul hprod; omega
    let eφ_act : Int := k1 * (t : Int) + k2 * (((t + d) % φ : Nat) : Int) + k3 * (dlog hq hk1_ge (jVal m φ e t d) : Int)
    let em_act : Int := k4 * (iSeq m t : Int) + k5 * (iSeq m (t + d) : Int) + k6 * (jVal m φ e t d : Int)
    let eφ_tar : Int := k2 * (d : Int) + K12 * ((t0 : Int) + ((φ_r * si : Nat) : Int)) +
                        k3 * ((tj0 : Int) + ((φ_r * sj : Nat) : Int))
    let em_tar : Int := k4 * ((i0 + y * q ^ r : Nat) : Int) +
                        k5 * ((i0 * lam + (lam * y) * q ^ r : Nat) : Int) +
                        k6 * ((j0 + β * y * q ^ r : Nat) : Int)
    have hact_eq : gT t = zpow ζ_φ eφ_act * zpow ζ_m em_act := by
      simp only [gT, char6Term, eφ_act, em_act]
      rw [QC.zpow_add hζφ_ns, QC.zpow_add hζφ_ns, QC.zpow_add hζm_ns, QC.zpow_add hζm_ns]
      simp only [← QC.mul_assoc]; rfl
    have htar_eq : phase6 i0 * zpow ζ_Ny (c1Of i0 * (y : Int) + c2Of i0 * (tri y : Int)) =
        zpow ζ_φ eφ_tar * zpow ζ_m em_tar := by
      have hz_φ : zpow ζ_φ eφ_tar =
          zpow ζ_φ (k2 * (d : Int) + K12 * (t0 : Int) + k3 * (tj0 : Int)) *
          zpow ζ_Ny (K12 * (si : Int) + k3 * (sj : Int)) := by
        simp only [eφ_tar]
        rw [Int.mul_add K12, Int.mul_add k3]
        have hre : k2 * (d : Int) + (K12 * (t0 : Int) + K12 * ((φ_r * si : Nat) : Int)) +
            (k3 * (tj0 : Int) + k3 * ((φ_r * sj : Nat) : Int)) =
            (k2 * (d : Int) + K12 * (t0 : Int) + k3 * (tj0 : Int)) +
            ((φ_r : Int) * (K12 * (si : Int) + k3 * (sj : Int))) := by
          simp only [Int.natCast_mul]
          rw [Int.mul_add (φ_r : Int)]
          have a1 : K12 * ((φ_r : Int) * (si : Int)) = (φ_r : Int) * (K12 * (si : Int)) := by ac_rfl
          have a2 : k3 * ((φ_r : Int) * (sj : Int)) = (φ_r : Int) * (k3 * (sj : Int)) := by ac_rfl
          rw [a1, a2]; omega
        rw [hre, QC.zpow_add hζφ_ns, ← hζφ_pow_φr, zpow_pow_nat hζφ_ns]
      have hz_m : zpow ζ_m em_tar =
          zpow ζ_m (k4 * (i0 : Int) + k5 * ((i0 * lam : Nat) : Int) + k6 * (j0 : Int)) *
          zpow ζ_Ny ((k4 + k5 * (lam : Int) + k6 * (β : Int)) * (y : Int)) := by
        simp only [em_tar, Int.natCast_add, Int.natCast_mul]
        have hre : k4 * ((i0 : Int) + (y : Int) * ((q ^ r : Nat) : Int)) +
            k5 * ((i0 : Int) * (lam : Int) + (lam : Int) * (y : Int) * ((q ^ r : Nat) : Int)) +
            k6 * ((j0 : Int) + (β : Int) * (y : Int) * ((q ^ r : Nat) : Int)) =
            (k4 * (i0 : Int) + k5 * ((i0 : Int) * (lam : Int)) + k6 * (j0 : Int)) +
            ((q ^ r : Nat) : Int) * ((k4 + k5 * (lam : Int) + k6 * (β : Int)) * (y : Int)) := by
          rw [Int.mul_add k4, Int.mul_add k5, Int.mul_add k6, Int.add_mul, Int.add_mul,
              Int.mul_add ((q ^ r : Nat) : Int), Int.mul_add ((q ^ r : Nat) : Int)]
          have a1 : k4 * ((y : Int) * ((q ^ r : Nat) : Int)) = ((q ^ r : Nat) : Int) * (k4 * (y : Int)) := by ac_rfl
          have a2 : k5 * ((lam : Int) * (y : Int) * ((q ^ r : Nat) : Int)) =
              ((q ^ r : Nat) : Int) * (k5 * (lam : Int) * (y : Int)) := by ac_rfl
          have a3 : k6 * ((β : Int) * (y : Int) * ((q ^ r : Nat) : Int)) =
              ((q ^ r : Nat) : Int) * (k6 * (β : Int) * (y : Int)) := by ac_rfl
          rw [a1, a2, a3]; omega
        rw [hre, QC.zpow_add hζm_ns, ← hζm_pow_qr, zpow_pow_nat hζm_ns]
      rw [hz_φ, hz_m]
      simp only [phase6, c1Of, c2Of, t0, tj0, j0, si, sj]
      have hmul4 : ∀ a b c d : QC, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by
        rw [QC.mul_assoc, ← QC.mul_assoc b c d, QC.mul_comm b c, QC.mul_assoc c b d, ← QC.mul_assoc]
      rw [hmul4 (zpow ζ_φ _) (zpow ζ_Ny _) (zpow ζ_m _) (zpow ζ_Ny _), ← QC.zpow_add hζNy_ns]
      congr 2
      simp only [Int.natCast_add, Int.natCast_mul]
      rw [Int.mul_add K12, Int.mul_add k3]
      simp only [Int.add_mul]
      have e1 : K12 * ((linCoeff q k i0 1 : Int) * (y : Int)) = K12 * (linCoeff q k i0 1 : Int) * (y : Int) := by ac_rfl
      have e2 : K12 * ((quadCoeff q k i0 1 : Int) * (tri y : Int)) = K12 * (quadCoeff q k i0 1 : Int) * (tri y : Int) := by ac_rfl
      have e3 : k3 * ((linCoeff q k (j0Of i0) β : Int) * (y : Int)) = k3 * (linCoeff q k (j0Of i0) β : Int) * (y : Int) := by ac_rfl
      have e4 : k3 * ((quadCoeff q k (j0Of i0) β : Int) * (tri y : Int)) = k3 * (quadCoeff q k (j0Of i0) β : Int) * (tri y : Int) := by ac_rfl
      rw [e1, e2, e3, e4]; omega
    rw [hact_eq, htar_eq]
    let Kφ : Int := -(k2 * (Q_td : Int) + K12 * (Q_i : Int) + k3 * (Q_j : Int))
    let Km : Int := -(k5 * (Q_ip : Int) + k6 * (Q_jm : Int))
    have hdiff_φ_eq : eφ_act - eφ_tar = Kφ * (φ : Int) := by
      have h1 : (((t + d) % φ : Nat) : Int) = (t : Int) + (d : Int) - (Q_td : Int) * (φ : Int) := by
        have hd := Nat.div_add_mod (t + d) φ
        have hc := congrArg (fun n : Nat => (n : Int)) hd
        simp only [Int.natCast_add, Int.natCast_mul] at hc
        simp only [Q_td]; rw [Int.mul_comm (φ : Int)] at hc; omega
      have h2 : (t : Int) = (t0 : Int) + ((φ_r * si : Nat) : Int) - (Q_i : Int) * (φ : Int) := by
        have hd := Nat.div_add_mod (t0 + φ_r * si) φ
        have hc := congrArg (fun n : Nat => (n : Int)) hd
        simp only [Int.natCast_add, Int.natCast_mul] at hc
        rw [hpd_i]; simp only [Q_i]; rw [Int.mul_comm (φ : Int)] at hc; omega
      have h3 : (dlog hq hk1_ge (jVal m φ e t d) : Int) = (tj0 : Int) + ((φ_r * sj : Nat) : Int) - (Q_j : Int) * (φ : Int) := by
        have hd := Nat.div_add_mod (tj0 + φ_r * sj) φ
        have hc := congrArg (fun n : Nat => (n : Int)) hd
        simp only [Int.natCast_add, Int.natCast_mul] at hc
        rw [hpd_j]; simp only [Q_j]; rw [Int.mul_comm (φ : Int)] at hc; omega
      simp only [eφ_act, eφ_tar, Kφ, K12]
      rw [h1, h3, Int.mul_sub k2, Int.mul_add k2, Int.mul_sub k3]
      have h12 : k1 * (t : Int) + k2 * (t : Int) = (k1 + k2) * (t : Int) := (Int.add_mul k1 k2 _).symm
      have he1 : k1 * (t : Int) + (k2 * (t : Int) + k2 * (d : Int) - k2 * ((Q_td : Int) * (φ : Int))) =
          (k1 + k2) * (t : Int) + k2 * (d : Int) - k2 * ((Q_td : Int) * (φ : Int)) := by rw [← h12]; omega
      rw [he1, h2, Int.mul_sub (k1 + k2), Int.neg_mul]
      simp only [Int.add_mul, Int.mul_assoc]
      omega
    have hdiff_m_eq : em_act - em_tar = Km * (m : Int) := by
      have h1 : (iSeq m (t + d) : Int) = ((i0 * lam + (lam * y) * q ^ r : Nat) : Int) - (Q_ip : Int) * (m : Int) := by
        have hd := Nat.div_add_mod (i0 * lam + (lam * y) * q ^ r) m
        have hc := congrArg (fun n : Nat => (n : Int)) hd
        rw [Int.natCast_add, Int.natCast_mul] at hc
        rw [hip_eq]; simp only [Q_ip]; rw [Int.mul_comm (m : Int)] at hc; omega
      have h2 : (jVal m φ e t d : Int) = ((j0 + β * y * q ^ r : Nat) : Int) - (Q_jm : Int) * (m : Int) := by
        have hd := Nat.div_add_mod (j0 + β * y * q ^ r) m
        have hc := congrArg (fun n : Nat => (n : Int)) hd
        rw [Int.natCast_add, Int.natCast_mul] at hc
        rw [hj_step]; simp only [Q_jm]; rw [Int.mul_comm (m : Int)] at hc; omega
      simp only [em_act, em_tar, Km]
      rw [hiseq_t, h1, h2, Int.mul_sub k5, Int.mul_sub k6, Int.neg_mul, Int.add_mul,
          Int.mul_assoc k5 (Q_ip : Int), Int.mul_assoc k6 (Q_jm : Int)]
      omega
    have hbd_φ := zpow_mod_approx hφ_pos (by omega : 1 ≤ q) hM_φ hLpos hns hM_err hchord eφ_act eφ_tar Kφ hdiff_φ_eq
    have hbd_m := zpow_mod_approx hm_pos (by omega : 1 ≤ q - 1) hM_m hLpos hns hM_err hchord em_act em_tar Km hdiff_m_eq
    have hcomb := normLe_mul_sub_unit (QC.normSq_zpow_one hζφ_ns eφ_tar) (QC.normSq_zpow_one hζm_ns em_act) hbd_φ hbd_m
    apply QC.normLe_mono hcomb
    rw [← RatQ.add_div, ← RatQ.ofNat_add]
    apply RatQ.div_le_div_of_pos _ (RatQ.ofNat_pos hLpos)
    rw [RatQ.ofNat_le_iff]
    have hK12_le : K12.natAbs ≤ 2 * H := by
      have := Int.natAbs_add_le k1 k2; omega
    have hKφ_le : Kφ.natAbs ≤ 7 * M * M * H := by
      simp only [Kφ, Int.natAbs_neg]
      have h1 := Int.natAbs_add_le (k2 * (Q_td : Int) + K12 * (Q_i : Int)) (k3 * (Q_j : Int))
      have h2 := Int.natAbs_add_le (k2 * (Q_td : Int)) (K12 * (Q_i : Int))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1 h2
      have ha : k2.natAbs * Q_td ≤ M * M * H := by
        have : 1 ≤ M * M := Nat.mul_pos hM_pos hM_pos
        calc k2.natAbs * Q_td ≤ H * 1 := Nat.mul_le_mul (by omega) hQ_td_le
          _ = H := Nat.mul_one H
          _ ≤ M * M * H := Nat.le_mul_of_pos_left H this
      have hb : K12.natAbs * Q_i ≤ 4 * M * M * H := by
        calc K12.natAbs * Q_i ≤ (2 * H) * (2 * M * M) := Nat.mul_le_mul hK12_le hQ_i_le
          _ = 4 * M * M * H := by ac_rfl
      have hc : k3.natAbs * Q_j ≤ 2 * M * M * H := by
        calc k3.natAbs * Q_j ≤ H * (2 * M * M) := Nat.mul_le_mul (by omega) hQ_j_le
          _ = 2 * M * M * H := by ac_rfl
      have e7 : 7 * M * M * H = M * M * H + 4 * M * M * H + 2 * M * M * H := by
        rw [show (7 : Nat) = 1 + 4 + 2 from rfl, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul,
            Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    have hKm_le : Km.natAbs ≤ 2 * M * M * H := by
      simp only [Km, Int.natAbs_neg]
      have h1 := Int.natAbs_add_le (k5 * (Q_ip : Int)) (k6 * (Q_jm : Int))
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
      have ha : k5.natAbs * Q_ip ≤ M * M * H := by
        calc k5.natAbs * Q_ip ≤ H * M := Nat.mul_le_mul (by omega) hQ_ip_le
          _ = M * H := Nat.mul_comm H M
          _ ≤ M * M * H := Nat.mul_le_mul_right H (Nat.le_mul_of_pos_left M hM_pos)
      have hb : k6.natAbs * Q_jm ≤ M * M * H := by
        calc k6.natAbs * Q_jm ≤ H * M := Nat.mul_le_mul (by omega) hQ_jm_le
          _ = M * H := Nat.mul_comm H M
          _ ≤ M * M * H := Nat.mul_le_mul_right H (Nat.le_mul_of_pos_left M hM_pos)
      have e2 : 2 * M * M * H = M * M * H + M * M * H := by rw [Nat.two_mul, Nat.add_mul, Nat.add_mul]
      omega
    calc 4 * M * Kφ.natAbs + 4 * M * Km.natAbs
        = 4 * M * (Kφ.natAbs + Km.natAbs) := (Nat.mul_add _ _ _).symm
      _ ≤ 4 * M * (9 * M * M * H) := by
          apply Nat.mul_le_mul_left
          have e9 : 9 * M * M * H = 7 * M * M * H + 2 * M * M * H := by
            rw [show (9 : Nat) = 7 + 2 from rfl, Nat.add_mul, Nat.add_mul, Nat.add_mul]
          omega
      _ ≤ 64 * M * M * M * H := by
          have e36 : 4 * M * (9 * M * M * H) = 36 * (M * M * M * H) := by ac_rfl
          have e64 : 64 * M * M * M * H = 64 * (M * M * M * H) := by ac_rfl
          rw [e36, e64]; exact Nat.mul_le_mul_right _ (by omega)
  -- Sum over `i0 ∈ goodI0` and `y ∈ List.range Ny`:
  have hpull : ∀ i0, phase6 i0 * sumList ((List.range Ny).map (fun y : Nat => zpow ζ_Ny (c1Of i0 * (y : Int) + c2Of i0 * (tri y : Int)))) =
      sumList ((List.range Ny).map (fun y : Nat => phase6 i0 * zpow ζ_Ny (c1Of i0 * (y : Int) + c2Of i0 * (tri y : Int)))) := by
    intro i0; rw [QC.sumList_mul_left, List.map_map]; rfl
  have houter := normLe_sumList_approx goodI0
    (fun i0 => sumList ((List.range Ny).map (fun y => gT (fBij (i0, y)))))
    (fun i0 => phase6 i0 * sumList ((List.range Ny).map (fun y : Nat => zpow ζ_Ny (c1Of i0 * (y : Int) + c2Of i0 * (tri y : Int)))))
    (RatQ.ofNat Ny * eps6)
    (RatQ.mul_nonneg (RatQ.ofNat_nonneg Ny) heps6_nn)
    (fun i0 hi0 => by
      rw [hpull i0]
      have hi := normLe_sumList_approx (List.range Ny) _ _ eps6 heps6_nn (hpw6 i0 hi0)
      rwa [List.length_range] at hi)
  apply QC.normLe_mono houter
  rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul]
  apply RatQ.mul_le_mul_of_nonneg_right _ heps6_nn
  rw [RatQ.ofNat_le_iff, hφ_fac]
  exact Nat.mul_le_mul_right Ny hgoodI0_le

-- ============================================================================
-- BLOCK C4b-2: 6D CHARACTER-SUM POWER-SAVING BOUND (`char_sum_6d_bound`)
-- ============================================================================

/-- Split a `QC` list sum by a boolean predicate `p`. -/
theorem sumList_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → QC) :
    sumList (l.map f) =
    sumList ((l.filter p).map f) + sumList ((l.filter (fun x => !p x)).map f) := by
  induction l with
  | nil => simp [sumList, QC.add_zero]
  | cons a t ih =>
    simp only [List.map_cons, sumList, List.filter_cons, ih]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, sumList]
      rw [← QC.add_assoc, QC.add_comm (f a), QC.add_assoc]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.map_cons, sumList]
      rw [QC.add_assoc]

/-- `a * (b / c) = (a * b) / c` in `RatQ`. -/
theorem ratQ_mul_div (a b c : RatQ) : a * (b / c) = (a * b) / c :=
  (RatQ.mul_assoc a b c.inv).symm

/-- `a / 1 = a` in `RatQ`. -/
theorem ratQ_div_one (a : RatQ) : a / 1 = a := by
  have h1 : (1 : RatQ) ≠ 0 := by rw [← RatQ.ofNat_one]; exact RatQ.ofNat_ne_zero (by omega)
  have h := RatQ.mul_div_cancel a 1 h1
  rwa [RatQ.mul_one] at h

/-- Combine an approximation bound `NormLe (a - b) e1` and target bound `NormLe b e2`. -/
theorem normLe_of_approx {a b : QC} {e1 e2 : RatQ}
    (h1 : NormLe (a - b) e1) (h2 : NormLe b e2) : NormLe a (e1 + e2) := by
  have heq : a = (a - b) + b := by
    cases a; cases b
    apply QC.ext <;>
      (change _ = (_ - _) + _; rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_comm (-_), RatQ.add_neg_cancel, RatQ.add_zero])
  rw [heq]; exact QC.normLe_add h1 h2

/-- Exact congruence for `quadCoeff q k x b_step` mod `Ny = q^(k - r)`:
    `quadCoeff(x, b_step) · uStep · x² + q^r · b_step² ≡ 0 (mod Ny)`. -/
theorem quadCoeff_mul_congr {q k x b_step : Nat} (hq : IsQualifyingPrime q) (hk : 4 ≤ k)
    (hx_c : x % q ≠ 0) :
    let r := (k + 2) / 3
    let Ny := q ^ (k - r)
    ((quadCoeff q k x b_step : Int) * (uStep q k : Int) * (x : Int) * (x : Int) +
      ((q ^ r : Nat) : Int) * (b_step : Int) * (b_step : Int)) % (Ny : Int) = 0 := by
  intro r Ny
  have hq5 := IsQualifyingPrime_ge5 hq
  have hk1 : 1 ≤ k := by omega
  let m := q ^ k
  let φ := (q - 1) * q ^ (k - 1)
  let C := cCoeff q k x b_step
  have hNy_pos : 0 < Ny := Nat.pow_pos (by omega)
  have hNy_dvd_m : Ny ∣ m := pow_dvd_pow_of_le q (by omega)
  have hu_c : uStep q k % q ≠ 0 := (aStep_props hq hk).2.1
  have hinv_u := invUnit_props hq hk1 hu_c
  have hinv_x := invUnit_props hq hk1 hx_c
  -- Step 1: `(uStep * x * C) % Ny = b_step % Ny`:
  have huxC_m : (uStep q k * x * C) % m = b_step % m := by
    simp only [C, cCoeff]
    rw [Nat.mul_mod (uStep q k * x), Nat.mod_mod, ← Nat.mul_mod]
    have hre : uStep q k * x * (invUnit m φ (uStep q k) * invUnit m φ x * b_step) =
        (uStep q k * invUnit m φ (uStep q k)) * (x * invUnit m φ x) * b_step := by ac_rfl
    rw [hre, Nat.mul_mod (_ * _), Nat.mul_mod (uStep q k * _), hinv_u.1, hinv_x.1,
        Nat.one_mul, ← Nat.mul_mod 1 b_step, Nat.one_mul]
  have huxC_Ny : (uStep q k * x * C) % Ny = b_step % Ny := by
    rw [← Nat.mod_mod_of_dvd _ hNy_dvd_m, huxC_m, Nat.mod_mod_of_dvd _ hNy_dvd_m]
  -- Step 2: `(quadCoeff + uStep * C * C * q^r) % Ny = 0`:
  have hq_def : (quadCoeff q k x b_step + uStep q k * C * C * q ^ r) % Ny = 0 := by
    let X := uStep q k * C * C * q ^ r
    have hXlt : X % Ny < Ny := Nat.mod_lt X hNy_pos
    have h1 : ((Ny - X % Ny) + X % Ny) % Ny = 0 := by
      rw [Nat.sub_add_cancel (Nat.le_of_lt hXlt), Nat.mod_self]
    change ((Ny - X % Ny) % Ny + X) % Ny = 0
    rw [Nat.add_mod, Nat.mod_mod]
    rw [Nat.add_mod (Ny - X % Ny) (X % Ny), Nat.mod_mod] at h1
    exact h1
  -- Step 3: Multiply by `uStep * x * x` in `Nat`:
  have hnat0 : (quadCoeff q k x b_step * uStep q k * x * x + q ^ r * b_step * b_step) % Ny = 0 := by
    have h1 : ((quadCoeff q k x b_step + uStep q k * C * C * q ^ r) * (uStep q k * x * x)) % Ny = 0 := by
      rw [Nat.mul_mod, hq_def, Nat.zero_mul, Nat.zero_mod]
    have hre : (quadCoeff q k x b_step + uStep q k * C * C * q ^ r) * (uStep q k * x * x) =
        quadCoeff q k x b_step * uStep q k * x * x + (uStep q k * x * C) * (uStep q k * x * C) * q ^ r := by
      rw [Nat.add_mul]; congr 1 <;> ac_rfl
    rw [hre] at h1
    have hsq_eq : ((uStep q k * x * C) * (uStep q k * x * C) * q ^ r) % Ny = (q ^ r * b_step * b_step) % Ny := by
      rw [Nat.mul_mod (_ * _), Nat.mul_mod (uStep q k * x * C), huxC_Ny, ← Nat.mul_mod b_step b_step,
          ← Nat.mul_mod (b_step * b_step)]
      congr 1; ac_rfl
    rw [Nat.add_mod, ← hsq_eq, ← Nat.add_mod]
    exact h1
  have hcast := congrArg (fun n : Nat => (n : Int)) hnat0
  simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_mul] at hcast
  exact hcast

/-- Helper: `q ≥ 5 → k ≥ 36 → M ≥ 1000`. -/
theorem bound_M_ge_1000 {q k : Nat} (hq5 : 5 ≤ q) (hk : 36 ≤ k) :
    1000 ≤ (q - 1) * q ^ k := by
  have h1 : 5 ^ 4 ≤ q ^ k := Nat.le_trans (Nat.pow_le_pow_left hq5 4) (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : 4 * 5 ^ 4 ≤ (q - 1) * q ^ k := Nat.mul_le_mul (by omega) h1
  omega

/-- Helper: `c ≤ 1000 → X ≤ M^8 * H * H → 1000 * M^8 * H * H ≤ L → c * X ≤ L`. -/
private theorem mul_le_L_of_le {c M H L X : Nat} (hc : c ≤ 1000) (hX : X ≤ M ^ 8 * H * H)
    (hL : 1000 * M ^ 8 * H * H ≤ L) : c * X ≤ L := by
  calc c * X ≤ 1000 * (M ^ 8 * H * H) := Nat.mul_le_mul hc hX
    _ = 1000 * M ^ 8 * H * H := by ac_rfl
    _ ≤ L := hL

/-- **6D CASE 1 (`k1 + k2 = 0 ∧ k3 = k4 = k5 = k6 = 0`, so `k2 ≠ 0`):**
    Outer `d`-sum over `lambdaSet` decomposes into `(q - 1)` arithmetic progressions of length `q^(k-1)`. -/
theorem char_sum_6d_case1 {q k e H L : Nat} {ζ : QC}
    (hq : IsQualifyingPrime q) (hk : 36 ≤ k) (he : e = 1 ∨ e = 2)
    (hH : 1 ≤ H) (hH_small : 2 * H ≤ q ^ (k / 24))
    (hns : normSq ζ = 1)
    (hL_big : 1000 * ((q - 1) * q ^ k) ^ 8 * H * H ≤ L)
    (hM_err : NormLe (pow ζ ((q - 1) * q ^ k) - 1) (RatQ.ofNat (4 * ((q - 1) * q ^ k)) / RatQ.ofNat L))
    (hchord : ∀ a, 1 ≤ a → a < (q - 1) * q ^ k →
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (Nat.min a ((q - 1) * q ^ k - a)) / RatQ.ofNat ((q - 1) * q ^ k)) *
        (RatQ.ofNat (Nat.min a ((q - 1) * q ^ k - a)) / RatQ.ofNat ((q - 1) * q ^ k))) ≤ normSq (pow ζ a - 1))
    (k1 k2 : Int) (hk12 : k1 + k2 = 0) (hk2_ne : k2 ≠ 0)
    (hk2 : k2.natAbs < H) :
    let φ := (q - 1) * q ^ (k - 1)
    let ζ_φ := pow ζ q
    let ζ_m := pow ζ (q - 1)
    NormLe
      (sumList ((validPairs q k e).map (char6Term hq (show 1 ≤ k by omega) e ζ_φ ζ_m k1 k2 0 0 0 0)))
      (RatQ.ofNat (6 * φ * φ) / RatQ.ofNat (q ^ (k / 24))) := by
  intro φ ζ_φ ζ_m
  have hq5 := IsQualifyingPrime_ge5 hq
  have hk1_ge : 1 ≤ k := by omega
  let m := q ^ k
  let M := (q - 1) * m
  let B := q ^ (k / 24)
  let N1 := q ^ (k - 1)
  have hM_ge : 1000 ≤ M := bound_M_ge_1000 hq5 hk
  have hM_pos : 1 ≤ M := by omega
  have hφ_pos : 1 ≤ φ := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hB_pos : 1 ≤ B := Nat.pow_pos (by omega)
  have hN1_pos : 1 ≤ N1 := Nat.pow_pos (by omega)
  have hL_big' : 1000 * M ^ 8 * H * H ≤ L := hL_big
  have hLpos : 0 < L := by
    have hM8 : 1 ≤ M ^ 8 := Nat.pow_pos hM_pos
    have : 1 ≤ 1000 * M ^ 8 * H * H := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hM8) hH) hH
    omega
  have hM_φ : M = q * φ := by
    simp only [M, m, φ]
    have hqk : q ^ k = q * q ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      calc q ^ k = q ^ ((k - 1) + 1) := congrArg (q ^ ·) this
        _ = q ^ (k - 1) * q := Nat.pow_succ q (k - 1)
        _ = q * q ^ (k - 1) := Nat.mul_comm _ _
    rw [hqk]; ac_rfl
  have hM_N1 : M = (q * (q - 1)) * N1 := by rw [hM_φ]; simp only [φ, N1]; ac_rfl
  have hB_le_M : B ≤ M := by
    have h1 : B ≤ m := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : m ≤ M := Nat.le_mul_of_pos_left m (by omega); omega
  have hq_le_M : q - 1 ≤ M := by
    have : 1 ≤ m := Nat.pow_pos (by omega); exact Nat.le_mul_of_pos_right (q - 1) this
  have hζφ_ns : normSq ζ_φ = 1 := QC.normSq_pow_one hns q
  have hζm_ns : normSq ζ_m = 1 := QC.normSq_pow_one hns (q - 1)
  have hlam_len : (lambdaSet q φ e).length ≤ φ := by
    have := List.length_filter_le (fun d => goodCross q d && goodCross q (d + e)) (List.range φ)
    rwa [List.length_range] at this
  -- Swap sums via `sumList_validPairs_swap`:
  rw [sumList_validPairs_swap]
  -- Step 1: Approximate each `char6Term (t, d)` by `zpow ζ_φ (k2 * d)`:
  let targetD : Nat → QC := fun d =>
    sumList (((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).map (fun _ => zpow ζ_φ (k2 * (d : Int))))
  have heps1_nn : (0 : RatQ) ≤ RatQ.ofNat (4 * M * H) / RatQ.ofNat L :=
    RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos)
  have happrox_d : ∀ d ∈ lambdaSet q φ e,
      NormLe (sumList (((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).map
                (fun t => char6Term hq hk1_ge e ζ_φ ζ_m k1 k2 0 0 0 0 (t, d))) - targetD d)
        (RatQ.ofNat φ * (RatQ.ofNat (4 * M * H) / RatQ.ofNat L)) := by
    intro d hd
    have hd_lt : d < φ := List.mem_range.mp (List.mem_filter.mp hd).1
    have hinner := normLe_sumList_approx ((List.range φ).filter (fun t => jVal m φ e t d % q != 0))
      (fun t => char6Term hq hk1_ge e ζ_φ ζ_m k1 k2 0 0 0 0 (t, d))
      (fun _ => zpow ζ_φ (k2 * (d : Int)))
      (RatQ.ofNat (4 * M * H) / RatQ.ofNat L) heps1_nn (by
        intro t ht
        have ht_lt : t < φ := List.mem_range.mp (List.mem_filter.mp ht).1
        have hchar_eq : char6Term hq hk1_ge e ζ_φ ζ_m k1 k2 0 0 0 0 (t, d) =
            zpow ζ_φ (k1 * (t : Int) + k2 * (((t + d) % φ : Nat) : Int)) := by
          unfold char6Term; dsimp only
          have hz0 : ∀ z : QC, zpow z 0 = 1 := fun _ => rfl
          simp only [Int.zero_mul, hz0, QC.mul_one, ← QC.zpow_add hζφ_ns]
          rfl
        rw [hchar_eq]
        let Q := (t + d) / φ
        have hQ_le : Q ≤ 1 := by
          have : t + d < φ * 2 := by omega
          have := Nat.div_lt_of_lt_mul this; omega
        have hdiff : (k1 * (t : Int) + k2 * (((t + d) % φ : Nat) : Int)) - k2 * (d : Int) =
            (-(k2 * (Q : Int))) * (φ : Int) := by
          have h1 : (((t + d) % φ : Nat) : Int) = (t : Int) + (d : Int) - (Q : Int) * (φ : Int) := by
            have hdm := Nat.div_add_mod (t + d) φ
            have hc := congrArg (fun n : Nat => (n : Int)) hdm
            simp only [Int.natCast_add, Int.natCast_mul] at hc
            simp only [Q]; rw [Int.mul_comm (φ : Int)] at hc; omega
          rw [h1, Int.mul_sub k2, Int.mul_add k2, Int.neg_mul, Int.mul_assoc]
          have h12 : k1 * (t : Int) + k2 * (t : Int) = 0 := by rw [← Int.add_mul, hk12, Int.zero_mul]
          omega
        have hbd := zpow_mod_approx hφ_pos (by omega : 1 ≤ q) hM_φ hLpos hns hM_err hchord _ _ _ hdiff
        apply QC.normLe_mono hbd
        apply RatQ.div_le_div_of_pos _ (RatQ.ofNat_pos hLpos)
        rw [RatQ.ofNat_le_iff, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
        have : k2.natAbs * Q ≤ H := by
          calc k2.natAbs * Q ≤ H * 1 := Nat.mul_le_mul (by omega) hQ_le
            _ = H := Nat.mul_one H
        exact Nat.mul_le_mul_left (4 * M) this)
    apply QC.normLe_mono hinner
    apply RatQ.mul_le_mul_of_nonneg_right _ heps1_nn
    rw [RatQ.ofNat_le_iff]
    have := List.length_filter_le (fun t => jVal m φ e t d % q != 0) (List.range φ)
    rwa [List.length_range] at this
  have happrox_all := normLe_sumList_approx (lambdaSet q φ e) _ targetD
    (RatQ.ofNat φ * (RatQ.ofNat (4 * M * H) / RatQ.ofNat L))
    (RatQ.mul_nonneg (RatQ.ofNat_nonneg φ) heps1_nn) happrox_d
  have happrox_clean : NormLe
      (sumList ((lambdaSet q φ e).map (fun d =>
        sumList (((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).map
          (fun t => char6Term hq hk1_ge e ζ_φ ζ_m k1 k2 0 0 0 0 (t, d))))) -
       sumList ((lambdaSet q φ e).map targetD))
      (RatQ.ofNat (φ * φ) / RatQ.ofNat B) := by
    apply QC.normLe_mono happrox_all
    rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul, ratQ_mul_div, ← RatQ.ofNat_mul]
    apply ratQ_div_le_div_of_mul hLpos hB_pos
    have hL1 : 4 * M * H * B ≤ L := by
      have hMB : M * H * B ≤ M ^ 8 * H * H := by
        have hM1 : M ≤ M ^ 7 := by
          have : M ^ 1 ≤ M ^ 7 := Nat.pow_le_pow_right hM_pos (by omega); rwa [Nat.pow_one] at this
        have h1 : M * B ≤ M ^ 8 := by
          calc M * B ≤ M ^ 7 * M := Nat.mul_le_mul hM1 hB_le_M
            _ = M ^ 8 := (Nat.pow_succ M 7).symm
        calc M * H * B = (M * B) * H := by ac_rfl
          _ ≤ M ^ 8 * H := Nat.mul_le_mul_right H h1
          _ ≤ M ^ 8 * H * H := Nat.le_mul_of_pos_right _ hH
      rw [show 4 * M * H * B = 4 * (M * H * B) by ac_rfl]
      exact mul_le_L_of_le (by omega) hMB hL_big'
    have hmul : (lambdaSet q φ e).length * φ * (4 * M * H) * B ≤ (φ * φ) * L := by
      have h1 : (lambdaSet q φ e).length * φ ≤ φ * φ := Nat.mul_le_mul_right φ hlam_len
      calc (lambdaSet q φ e).length * φ * (4 * M * H) * B
          = ((lambdaSet q φ e).length * φ) * (4 * M * H * B) := by ac_rfl
        _ ≤ (φ * φ) * L := Nat.mul_le_mul h1 hL1
    exact hmul
  -- Step 2: Factor out constant inner length `K_t := (q - 2) * q^(k - 1)` from `sumList (lambdaSet.map targetD)`:
  let K_t := (q - 2) * N1
  have hsum_const : ∀ (l : List Nat) (z : QC), sumList (l.map (fun _ => z)) = (⟨RatQ.ofNat l.length, 0⟩ : QC) * z := by
    intro l z; induction l with
    | nil =>
      simp only [List.map_nil, sumList, List.length_nil, RatQ.ofNat_zero]
      change (0 : QC) = (0 : QC) * z; rw [QC.zero_mul]
    | cons _ t ih =>
      simp only [List.map_cons, sumList, List.length_cons, ih]
      rw [RatQ.ofNat_add, RatQ.ofNat_one]
      have h1 : (⟨RatQ.ofNat t.length + 1, 0⟩ : QC) = (⟨1, 0⟩ : QC) + (⟨RatQ.ofNat t.length, 0⟩ : QC) := by
        show (⟨RatQ.ofNat t.length + 1, 0⟩ : QC) = ⟨1 + RatQ.ofNat t.length, 0 + 0⟩
        rw [RatQ.add_comm 1, RatQ.add_zero]
      rw [h1, QC.add_mul]
      change z + _ = (1 : QC) * z + _
      rw [QC.one_mul]
  have htarget_eq : sumList ((lambdaSet q φ e).map targetD) =
      (⟨RatQ.ofNat K_t, 0⟩ : QC) * sumList ((lambdaSet q φ e).map (fun d : Nat => zpow ζ_φ (k2 * (d : Int)))) := by
    rw [QC.sumList_mul_left, List.map_map]
    congr 1; apply List.map_congr_left; intro d hd
    simp only [targetD, hsum_const]
    have hlen := validT_card hq hk1_ge he hd
    dsimp only at hlen
    rw [hlen]; rfl
  -- Step 3: Reindex `d ∈ lambdaSet` as `(r0, s) ∈ goodR0 × List.range N1`, `d = r0 + (q - 1) * s`:
  let goodR0 := (List.range (q - 1)).filter (fun r0 => goodCross q r0 && goodCross q (r0 + e))
  let pairsD := goodR0.flatMap (fun r0 => (List.range N1).map (fun s => (r0, s)))
  have hnd_pairsD : pairsD.Nodup := by
    have hnd_fm : ∀ (l : List Nat), l.Nodup →
        (l.flatMap (fun r0 => (List.range N1).map (fun s => (r0, s)))).Nodup := by
      intro l hl; induction l with
      | nil => exact List.nodup_nil
      | cons u t ih =>
        have ⟨hu, ht⟩ := List.nodup_cons.mp hl
        rw [List.flatMap_cons]
        apply list_nodup_append
        · have hm : ∀ (ss : List Nat), ss.Nodup → (ss.map (fun s => (u, s))).Nodup := by
            intro ss hss; induction ss with
            | nil => exact List.nodup_nil
            | cons s0 st ihs =>
              have ⟨hs0, hst⟩ := List.nodup_cons.mp hss
              refine List.nodup_cons.mpr ⟨?_, ihs hst⟩
              intro hm; obtain ⟨s', hs', heq⟩ := List.mem_map.mp hm
              have hseq : s' = s0 := congrArg Prod.snd heq; subst hseq; exact hs0 hs'
          exact hm _ List.nodup_range
        · exact ih ht
        · intro p hp hm
          obtain ⟨s1, _, rfl⟩ := List.mem_map.mp hp
          simp only [List.mem_flatMap, List.mem_map] at hm
          obtain ⟨u2, hu2, _, _, heq⟩ := hm
          have hueq : u2 = u := congrArg Prod.fst heq; subst hueq; exact hu hu2
    exact hnd_fm goodR0 (list_nodup_filter _ List.nodup_range)
  have hbijD : sumList ((lambdaSet q φ e).map (fun d : Nat => zpow ζ_φ (k2 * (d : Int)))) =
      sumList (goodR0.map (fun r0 : Nat => zpow ζ_φ (k2 * (r0 : Int)) *
        sumList ((List.range N1).map (fun s : Nat => zpow (pow ζ (q * (q - 1))) (k2 * (s : Int)))))) := by
    have h1 : sumList (pairsD.map (fun p => zpow ζ_φ (k2 * ((p.1 + (q - 1) * p.2 : Nat) : Int)))) =
        sumList ((lambdaSet q φ e).map (fun d : Nat => zpow ζ_φ (k2 * (d : Int)))) := by
      apply sumList_perm_bij pairsD (lambdaSet q φ e) (fun p => p.1 + (q - 1) * p.2)
        (fun d : Nat => zpow ζ_φ (k2 * (d : Int))) hnd_pairsD (list_nodup_filter _ List.nodup_range)
      · intro p hp
        simp only [pairsD, List.mem_flatMap, List.mem_map, List.mem_range, goodR0, List.mem_filter] at hp
        obtain ⟨r0, ⟨hr0_lt, hr0_g⟩, s, hs_lt, rfl⟩ := hp
        rw [lambdaSet, List.mem_filter, List.mem_range]
        refine ⟨?_, ?_⟩
        · have : (q - 1) * s + (q - 1) ≤ (q - 1) * N1 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          show r0 + (q - 1) * s < (q - 1) * N1; omega
        · have hm1 : (r0 + (q - 1) * s) % (q - 1) = r0 % (q - 1) := Nat.add_mul_mod_self_left r0 (q - 1) s
          have hm2 : (r0 + (q - 1) * s + e) % (q - 1) = (r0 + e) % (q - 1) := by
            rw [show r0 + (q - 1) * s + e = (r0 + e) + (q - 1) * s by omega, Nat.add_mul_mod_self_left]
          simpa [goodCross, hm1, hm2] using hr0_g
      · intro p1 hp1 p2 hp2 heq
        simp only [pairsD, List.mem_flatMap, List.mem_map, List.mem_range, goodR0, List.mem_filter] at hp1 hp2
        obtain ⟨r1, ⟨hr1_lt, _⟩, s1, _, rfl⟩ := hp1
        obtain ⟨r2, ⟨hr2_lt, _⟩, s2, _, rfl⟩ := hp2
        have hreq : r1 = r2 := by
          have := congrArg (· % (q - 1)) heq
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1_lt, Nat.mod_eq_of_lt hr2_lt] at this
          exact this
        have hseq : s1 = s2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) (by dsimp only at heq; rw [hreq] at heq; omega)
        rw [hreq, hseq]
      · intro d hd
        rw [lambdaSet, List.mem_filter, List.mem_range] at hd
        let r0 := d % (q - 1)
        let s := d / (q - 1)
        have hr0_lt : r0 < q - 1 := Nat.mod_lt d (by omega)
        have hs_lt : s < N1 := Nat.div_lt_of_lt_mul hd.1
        have hd_eq : r0 + (q - 1) * s = d := by dsimp only [r0, s]; have := Nat.div_add_mod d (q - 1); omega
        refine ⟨(r0, s), ?_, hd_eq⟩
        simp only [pairsD, List.mem_flatMap, List.mem_map, List.mem_range, goodR0, List.mem_filter]
        refine ⟨r0, ⟨hr0_lt, ?_⟩, s, hs_lt, rfl⟩
        have hm1 : r0 % (q - 1) = d % (q - 1) := Nat.mod_mod d (q - 1)
        have hm2 : (r0 + e) % (q - 1) = (d + e) % (q - 1) := by
          rw [Nat.add_mod r0, hm1, ← Nat.add_mod]
        simpa [goodCross, hm1, hm2] using hd.2
    rw [← h1, sumList_flatMap_QC]
    congr 1; apply List.map_congr_left; intro r0 _
    rw [List.map_map, QC.sumList_mul_left, List.map_map]
    congr 1; apply List.map_congr_left; intro s _
    simp only [Function.comp_apply]
    rw [Int.natCast_add, Int.natCast_mul, Int.mul_add, QC.zpow_add hζφ_ns]
    congr 1
    have hre : k2 * (((q - 1 : Nat) : Int) * (s : Int)) = ((q - 1 : Nat) : Int) * (k2 * (s : Int)) := by ac_rfl
    rw [hre, ← zpow_pow_nat hζφ_ns (q - 1) (k2 * (s : Int)), QC.pow_mul]
  -- Step 4: Bound inner `s`-sum via `geom_sum_cancel` (`k2 % N1 ≠ 0`):
  have hk2_mod_ne : k2 % (N1 : Int) ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero h0
    have hna : k2.natAbs = N1 * u.natAbs := by rw [hu, Int.natAbs_mul, Int.natAbs_natCast]
    have hu_pos : 1 ≤ u.natAbs := by
      by_cases hu0 : u = 0
      · rw [hu0, Int.mul_zero] at hu; exact absurd hu hk2_ne
      · omega
    have hN1_ge : B ≤ N1 := Nat.pow_le_pow_right (by omega) (by omega)
    have : N1 ≤ k2.natAbs := by rw [hna]; exact Nat.le_mul_of_pos_right N1 hu_pos
    omega
  have hL_geom : 512 * M * M * M * (k2.natAbs + 1) ≤ L := by
    have h1 : M * M * M * (k2.natAbs + 1) ≤ M ^ 8 * H * H := by
      have hM3 : M * M * M ≤ M ^ 8 := by
        have : M * M * M = M ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
        rw [this]; exact Nat.pow_le_pow_right hM_pos (by omega)
      calc M * M * M * (k2.natAbs + 1) ≤ M ^ 8 * H := Nat.mul_le_mul hM3 (by omega)
        _ ≤ M ^ 8 * H * H := Nat.le_mul_of_pos_right _ hH
    rw [show 512 * M * M * M * (k2.natAbs + 1) = 512 * (M * M * M * (k2.natAbs + 1)) by ac_rfl]
    exact mul_le_L_of_le (by omega) h1 hL_big'
  have hgeom := geom_sum_cancel hN1_pos (Nat.mul_pos (by omega) (by omega)) hM_N1 hLpos hns hM_err hchord k2 hk2_mod_ne hL_geom
  dsimp only at hgeom
  have hgoodR0_len : goodR0.length ≤ q - 1 := by
    have := List.length_filter_le (fun r0 => goodCross q r0 && goodCross q (r0 + e)) (List.range (q - 1))
    rwa [List.length_range] at this
  have hlam_bound : NormLe (sumList ((lambdaSet q φ e).map (fun d : Nat => zpow ζ_φ (k2 * (d : Int)))))
      (RatQ.ofNat (q - 1) * (RatQ.ofNat (32 * M * M * k2.natAbs) / RatQ.ofNat L)) := by
    rw [hbijD]
    have hb := QC.normLe_sumList_const goodR0
      (fun r0 : Nat => zpow ζ_φ (k2 * (r0 : Int)) *
        sumList ((List.range N1).map (fun s : Nat => zpow (pow ζ (q * (q - 1))) (k2 * (s : Int)))))
      (RatQ.ofNat (32 * M * M * k2.natAbs) / RatQ.ofNat L)
      (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos)) (by
        intro r0 _
        have h1 := QC.normLe_mul (QC.normLe_of_normSq_one (QC.normSq_zpow_one hζφ_ns (k2 * (r0 : Int)))) hgeom
        rwa [RatQ.one_mul] at h1)
    apply QC.normLe_mono hb
    exact RatQ.mul_le_mul_of_nonneg_right ((RatQ.ofNat_le_iff _ _).mpr hgoodR0_len)
      (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos))
  have htarget_bound : NormLe (sumList ((lambdaSet q φ e).map targetD)) (RatQ.ofNat (φ * φ) / RatQ.ofNat B) := by
    rw [htarget_eq]
    have hKt_norm : NormLe (⟨RatQ.ofNat K_t, 0⟩ : QC) (RatQ.ofNat K_t) := by
      refine ⟨RatQ.ofNat_nonneg K_t, ?_⟩
      simp only [normSq, RatQ.mul_zero, RatQ.add_zero]
      exact RatQ.le_refl _
    have hmul_b := QC.normLe_mul hKt_norm hlam_bound
    apply QC.normLe_mono hmul_b
    rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul, ratQ_mul_div, ← RatQ.ofNat_mul]
    apply ratQ_div_le_div_of_mul hLpos hB_pos
    have hKt_le : K_t ≤ φ := Nat.mul_le_mul_right N1 (by omega)
    have hL2 : (q - 1) * (32 * M * M * k2.natAbs) * B ≤ φ * L := by
      have h1 : (q - 1) * (32 * M * M * k2.natAbs) * B ≤ L := by
        have hM4 : (q - 1) * (M * M) * B ≤ M ^ 8 := by
          have hqM : (q - 1) * (M * M) ≤ M ^ 3 := by
            have : M ^ 3 = M * (M * M) := by simp [Nat.pow_succ, Nat.mul_assoc]
            rw [this]; exact Nat.mul_le_mul_right (M * M) hq_le_M
          have h4 : (q - 1) * (M * M) * B ≤ M ^ 4 := by
            calc (q - 1) * (M * M) * B ≤ M ^ 3 * M := Nat.mul_le_mul hqM hB_le_M
              _ = M ^ 4 := (Nat.pow_succ M 3).symm
          exact Nat.le_trans h4 (Nat.pow_le_pow_right hM_pos (by omega))
        have h3 : ((q - 1) * (M * M) * B) * k2.natAbs ≤ M ^ 8 * H * H := by
          calc ((q - 1) * (M * M) * B) * k2.natAbs
              ≤ M ^ 8 * H := Nat.mul_le_mul hM4 (by omega)
            _ ≤ M ^ 8 * H * H := Nat.le_mul_of_pos_right _ hH
        rw [show (q - 1) * (32 * M * M * k2.natAbs) * B = 32 * (((q - 1) * (M * M) * B) * k2.natAbs) by ac_rfl]
        exact mul_le_L_of_le (by omega) h3 hL_big'
      calc (q - 1) * (32 * M * M * k2.natAbs) * B ≤ L := h1
        _ ≤ φ * L := Nat.le_mul_of_pos_left L hφ_pos
    calc K_t * (q - 1) * (32 * M * M * k2.natAbs) * B
        = K_t * ((q - 1) * (32 * M * M * k2.natAbs) * B) := by ac_rfl
      _ ≤ φ * (φ * L) := Nat.mul_le_mul hKt_le hL2
      _ = φ * φ * L := by ac_rfl
  -- Combine Step 1 + Step 4:
  have hcomb := normLe_of_approx happrox_clean htarget_bound
  apply QC.normLe_mono hcomb
  rw [← RatQ.add_div, ← RatQ.ofNat_add]
  apply RatQ.div_le_div_of_pos _ (RatQ.ofNat_pos hB_pos)
  rw [RatQ.ofNat_le_iff]
  have e6 : 6 * φ * φ = φ * φ + φ * φ + 4 * (φ * φ) := by
    have : 6 * φ * φ = 6 * (φ * φ) := by ac_rfl
    rw [this]; omega
  omega

/-- **6D CASE 2 (`k1 + k2 = 0 ∧ k3 = 0 ∧ (k4 ≠ 0 ∨ k5 ≠ 0 ∨ k6 ≠ 0)`):**
    Inner `y`-sum is purely linear in `y` with coefficient `c1(d) = k4 + k5*lam + k6*β`;
    `c1(d) * denom ≡ cA*lam² + cB*lam + cC (mod Ny)` isolates `badD` via `quad_root_lift_count`! -/
theorem char_sum_6d_case2 {q k e H L : Nat} {ζ : QC}
    (hq : IsQualifyingPrime q) (hk : 36 ≤ k) (he : e = 1 ∨ e = 2)
    (hH : 1 ≤ H) (hH_small : 2 * H ≤ q ^ (k / 24))
    (hns : normSq ζ = 1)
    (hL_big : 1000 * ((q - 1) * q ^ k) ^ 8 * H * H ≤ L)
    (hM_err : NormLe (pow ζ ((q - 1) * q ^ k) - 1) (RatQ.ofNat (4 * ((q - 1) * q ^ k)) / RatQ.ofNat L))
    (hchord : ∀ a, 1 ≤ a → a < (q - 1) * q ^ k →
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (Nat.min a ((q - 1) * q ^ k - a)) / RatQ.ofNat ((q - 1) * q ^ k)) *
        (RatQ.ofNat (Nat.min a ((q - 1) * q ^ k - a)) / RatQ.ofNat ((q - 1) * q ^ k))) ≤ normSq (pow ζ a - 1))
    (k1 k2 k4 k5 k6 : Int) (hk12 : k1 + k2 = 0)
    (hne456 : k4 ≠ 0 ∨ k5 ≠ 0 ∨ k6 ≠ 0)
    (hk1 : k1.natAbs < H) (hk2 : k2.natAbs < H)
    (hk4 : k4.natAbs < H) (hk5 : k5.natAbs < H) (hk6 : k6.natAbs < H) :
    let φ := (q - 1) * q ^ (k - 1)
    let ζ_φ := pow ζ q
    let ζ_m := pow ζ (q - 1)
    NormLe
      (sumList ((validPairs q k e).map (char6Term hq (show 1 ≤ k by omega) e ζ_φ ζ_m k1 k2 0 k4 k5 k6)))
      (RatQ.ofNat (6 * φ * φ) / RatQ.ofNat (q ^ (k / 24))) := by
  intro φ ζ_φ ζ_m
  have hq5 := IsQualifyingPrime_ge5 hq
  have hk1_ge : 1 ≤ k := by omega
  have hk4_ge : 4 ≤ k := by omega
  let m := q ^ k
  let M := (q - 1) * m
  let r := (k + 2) / 3
  let φ_r := (q - 1) * q ^ (r - 1)
  let Ny := q ^ (k - r)
  let B := q ^ (k / 24)
  let ζ_Ny := pow ζ ((q - 1) * q ^ r)
  have hM_ge : 1000 ≤ M := bound_M_ge_1000 hq5 hk
  have hM_pos : 1 ≤ M := by omega
  have hm_pos : 1 ≤ m := Nat.pow_pos (by omega)
  have hφ_pos : 1 ≤ φ := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hNy_pos : 1 ≤ Ny := Nat.pow_pos (by omega)
  have hB_pos : 1 ≤ B := Nat.pow_pos (by omega)
  have hL_big' : 1000 * M ^ 8 * H * H ≤ L := hL_big
  have hLpos : 0 < L := by
    have hM8 : 1 ≤ M ^ 8 := Nat.pow_pos hM_pos
    have : 1 ≤ 1000 * M ^ 8 * H * H := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hM8) hH) hH
    omega
  have hφ_fac : φ = φ_r * Ny := by
    simp only [φ, φ_r, Ny]; rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have hM_Ny : M = ((q - 1) * q ^ r) * Ny := by
    simp only [M, m, Ny]; rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hNy_dvd_m : Ny ∣ m := pow_dvd_pow_of_le q (by omega)
  have hm_le_M : m ≤ M := Nat.le_mul_of_pos_left m (by omega)
  have hB_le_M : B ≤ M := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hm_le_M
  have hζφ_ns : normSq ζ_φ = 1 := QC.normSq_pow_one hns q
  have hζm_ns : normSq ζ_m = 1 := QC.normSq_pow_one hns (q - 1)
  have hζNy_ns : normSq ζ_Ny = 1 := QC.normSq_pow_one hns ((q - 1) * q ^ r)
  have hlam_len : (lambdaSet q φ e).length ≤ φ := by
    have := List.length_filter_le (fun d => goodCross q d && goodCross q (d + e)) (List.range φ)
    rwa [List.length_range] at this
  -- Swap sums via `sumList_validPairs_swap`:
  rw [sumList_validPairs_swap]
  -- Define approximated inner sum per `d`:
  let c1dOf : Nat → Int := fun d => k4 + k5 * (lamVal m d : Int) + k6 * (betaVal q k e d : Int)
  let approxD : Nat → QC := fun d =>
    let α := alphaVal q k e d
    let β := betaVal q k e d
    let lam := lamVal m d
    let goodI0 := (List.range (q ^ r)).filter (fun i0 : Nat => (i0 % q != 0) && (((α + β * i0) % q) != 0))
    let phase6 : Nat → QC := fun i0 =>
      zpow ζ_φ (k2 * (d : Int) + (k1 + k2) * (dlog hq hk1_ge i0 : Int) +
                (0 : Int) * (dlog hq hk1_ge ((α + β * i0) % m) : Int)) *
      zpow ζ_m (k4 * (i0 : Int) + k5 * ((i0 * lam : Nat) : Int) + k6 * (((α + β * i0) % m : Nat) : Int))
    sumList (goodI0.map (fun i0 => phase6 i0 *
      sumList ((List.range Ny).map (fun y : Nat => zpow ζ_Ny (c1dOf d * (y : Int))))))
  -- Step 1: Total approximation error across `d ∈ lambdaSet` is `≤ φ² / B`:
  have happrox_d : ∀ d ∈ lambdaSet q φ e,
      NormLe (sumList (((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).map
                (fun t => char6Term hq hk1_ge e ζ_φ ζ_m k1 k2 0 k4 k5 k6 (t, d))) - approxD d)
        (RatQ.ofNat φ * (RatQ.ofNat (64 * M * M * M * H) / RatQ.ofNat L)) := by
    intro d hd
    have h0_lt : (0 : Int).natAbs < H := by simp; omega
    have hi := char_sum_6d_inner_approx hq hk4_ge he hd hH hLpos hns hM_err hchord
      k1 k2 0 k4 k5 k6 hk1 hk2 h0_lt hk4 hk5 hk6
    dsimp only at hi
    have heq_in : sumList (((List.range (q ^ r)).filter (fun i0 : Nat => (i0 % q != 0) && (((alphaVal q k e d + betaVal q k e d * i0) % q) != 0))).map
        (fun i0 => (zpow ζ_φ (k2 * (d : Int) + (k1 + k2) * (dlog hq hk1_ge i0 : Int) +
                      (0 : Int) * (dlog hq hk1_ge ((alphaVal q k e d + betaVal q k e d * i0) % m) : Int)) *
                    zpow ζ_m (k4 * (i0 : Int) + k5 * ((i0 * lamVal m d : Nat) : Int) + k6 * (((alphaVal q k e d + betaVal q k e d * i0) % m : Nat) : Int))) *
          sumList ((List.range Ny).map (fun y : Nat =>
            zpow ζ_Ny (((k1 + k2) * (linCoeff q k i0 1 : Int) + (0 : Int) * (linCoeff q k ((alphaVal q k e d + betaVal q k e d * i0) % m) (betaVal q k e d) : Int) +
              k4 + k5 * (lamVal m d : Int) + k6 * (betaVal q k e d : Int)) * (y : Int) +
              ((k1 + k2) * (quadCoeff q k i0 1 : Int) + (0 : Int) * (quadCoeff q k ((alphaVal q k e d + betaVal q k e d * i0) % m) (betaVal q k e d) : Int)) * (tri y : Int)))))) =
        approxD d := by
      simp only [approxD, c1dOf, hk12, Int.zero_mul, Int.zero_add, Int.add_zero]
    change NormLe (sumList (((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).map
      (fun t => char6Term hq hk1_ge e ζ_φ ζ_m k1 k2 0 k4 k5 k6 (t, d))) - _)
      (RatQ.ofNat φ * (RatQ.ofNat (64 * M * M * M * H) / RatQ.ofNat L)) at hi
    rwa [heq_in] at hi
  have happrox_all : NormLe
      (sumList ((lambdaSet q φ e).map (fun d =>
        sumList (((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).map
          (fun t => char6Term hq hk1_ge e ζ_φ ζ_m k1 k2 0 k4 k5 k6 (t, d))))) -
       sumList ((lambdaSet q φ e).map approxD))
      (RatQ.ofNat (φ * φ) / RatQ.ofNat B) := by
    have h1 := normLe_sumList_approx (lambdaSet q φ e) _ approxD
      (RatQ.ofNat φ * (RatQ.ofNat (64 * M * M * M * H) / RatQ.ofNat L))
      (RatQ.mul_nonneg (RatQ.ofNat_nonneg φ) (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos)))
      happrox_d
    apply QC.normLe_mono h1
    rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul, ratQ_mul_div, ← RatQ.ofNat_mul]
    apply ratQ_div_le_div_of_mul hLpos hB_pos
    have hL64 : 64 * M * M * M * H * B ≤ L := by
      have hM4 : M * M * M * B ≤ M ^ 8 := by
        have h1 : M * M * M * B ≤ M ^ 4 := by
          have e3 : M * M * M = M ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
          rw [e3]; calc M ^ 3 * B ≤ M ^ 3 * M := Nat.mul_le_mul_left _ hB_le_M
            _ = M ^ 4 := (Nat.pow_succ M 3).symm
        exact Nat.le_trans h1 (Nat.pow_le_pow_right hM_pos (by omega))
      have h3 : (M * M * M * B) * H ≤ M ^ 8 * H * H := by
        calc (M * M * M * B) * H ≤ M ^ 8 * H := Nat.mul_le_mul_right H hM4
          _ ≤ M ^ 8 * H * H := Nat.le_mul_of_pos_right _ hH
      rw [show 64 * M * M * M * H * B = 64 * ((M * M * M * B) * H) by ac_rfl]
      exact mul_le_L_of_le (by omega) h3 hL_big'
    calc (lambdaSet q φ e).length * φ * (64 * M * M * M * H) * B
        = ((lambdaSet q φ e).length * φ) * (64 * M * M * M * H * B) := by ac_rfl
      _ ≤ (φ * φ) * L := Nat.mul_le_mul (Nat.mul_le_mul_right φ hlam_len) hL64
  -- Step 2: Split `lambdaSet` into `badD` (`Ny ∣ c1d`) and `goodD` (`Ny ∤ c1d`):
  let isBadD : Nat → Bool := fun d => (c1dOf d % (Ny : Int)) == 0
  let badD := (lambdaSet q φ e).filter isBadD
  let goodD := (lambdaSet q φ e).filter (fun d => !isBadD d)
  have hsplit := sumList_filter_split (lambdaSet q φ e) isBadD approxD
  have hgoodI0_le : ∀ d : Nat,
      ((List.range (q ^ r)).filter (fun i0 : Nat => (i0 % q != 0) && (((alphaVal q k e d + betaVal q k e d * i0) % q) != 0))).length ≤ φ_r := by
    intro d
    have hsub : ((List.range (q ^ r)).filter (fun i0 : Nat => (i0 % q != 0) && (((alphaVal q k e d + betaVal q k e d * i0) % q) != 0))).length ≤
        ((List.range (q ^ r)).filter (fun i0 : Nat => i0 % q != 0)).length := by
      apply nodup_len_le_of_inj (f := id) (list_nodup_filter _ List.nodup_range) (fun _ _ _ _ h => h)
      intro i0 hi0; rw [List.mem_filter] at hi0 ⊢; exact ⟨hi0.1, ((Bool.and_eq_true _ _).mp hi0.2).1⟩
    have hu := unitList_length (q := q) (k := r) (by omega) (by omega)
    simpa [unitList, φ_r] using Nat.le_trans hsub (Nat.le_of_eq hu)
  -- Step 2a: Bound `goodD` via `geom_sum_cancel` (`≤ φ² / B`):
  have hgoodD_bound : NormLe (sumList (goodD.map approxD)) (RatQ.ofNat (φ * φ) / RatQ.ofNat B) := by
    have hper_d : ∀ d ∈ goodD, NormLe (approxD d) (RatQ.ofNat φ * (RatQ.ofNat (96 * M * M * M * H) / RatQ.ofNat L)) := by
      intro d hd
      have hne_mod : c1dOf d % (Ny : Int) ≠ 0 := by
        have hb := (List.mem_filter.mp hd).2
        simp only [isBadD, Bool.not_eq_true', beq_eq_false_iff_ne] at hb
        exact hb
      have hc1_le : (c1dOf d).natAbs ≤ 3 * M * H := by
        simp only [c1dOf]
        have hlam_lt : lamVal m d < m := Nat.mod_lt _ hm_pos
        have hβ_lt : betaVal q k e d < m := Nat.mod_lt _ hm_pos
        have h1 := Int.natAbs_add_le (k4 + k5 * (lamVal m d : Int)) (k6 * (betaVal q k e d : Int))
        have h2 := Int.natAbs_add_le k4 (k5 * (lamVal m d : Int))
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1 h2
        have ha : k4.natAbs ≤ M * H := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left H hM_pos)
        have hb : k5.natAbs * lamVal m d ≤ M * H := by
          calc k5.natAbs * lamVal m d ≤ H * M := Nat.mul_le_mul (by omega) (by omega)
            _ = M * H := Nat.mul_comm H M
        have hc : k6.natAbs * betaVal q k e d ≤ M * H := by
          calc k6.natAbs * betaVal q k e d ≤ H * M := Nat.mul_le_mul (by omega) (by omega)
            _ = M * H := Nat.mul_comm H M
        have e3 : 3 * M * H = M * H + M * H + M * H := by
          rw [show (3 : Nat) = 1 + 1 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      have hL_g : 512 * M * M * M * ((c1dOf d).natAbs + 1) ≤ L := by
        have h1 : M * M * M * (3 * M * H + 1) ≤ 4 * M ^ 4 * H := by
          have e4 : 4 * M ^ 4 * H = 3 * (M * M * M * M * H) + M * M * M * M * H := by
            have : M ^ 4 = M * M * M * M := by simp [Nat.pow_succ, Nat.mul_assoc]
            rw [this, show (4 : Nat) = 3 + 1 from rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]; ac_rfl
          have h1a : M * M * M * (3 * M * H) = 3 * (M * M * M * M * H) := by ac_rfl
          have h1b : M * M * M ≤ M * M * M * M * H := by
            have : 1 ≤ M * H := Nat.mul_pos hM_pos hH
            calc M * M * M ≤ M * M * M * (M * H) := Nat.le_mul_of_pos_right _ this
              _ = M * M * M * M * H := by ac_rfl
          rw [Nat.mul_add, Nat.mul_one, h1a, e4]; omega
        have h2 : 512 * M * M * M * ((c1dOf d).natAbs + 1) ≤ 2048 * M ^ 4 * H := by
          calc 512 * M * M * M * ((c1dOf d).natAbs + 1)
              = 512 * (M * M * M * ((c1dOf d).natAbs + 1)) := by ac_rfl
            _ ≤ 512 * (M * M * M * (3 * M * H + 1)) := Nat.mul_le_mul_left 512 (Nat.mul_le_mul_left _ (by omega))
            _ ≤ 512 * (4 * M ^ 4 * H) := Nat.mul_le_mul_left 512 h1
            _ = (512 * 4) * (M ^ 4 * H) := by ac_rfl
            _ = 2048 * M ^ 4 * H := by rw [show 512 * 4 = 2048 from rfl, Nat.mul_assoc]
        have h3 : 2048 * M ^ 4 * H ≤ 1000 * M ^ 8 * H * H := by
          have hM4 : 2048 ≤ 1000 * M ^ 4 := by
            have : 1000 ≤ M ^ 4 := Nat.le_trans hM_ge (by
              have : M ^ 1 ≤ M ^ 4 := Nat.pow_le_pow_right hM_pos (by omega); rwa [Nat.pow_one] at this)
            omega
          have e8 : M ^ 8 = M ^ 4 * M ^ 4 := by rw [← Nat.pow_add]
          calc 2048 * M ^ 4 * H ≤ (1000 * M ^ 4) * M ^ 4 * H := Nat.mul_le_mul_right H (Nat.mul_le_mul_right _ hM4)
            _ = 1000 * M ^ 8 * H := by rw [e8]; ac_rfl
            _ ≤ 1000 * M ^ 8 * H * H := Nat.le_mul_of_pos_right _ hH
        omega
      have hg := geom_sum_cancel hNy_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) hM_Ny hLpos hns hM_err hchord (c1dOf d) hne_mod hL_g
      dsimp only at hg
      have hg2 : NormLe (sumList ((List.range Ny).map (fun y : Nat => zpow ζ_Ny (c1dOf d * (y : Int)))))
          (RatQ.ofNat (96 * M * M * M * H) / RatQ.ofNat L) := by
        apply QC.normLe_mono hg
        apply RatQ.div_le_div_of_pos _ (RatQ.ofNat_pos hLpos)
        rw [RatQ.ofNat_le_iff]
        calc 32 * M * M * (c1dOf d).natAbs ≤ 32 * M * M * (3 * M * H) := Nat.mul_le_mul_left _ hc1_le
          _ = 96 * M * M * M * H := by ac_rfl
      dsimp only [approxD]
      have hsum_d := QC.normLe_sumList_const
        ((List.range (q ^ r)).filter (fun i0 : Nat => (i0 % q != 0) && (((alphaVal q k e d + betaVal q k e d * i0) % q) != 0)))
        (fun i0 => (zpow ζ_φ (k2 * (d : Int) + (k1 + k2) * (dlog hq hk1_ge i0 : Int) +
              (0 : Int) * (dlog hq hk1_ge ((alphaVal q k e d + betaVal q k e d * i0) % m) : Int)) *
            zpow ζ_m (k4 * (i0 : Int) + k5 * ((i0 * lamVal m d : Nat) : Int) +
              k6 * (((alphaVal q k e d + betaVal q k e d * i0) % m : Nat) : Int))) *
          sumList ((List.range Ny).map (fun y : Nat => zpow ζ_Ny (c1dOf d * (y : Int)))))
        (RatQ.ofNat (96 * M * M * M * H) / RatQ.ofNat L)
        (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos)) (by
          intro i0 _
          have hph : normSq (zpow ζ_φ (k2 * (d : Int) + (k1 + k2) * (dlog hq hk1_ge i0 : Int) +
                (0 : Int) * (dlog hq hk1_ge ((alphaVal q k e d + betaVal q k e d * i0) % m) : Int)) *
              zpow ζ_m (k4 * (i0 : Int) + k5 * ((i0 * lamVal m d : Nat) : Int) +
                k6 * (((alphaVal q k e d + betaVal q k e d * i0) % m : Nat) : Int))) = 1 := by
            rw [QC.normSq_mul, QC.normSq_zpow_one hζφ_ns, QC.normSq_zpow_one hζm_ns, RatQ.mul_one]
          have hm := QC.normLe_mul (QC.normLe_of_normSq_one hph) hg2
          rwa [RatQ.one_mul] at hm)
      apply QC.normLe_mono hsum_d
      apply RatQ.mul_le_mul_of_nonneg_right _ (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos))
      rw [RatQ.ofNat_le_iff]
      have hφr_le : φ_r ≤ φ := by rw [hφ_fac]; exact Nat.le_mul_of_pos_right φ_r hNy_pos
      exact Nat.le_trans (hgoodI0_le d) hφr_le
    have hsum_g := QC.normLe_sumList_const goodD approxD
      (RatQ.ofNat φ * (RatQ.ofNat (96 * M * M * M * H) / RatQ.ofNat L))
      (RatQ.mul_nonneg (RatQ.ofNat_nonneg φ) (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hLpos)))
      hper_d
    apply QC.normLe_mono hsum_g
    rw [← RatQ.mul_assoc, ← RatQ.ofNat_mul, ratQ_mul_div, ← RatQ.ofNat_mul]
    apply ratQ_div_le_div_of_mul hLpos hB_pos
    have hgoodD_len : goodD.length ≤ φ :=
      Nat.le_trans (List.length_filter_le _ _) hlam_len
    have hL96 : 96 * M * M * M * H * B ≤ L := by
      have hM4 : M * M * M * B ≤ M ^ 8 := by
        have h1 : M * M * M * B ≤ M ^ 4 := by
          have e3 : M * M * M = M ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
          rw [e3]; calc M ^ 3 * B ≤ M ^ 3 * M := Nat.mul_le_mul_left _ hB_le_M
            _ = M ^ 4 := (Nat.pow_succ M 3).symm
        exact Nat.le_trans h1 (Nat.pow_le_pow_right hM_pos (by omega))
      have h3 : (M * M * M * B) * H ≤ M ^ 8 * H * H := by
        calc (M * M * M * B) * H ≤ M ^ 8 * H := Nat.mul_le_mul_right H hM4
          _ ≤ M ^ 8 * H * H := Nat.le_mul_of_pos_right _ hH
      rw [show 96 * M * M * M * H * B = 96 * ((M * M * M * B) * H) by ac_rfl]
      exact mul_le_L_of_le (by omega) h3 hL_big'
    calc goodD.length * φ * (96 * M * M * M * H) * B
        = (goodD.length * φ) * (96 * M * M * M * H * B) := by ac_rfl
      _ ≤ (φ * φ) * L := Nat.mul_le_mul (Nat.mul_le_mul_right φ hgoodD_len) hL96
  -- Step 2b: Bound `badD.length` via `quad_root_lift_count`, giving `NormLe badD_sum (4*φ²/B)`:
  let cA : Int := if e == 1 then -(2 * k5) else 4 * k5
  let cB : Int := if e == 1 then k5 - 2 * k4 - k6 else k5 + 4 * k4 - k6
  let cC : Int := k4 - k6
  have hcne : cA ≠ 0 ∨ cB ≠ 0 ∨ cC ≠ 0 := by
    rcases he with rfl | rfl
    · simp only [cA, cB, cC, beq_self_eq_true, ↓reduceIte]
      by_cases h1 : -(2 * k5) = 0
      · by_cases h2 : k5 - 2 * k4 - k6 = 0
        · by_cases h3 : k4 - k6 = 0
          · exfalso; omega
          · exact Or.inr (Or.inr h3)
        · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
    · simp only [cA, cB, cC, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : 4 * k5 = 0
      · by_cases h2 : k5 + 4 * k4 - k6 = 0
        · by_cases h3 : k4 - k6 = 0
          · exfalso; omega
          · exact Or.inr (Or.inr h3)
        · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
  have hc_abs : cA.natAbs < 6 * H ∧ cB.natAbs < 6 * H ∧ cC.natAbs < 6 * H := by
    rcases he with rfl | rfl
    · simp only [cA, cB, cC, beq_self_eq_true, ↓reduceIte]; omega
    · simp only [cA, cB, cC, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]; omega
  obtain ⟨v, cA', cB', cC', hA_eq, hB_eq, hC_eq, hprim, hv_le_or⟩ := exists_padic_factor_triple hq.1 cA cB cC hcne
  have hv_le : v ≤ k / 24 := by
    have hqv_lt : q ^ v < 6 * H := by rcases hv_le_or with h | h | h <;> omega
    have h6H_lt : 6 * H < q ^ (k / 24 + 1) := by
      rw [Nat.pow_succ]
      have h1 : 6 * H = 3 * (2 * H) := by omega
      have h2 : 3 * (2 * H) ≤ 3 * q ^ (k / 24) := Nat.mul_le_mul_left 3 hH_small
      have h3 : q ^ (k / 24) * 5 ≤ q ^ (k / 24) * q := Nat.mul_le_mul_left _ hq5
      have h4 : 1 ≤ q ^ (k / 24) := hB_pos
      omega
    by_cases hle : v ≤ k / 24
    · exact hle
    · exfalso
      have : q ^ (k / 24 + 1) ≤ q ^ v := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  let L_exp := k - r - v
  have hL_exp_pos : 1 ≤ L_exp := by omega
  have hL_exp_le : L_exp ≤ k := by omega
  have hbadD_len : badD.length ≤ 2 * q ^ (L_exp / 2) * q ^ (k - L_exp) := by
    have hsub : badD.length ≤ ((List.range (q ^ k)).filter (fun x : Nat =>
        ((cA' * (x : Int) * (x : Int) + cB' * (x : Int) + cC') % ((q ^ L_exp : Nat) : Int)) == 0)).length := by
      apply nodup_len_le_of_inj (f := lamVal m)
      · exact list_nodup_filter _ (list_nodup_filter _ List.nodup_range)
      · intro d1 hd1 d2 hd2 heq
        have hd1_lt := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hd1).1).1
        have hd2_lt := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hd2).1).1
        exact lamVal_inj hq hk1_ge hd1_lt hd2_lt heq
      · intro d hd
        have hd_lam : d ∈ lambdaSet q φ e := (List.mem_filter.mp hd).1
        have hd_bad : c1dOf d % (Ny : Int) = 0 := by
          have := (List.mem_filter.mp hd).2; simpa [isBadD] using this
        obtain ⟨_, _, _, _, hβ_denom, _⟩ := jVal_affine_form hq hk1_ge he hd_lam
        let lam := lamVal m d
        let denom := denomVal m e lam
        have hlam_lt : lam < m := Nat.mod_lt _ hm_pos
        -- Show `m ∣ c1dOf d * denom - (cA * lam^2 + cB * lam + cC)`:
        have hβ_int : ((m : Int) ∣ (betaVal q k e d : Int) * (denom : Int) + (1 + (lam : Int))) := by
          have hc := congrArg (fun n : Nat => (n : Int)) hβ_denom
          simp only [Int.natCast_emod, Int.natCast_add, Int.natCast_mul] at hc
          exact Int.dvd_of_emod_eq_zero hc
        have hdenom_int : ((m : Int) ∣ (denom : Int) - (if e == 1 then (1 : Int) - 2 * (lam : Int) else 1 + 4 * (lam : Int))) := by
          rcases he with rfl | rfl
          · simp only [denom, denomVal, beq_self_eq_true, ↓reduceIte]
            have hnat : ((1 + 2 * (m - lam)) % m + 2 * lam) % m = 1 % m := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have heq : 1 + 2 * (m - lam) + 2 * lam = 1 + m * 2 := by omega
              rw [heq, Nat.add_mul_mod_self_left]
            have hlt1 : 1 < m := by
              have : 5 ≤ m := Nat.le_trans hq5 (by
                have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk1_ge; rwa [Nat.pow_one] at this)
              omega
            rw [Nat.mod_eq_of_lt hlt1] at hnat
            have h2 : (((1 + 2 * (m - lam)) % m : Nat) : Int) - (1 - 2 * (lam : Int)) =
                ((((1 + 2 * (m - lam)) % m + 2 * lam : Nat) : Int) - 1) := by
              simp only [Int.natCast_add, Int.natCast_mul]; omega
            rw [h2]
            have hdm := Nat.div_add_mod ((1 + 2 * (m - lam)) % m + 2 * lam) m
            rw [hnat] at hdm
            refine ⟨(((1 + 2 * (m - lam)) % m + 2 * lam) / m : Nat), ?_⟩
            have hc := congrArg (fun n : Nat => (n : Int)) hdm
            simp only [Int.natCast_add, Int.natCast_mul] at hc; omega
          · simp only [denom, denomVal, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            have hdm := Nat.div_add_mod (1 + 4 * lam) m
            refine ⟨-(((1 + 4 * lam) / m : Nat) : Int), ?_⟩
            have hc := congrArg (fun n : Nat => (n : Int)) hdm
            simp only [Int.natCast_add, Int.natCast_mul] at hc
            rw [Int.mul_neg]; omega
        obtain ⟨uβ, huβ⟩ := hβ_int
        obtain ⟨ud, hud⟩ := hdenom_int
        have hm_dvd_diff : ((m : Int) ∣ c1dOf d * (denom : Int) - (cA * (lam : Int) * (lam : Int) + cB * (lam : Int) + cC)) := by
          have hβd_eq : (betaVal q k e d : Int) * (denom : Int) = (m : Int) * uβ - (1 + (lam : Int)) := by omega
          rcases he with rfl | rfl
          · simp only [cA, cB, cC, beq_self_eq_true, ↓reduceIte] at hud ⊢
            have hd_eq : (denom : Int) = (1 - 2 * (lam : Int)) + (m : Int) * ud := by omega
            refine ⟨(k4 + k5 * (lam : Int)) * ud + k6 * uβ, ?_⟩
            change (k4 + k5 * (lam : Int) + k6 * (betaVal q k 1 d : Int)) * (denom : Int) -
              (-(2 * k5) * (lam : Int) * (lam : Int) + (k5 - 2 * k4 - k6) * (lam : Int) + (k4 - k6)) = _
            rw [Int.add_mul (k4 + k5 * (lam : Int)), Int.mul_assoc k6, hβd_eq, hd_eq]
            have e1 : (k4 + k5 * (lam : Int)) * (1 - 2 * (lam : Int) + (m : Int) * ud) =
                (k4 + k5 * (lam : Int)) * (1 - 2 * (lam : Int)) + (m : Int) * ((k4 + k5 * (lam : Int)) * ud) := by
              rw [Int.mul_add]; congr 1; ac_rfl
            have e2 : (k4 + k5 * (lam : Int)) * (1 - 2 * (lam : Int)) =
                -(2 * k5 * (lam : Int) * (lam : Int)) + k5 * (lam : Int) - 2 * k4 * (lam : Int) + k4 := by
              rw [Int.add_mul, Int.mul_sub k4, Int.mul_sub (k5 * (lam : Int)), Int.mul_one, Int.mul_one]
              have a1 : k5 * (lam : Int) * (2 * (lam : Int)) = 2 * k5 * (lam : Int) * (lam : Int) := by ac_rfl
              have a2 : k4 * (2 * (lam : Int)) = 2 * k4 * (lam : Int) := by ac_rfl
              rw [a1, a2]; omega
            have e3 : k6 * ((m : Int) * uβ - (1 + (lam : Int))) =
                (m : Int) * (k6 * uβ) - k6 - k6 * (lam : Int) := by
              rw [Int.mul_sub, Int.mul_add, Int.mul_one]
              have a3 : k6 * ((m : Int) * uβ) = (m : Int) * (k6 * uβ) := by ac_rfl
              rw [a3]; omega
            have e4 : -(2 * k5) * (lam : Int) * (lam : Int) = -(2 * k5 * (lam : Int) * (lam : Int)) := by
              rw [Int.neg_mul, Int.neg_mul]
            rw [e1, e2, e3, e4, Int.mul_add (m : Int), Int.sub_mul (k5 - 2 * k4) k6, Int.sub_mul k5 (2 * k4)]
            omega
          · simp only [cA, cB, cC, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hud ⊢
            have hd_eq : (denom : Int) = (1 + 4 * (lam : Int)) + (m : Int) * ud := by omega
            refine ⟨(k4 + k5 * (lam : Int)) * ud + k6 * uβ, ?_⟩
            change (k4 + k5 * (lam : Int) + k6 * (betaVal q k 2 d : Int)) * (denom : Int) -
              (4 * k5 * (lam : Int) * (lam : Int) + (k5 + 4 * k4 - k6) * (lam : Int) + (k4 - k6)) = _
            rw [Int.add_mul (k4 + k5 * (lam : Int)), Int.mul_assoc k6, hβd_eq, hd_eq]
            have e1 : (k4 + k5 * (lam : Int)) * (1 + 4 * (lam : Int) + (m : Int) * ud) =
                (k4 + k5 * (lam : Int)) * (1 + 4 * (lam : Int)) + (m : Int) * ((k4 + k5 * (lam : Int)) * ud) := by
              rw [Int.mul_add]; congr 1; ac_rfl
            have e2 : (k4 + k5 * (lam : Int)) * (1 + 4 * (lam : Int)) =
                4 * k5 * (lam : Int) * (lam : Int) + k5 * (lam : Int) + 4 * k4 * (lam : Int) + k4 := by
              rw [Int.add_mul, Int.mul_add k4, Int.mul_add (k5 * (lam : Int)), Int.mul_one, Int.mul_one]
              have a1 : k5 * (lam : Int) * (4 * (lam : Int)) = 4 * k5 * (lam : Int) * (lam : Int) := by ac_rfl
              have a2 : k4 * (4 * (lam : Int)) = 4 * k4 * (lam : Int) := by ac_rfl
              rw [a1, a2]; omega
            have e3 : k6 * ((m : Int) * uβ - (1 + (lam : Int))) =
                (m : Int) * (k6 * uβ) - k6 - k6 * (lam : Int) := by
              rw [Int.mul_sub, Int.mul_add, Int.mul_one]
              have a3 : k6 * ((m : Int) * uβ) = (m : Int) * (k6 * uβ) := by ac_rfl
              rw [a3]; omega
            rw [e1, e2, e3, Int.mul_add (m : Int), Int.sub_mul (k5 + 4 * k4) k6, Int.add_mul k5 (4 * k4)]
            omega
        -- Since `Ny ∣ c1dOf d` and `Ny ∣ m`, `Ny ∣ cA*lam^2 + cB*lam + cC = q^v * P'(lam)`:
        obtain ⟨u1, hu1⟩ := Int.dvd_of_emod_eq_zero hd_bad
        obtain ⟨u2, hu2⟩ := hm_dvd_diff
        obtain ⟨um, hum⟩ := hNy_dvd_m
        have hNy_dvd_P : ((Ny : Int) ∣ cA * (lam : Int) * (lam : Int) + cB * (lam : Int) + cC) := by
          refine ⟨u1 * (denom : Int) - (um : Int) * u2, ?_⟩
          have hm_i : (m : Int) = (Ny : Int) * (um : Int) := by rw [hum, Int.natCast_mul]
          rw [hm_i] at hu2
          rw [Int.mul_sub, ← Int.mul_assoc (Ny : Int) u1, ← hu1, ← Int.mul_assoc (Ny : Int) (um : Int)]
          omega
        -- Cancel `q^v` (`Ny = q^v * q^L_exp`):
        have hNy_split : (Ny : Int) = ((q ^ v : Nat) : Int) * ((q ^ L_exp : Nat) : Int) := by
          have : Ny = q ^ v * q ^ L_exp := by simp only [Ny, L_exp]; rw [← Nat.pow_add]; congr 1; omega
          rw [this, Int.natCast_mul]
        have hP_fac : cA * (lam : Int) * (lam : Int) + cB * (lam : Int) + cC =
            ((q ^ v : Nat) : Int) * (cA' * (lam : Int) * (lam : Int) + cB' * (lam : Int) + cC') := by
          rw [hA_eq, hB_eq, hC_eq, Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc cA']
        obtain ⟨up, hup⟩ := hNy_dvd_P
        rw [hP_fac, hNy_split, Int.mul_assoc ((q ^ v : Nat) : Int) ((q ^ L_exp : Nat) : Int)] at hup
        have hqv_ne : ((q ^ v : Nat) : Int) ≠ 0 := by have := Nat.pow_pos (a := q) (n := v) (by omega); omega
        have hP'_dvd : ((q ^ L_exp : Nat) : Int) ∣ cA' * (lam : Int) * (lam : Int) + cB' * (lam : Int) + cC' :=
          ⟨up, Int.eq_of_mul_eq_mul_left hqv_ne hup⟩
        have hP'_mod0 : (cA' * (lamVal m d : Int) * (lamVal m d : Int) + cB' * (lamVal m d : Int) + cC') % ((q ^ L_exp : Nat) : Int) = 0 :=
          Int.emod_eq_zero_of_dvd hP'_dvd
        rw [List.mem_filter, List.mem_range]
        refine ⟨hlam_lt, ?_⟩
        rw [hP'_mod0]; rfl
    exact Nat.le_trans hsub (quad_root_lift_count hq.1 hq5 hL_exp_pos hL_exp_le cA' cB' cC' hprim)
  have hbadD_bound : NormLe (sumList (badD.map approxD)) (RatQ.ofNat (4 * φ * φ) / RatQ.ofNat B) := by
    have htriv_d : ∀ d ∈ badD, NormLe (approxD d) (RatQ.ofNat φ) := by
      intro d _
      dsimp only [approxD]
      have hinner := QC.normLe_sumList_const
        ((List.range (q ^ r)).filter (fun i0 : Nat => (i0 % q != 0) && (((alphaVal q k e d + betaVal q k e d * i0) % q) != 0)))
        (fun i0 => (zpow ζ_φ (k2 * (d : Int) + (k1 + k2) * (dlog hq hk1_ge i0 : Int) +
              (0 : Int) * (dlog hq hk1_ge ((alphaVal q k e d + betaVal q k e d * i0) % m) : Int)) *
            zpow ζ_m (k4 * (i0 : Int) + k5 * ((i0 * lamVal m d : Nat) : Int) +
              k6 * (((alphaVal q k e d + betaVal q k e d * i0) % m : Nat) : Int))) *
          sumList ((List.range Ny).map (fun y : Nat => zpow ζ_Ny (c1dOf d * (y : Int)))))
        (RatQ.ofNat Ny) (RatQ.ofNat_nonneg Ny) (by
        intro i0 _
        have hph : normSq (zpow ζ_φ (k2 * (d : Int) + (k1 + k2) * (dlog hq hk1_ge i0 : Int) +
              (0 : Int) * (dlog hq hk1_ge ((alphaVal q k e d + betaVal q k e d * i0) % m) : Int)) *
            zpow ζ_m (k4 * (i0 : Int) + k5 * ((i0 * lamVal m d : Nat) : Int) +
              k6 * (((alphaVal q k e d + betaVal q k e d * i0) % m : Nat) : Int))) = 1 := by
          rw [QC.normSq_mul, QC.normSq_zpow_one hζφ_ns, QC.normSq_zpow_one hζm_ns, RatQ.mul_one]
        have hy := QC.normLe_sumList_const (List.range Ny)
          (fun y : Nat => zpow ζ_Ny (c1dOf d * (y : Int))) 1 (RatQ.ofNat_nonneg 1) (fun y _ =>
          QC.normLe_of_normSq_one (QC.normSq_zpow_one hζNy_ns _))
        rw [List.length_range, RatQ.mul_one] at hy
        have hm := QC.normLe_mul (QC.normLe_of_normSq_one hph) hy
        rwa [RatQ.one_mul] at hm)
      apply QC.normLe_mono hinner
      rw [← RatQ.ofNat_mul, RatQ.ofNat_le_iff, hφ_fac]
      exact Nat.mul_le_mul_right Ny (hgoodI0_le d)
    have hsum_b := QC.normLe_sumList_const badD approxD (RatQ.ofNat φ) (RatQ.ofNat_nonneg φ) htriv_d
    apply QC.normLe_mono hsum_b
    rw [← RatQ.ofNat_mul, ← ratQ_div_one (RatQ.ofNat (badD.length * φ)), ← RatQ.ofNat_one]
    apply ratQ_div_le_div_of_mul (by omega : 0 < 1) hB_pos
    rw [Nat.mul_one]
    have hbadB_le : badD.length * B ≤ 4 * φ := by
      have hexp : L_exp / 2 + (k - L_exp) + k / 24 ≤ k := by omega
      have hq_le_2φ : q ^ k ≤ 2 * φ := by
        have hqk : q ^ k = q * q ^ (k - 1) := by
          have : k = (k - 1) + 1 := by omega
          calc q ^ k = q ^ ((k - 1) + 1) := congrArg (q ^ ·) this
            _ = q ^ (k - 1) * q := Nat.pow_succ q (k - 1)
            _ = q * q ^ (k - 1) := Nat.mul_comm _ _
        rw [hqk]; simp only [φ]
        have : q ≤ 2 * (q - 1) := by omega
        calc q * q ^ (k - 1) ≤ (2 * (q - 1)) * q ^ (k - 1) := Nat.mul_le_mul_right _ this
          _ = 2 * ((q - 1) * q ^ (k - 1)) := by ac_rfl
      calc badD.length * B
          ≤ (2 * q ^ (L_exp / 2) * q ^ (k - L_exp)) * q ^ (k / 24) := Nat.mul_le_mul_right B hbadD_len
        _ = 2 * (q ^ (L_exp / 2) * q ^ (k - L_exp) * q ^ (k / 24)) := by ac_rfl
        _ = 2 * q ^ (L_exp / 2 + (k - L_exp) + k / 24) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ ≤ 2 * q ^ k := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hexp)
        _ ≤ 2 * (2 * φ) := Nat.mul_le_mul_left 2 hq_le_2φ
        _ = 4 * φ := by omega
    calc badD.length * φ * B = (badD.length * B) * φ := by ac_rfl
      _ ≤ (4 * φ) * φ := Nat.mul_le_mul_right φ hbadB_le
      _ = 4 * φ * φ := by ac_rfl
  -- Combine approx + goodD + badD = (1 + 1 + 4) * φ² / B = 6 * φ² / B:
  have happrox_sum_bd : NormLe (sumList ((lambdaSet q φ e).map approxD))
      (RatQ.ofNat (4 * φ * φ) / RatQ.ofNat B + RatQ.ofNat (φ * φ) / RatQ.ofNat B) := by
    rw [hsplit]; exact QC.normLe_add hbadD_bound hgoodD_bound
  have htot := normLe_of_approx happrox_all happrox_sum_bd
  apply QC.normLe_mono htot
  rw [← RatQ.add_div, ← RatQ.add_div, ← RatQ.ofNat_add, ← RatQ.ofNat_add]
  apply RatQ.div_le_div_of_pos _ (RatQ.ofNat_pos hB_pos)
  rw [RatQ.ofNat_le_iff]
  have e4 : 4 * φ * φ = 4 * (φ * φ) := by ac_rfl
  have e6 : 6 * φ * φ = 6 * (φ * φ) := by ac_rfl
  omega

/-- **6D CASE 3 (`k1 + k2 ≠ 0 ∨ k3 ≠ 0`):**
    For EVERY fixed `d ∈ lambdaSet`, quadratic Weyl differencing on `y < Ny` + Cauchy–Schwarz
    over `okI0` + `quad_root_lift_count` on `badI0` bounds the inner `t`-sum by `6 * φ / q^(k/24)`! -/
theorem char_sum_6d_case3 {q k e H L : Nat} {ζ : QC}
    (hq : IsQualifyingPrime q) (hk : 36 ≤ k) (he : e = 1 ∨ e = 2)
    (hH : 1 ≤ H) (hH_small : 2 * H ≤ q ^ (k / 24))
    (hns : normSq ζ = 1)
    (hL_big : 1000 * ((q - 1) * q ^ k) ^ 8 * H * H ≤ L)
    (hM_err : NormLe (pow ζ ((q - 1) * q ^ k) - 1) (RatQ.ofNat (4 * ((q - 1) * q ^ k)) / RatQ.ofNat L))
    (hchord : ∀ a, 1 ≤ a → a < (q - 1) * q ^ k →
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (Nat.min a ((q - 1) * q ^ k - a)) / RatQ.ofNat ((q - 1) * q ^ k)) *
        (RatQ.ofNat (Nat.min a ((q - 1) * q ^ k - a)) / RatQ.ofNat ((q - 1) * q ^ k))) ≤ normSq (pow ζ a - 1))
    (k1 k2 k3 k4 k5 k6 : Int) (hne3 : k1 + k2 ≠ 0 ∨ k3 ≠ 0)
    (hk1 : k1.natAbs < H) (hk2 : k2.natAbs < H) (hk3 : k3.natAbs < H)
    (hk4 : k4.natAbs < H) (hk5 : k5.natAbs < H) (hk6 : k6.natAbs < H) :
    let φ := (q - 1) * q ^ (k - 1)
    let ζ_φ := pow ζ q
    let ζ_m := pow ζ (q - 1)
    NormLe
      (sumList ((validPairs q k e).map (char6Term hq (show 1 ≤ k by omega) e ζ_φ ζ_m k1 k2 k3 k4 k5 k6)))
      (RatQ.ofNat (6 * φ * φ) / RatQ.ofNat (q ^ (k / 24))) := by
  intro φ ζ_φ ζ_m
  have hq5 := IsQualifyingPrime_ge5 hq
  have hk1_ge : 1 ≤ k := by omega
  have hk4_ge : 4 ≤ k := by omega
  let m := q ^ k
  let M := (q - 1) * m
  let r := (k + 2) / 3
  let φ_r := (q - 1) * q ^ (r - 1)
  let Ny := q ^ (k - r)
  let B := q ^ (k / 24)
  let s := k / 6
  let ζ_Ny := pow ζ ((q - 1) * q ^ r)
  let K12 := k1 + k2
  have hM_ge : 1000 ≤ M := bound_M_ge_1000 hq5 hk
  have hM_pos : 1 ≤ M := by omega
  have hm_pos : 1 ≤ m := Nat.pow_pos (by omega)
  have hφ_pos : 1 ≤ φ := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hφr_pos : 1 ≤ φ_r := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hNy_pos : 1 ≤ Ny := Nat.pow_pos (by omega)
  have hNy_odd : Ny % 2 = 1 := pow_odd_of_prime hq (k - r)
  have hB_pos : 1 ≤ B := Nat.pow_pos (by omega)
  have hL_big' : 1000 * M ^ 8 * H * H ≤ L := hL_big
  have hLpos : 0 < L := by
    have hM8 : 1 ≤ M ^ 8 := Nat.pow_pos hM_pos
    have : 1 ≤ 1000 * M ^ 8 * H * H := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hM8) hH) hH
    omega
  have hφ_fac : φ = φ_r * Ny := by
    simp only [φ, φ_r, Ny]; rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have hM_Ny : M = ((q - 1) * q ^ r) * Ny := by
    simp only [M, m, Ny]; rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have hNy_dvd_m : Ny ∣ m := pow_dvd_pow_of_le q (by omega)
  have hq_dvd_m : q ∣ m := by
    have : q ^ 1 ∣ q ^ k := pow_dvd_pow_of_le q hk1_ge; rwa [Nat.pow_one] at this
  have hm_le_M : m ≤ M := Nat.le_mul_of_pos_left m (by omega)
  have hNy_le_M : Ny ≤ M := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hm_le_M
  have hB_le_M : B ≤ M := Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hm_le_M
  have hζφ_ns : normSq ζ_φ = 1 := QC.normSq_pow_one hns q
  have hζm_ns : normSq ζ_m = 1 := QC.normSq_pow_one hns (q - 1)
  have hζNy_ns : normSq ζ_Ny = 1 := QC.normSq_pow_one hns ((q - 1) * q ^ r)
  have hlam_len : (lambdaSet q φ e).length ≤ φ := by
    have := List.length_filter_le (fun d => goodCross q d && goodCross q (d + e)) (List.range φ)
    rwa [List.length_range] at this
  -- Factor `(K12, k3) = q^v * (K12', k3')`:
  obtain ⟨v, K12', k3', hK12_eq, hk3_eq, hprim_K, hv_le_or⟩ := exists_padic_factor_pair hq.1 K12 k3 hne3
  have hv_lt : v < k / 24 := by
    have hK12_lt : K12.natAbs < 2 * H := by have := Int.natAbs_add_le k1 k2; omega
    have hqv_lt : q ^ v < q ^ (k / 24) := by
      have : q ^ v < 2 * H := by rcases hv_le_or with h | h <;> omega
      omega
    by_cases hlt : v < k / 24
    · exact hlt
    · exfalso
      have : q ^ (k / 24) ≤ q ^ v := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  -- Swap sums via `sumList_validPairs_swap` and bound EACH `d ∈ lambdaSet` by `6 * φ / B`:
  rw [sumList_validPairs_swap]
  have hper_d : ∀ d ∈ lambdaSet q φ e,
      NormLe (sumList (((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).map
                (fun t => char6Term hq hk1_ge e ζ_φ ζ_m k1 k2 k3 k4 k5 k6 (t, d))))
        (RatQ.ofNat (6 * φ) / RatQ.ofNat B) := by
    intro d hd
    let α := alphaVal q k e d
    let β := betaVal q k e d
    let lam := lamVal m d
    let goodI0 := (List.range (q ^ r)).filter (fun i0 : Nat => (i0 % q != 0) && (((α + β * i0) % q) != 0))
    let j0Of : Nat → Nat := fun i0 => (α + β * i0) % m
    let c1Of : Nat → Int := fun i0 =>
      K12 * (linCoeff q k i0 1 : Int) + k3 * (linCoeff q k (j0Of i0) β : Int) +
      k4 + k5 * (lam : Int) + k6 * (β : Int)
    let c2Of : Nat → Int := fun i0 =>
      K12 * (quadCoeff q k i0 1 : Int) + k3 * (quadCoeff q k (j0Of i0) β : Int)
    let phase6 : Nat → QC := fun i0 =>
      zpow ζ_φ (k2 * (d : Int) + K12 * (dlog hq hk1_ge i0 : Int) + k3 * (dlog hq hk1_ge (j0Of i0) : Int)) *
      zpow ζ_m (k4 * (i0 : Int) + k5 * ((i0 * lam : Nat) : Int) + k6 * (j0Of i0 : Int))
    let termI0 : Nat → QC := fun i0 => phase6 i0 *
      sumList ((List.range Ny).map (fun y : Nat => zpow ζ_Ny (c1Of i0 * (y : Int) + c2Of i0 * (tri y : Int))))
    obtain ⟨_, hβ_lt, hα_c, hβ_c, _, _⟩ := jVal_affine_form hq hk1_ge he hd
    have hgoodI0_le : goodI0.length ≤ φ_r := by
      have hsub : goodI0.length ≤ ((List.range (q ^ r)).filter (fun i0 : Nat => i0 % q != 0)).length := by
        apply nodup_len_le_of_inj (f := id) (list_nodup_filter _ List.nodup_range) (fun _ _ _ _ h => h)
        intro i0 hi0; rw [List.mem_filter] at hi0 ⊢; exact ⟨hi0.1, ((Bool.and_eq_true _ _).mp hi0.2).1⟩
      have hu := unitList_length (q := q) (k := r) (by omega) (by omega)
      simpa [unitList, φ_r] using Nat.le_trans hsub (Nat.le_of_eq hu)
    -- Step 1: Inner approximation error `≤ φ / B`:
    have happrox := char_sum_6d_inner_approx hq hk4_ge he hd hH hLpos hns hM_err hchord
      k1 k2 k3 k4 k5 k6 hk1 hk2 hk3 hk4 hk5 hk6
    dsimp only at happrox
    have happrox_clean : NormLe
        (sumList (((List.range φ).filter (fun t => jVal m φ e t d % q != 0)).map
          (fun t => char6Term hq hk1_ge e ζ_φ ζ_m k1 k2 k3 k4 k5 k6 (t, d))) -
         sumList (goodI0.map termI0))
        (RatQ.ofNat φ / RatQ.ofNat B) := by
      apply QC.normLe_mono happrox
      rw [ratQ_mul_div, ← RatQ.ofNat_mul]
      apply ratQ_div_le_div_of_mul hLpos hB_pos
      have hL64 : 64 * M * M * M * H * B ≤ L := by
        have hM4 : M * M * M * B ≤ M ^ 8 := by
          have h1 : M * M * M * B ≤ M ^ 4 := by
            have e3 : M * M * M = M ^ 3 := by simp [Nat.pow_succ, Nat.mul_assoc]
            rw [e3]; calc M ^ 3 * B ≤ M ^ 3 * M := Nat.mul_le_mul_left _ hB_le_M
              _ = M ^ 4 := (Nat.pow_succ M 3).symm
          exact Nat.le_trans h1 (Nat.pow_le_pow_right hM_pos (by omega))
        have h3 : (M * M * M * B) * H ≤ M ^ 8 * H * H := by
          calc (M * M * M * B) * H ≤ M ^ 8 * H := Nat.mul_le_mul_right H hM4
            _ ≤ M ^ 8 * H * H := Nat.le_mul_of_pos_right _ hH
        rw [show 64 * M * M * M * H * B = 64 * ((M * M * M * B) * H) by ac_rfl]
        exact mul_le_L_of_le (by omega) h3 hL_big'
      calc φ * (64 * M * M * M * H) * B = φ * (64 * M * M * M * H * B) := by ac_rfl
        _ ≤ φ * L := Nat.mul_le_mul_left φ hL64
    -- Step 2: Define the quadratic polynomial `P'(i0) = A' * i0² + B' * i0 + C'` and prove primitivity mod `q`:
    let A' : Int := (K12' + k3') * (β : Int) * (β : Int)
    let B' : Int := 2 * K12' * (α : Int) * (β : Int)
    let C' : Int := K12' * (α : Int) * (α : Int)
    have hprim_P : ¬(((q : Int) ∣ A') ∧ ((q : Int) ∣ B') ∧ ((q : Int) ∣ C')) := by
      intro ⟨hA, _, hC⟩
      have hα_nd : ¬((q : Int) ∣ (α : Int)) := by
        intro hd; exact hα_c (Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hd))
      have hβ_nd : ¬((q : Int) ∣ (β : Int)) := by
        intro hd; exact hβ_c (Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hd))
      have hK12'_d : (q : Int) ∣ K12' := by
        rcases primeNat_int_dvd_mul hq.1 hC with h1 | h2
        · rcases primeNat_int_dvd_mul hq.1 h1 with h1a | h1b
          · exact h1a
          · exact absurd h1b hα_nd
        · exact absurd h2 hα_nd
      have hsum_d : (q : Int) ∣ K12' + k3' := by
        rcases primeNat_int_dvd_mul hq.1 hA with h1 | h2
        · rcases primeNat_int_dvd_mul hq.1 h1 with h1a | h1b
          · exact h1a
          · exact absurd h1b hβ_nd
        · exact absurd h2 hβ_nd
      have hk3'_d : (q : Int) ∣ k3' := by
        obtain ⟨u1, hu1⟩ := hK12'_d
        obtain ⟨u2, hu2⟩ := hsum_d
        exact ⟨u2 - u1, by rw [Int.mul_sub]; omega⟩
      exact hprim_K ⟨hK12'_d, hk3'_d⟩
    -- Split `goodI0` into `badI0` (`q^s ∣ P'(i0)`) and `okI0` (`q^s ∤ P'(i0)`):
    let isBadI0 : Nat → Bool := fun i0 =>
      ((A' * (i0 : Int) * (i0 : Int) + B' * (i0 : Int) + C') % ((q ^ s : Nat) : Int)) == 0
    let badI0 := goodI0.filter isBadI0
    let okI0 := goodI0.filter (fun i0 => !isBadI0 i0)
    have hsplit := sumList_filter_split goodI0 isBadI0 termI0
    -- Step 2a: Bound `badI0` via `quad_root_lift_count` (`≤ 4 * φ / B`):
    have hbadI0_len : badI0.length ≤ 2 * q ^ (s / 2) * q ^ (r - s) := by
      have hsub : badI0.length ≤ ((List.range (q ^ r)).filter isBadI0).length := by
        apply nodup_len_le_of_inj (f := id) (list_nodup_filter _ (list_nodup_filter _ List.nodup_range))
          (fun _ _ _ _ h => h)
        intro i0 hi0
        rw [List.mem_filter] at hi0 ⊢
        exact ⟨(List.mem_filter.mp hi0.1).1, hi0.2⟩
      exact Nat.le_trans hsub (quad_root_lift_count hq.1 hq5 (by omega : 1 ≤ s) (by omega : s ≤ r) A' B' C' hprim_P)
    have hbadI0_bound : NormLe (sumList (badI0.map termI0)) (RatQ.ofNat (4 * φ) / RatQ.ofNat B) := by
      have hsum_b := QC.normLe_sumList_const badI0 termI0 (RatQ.ofNat Ny) (RatQ.ofNat_nonneg Ny) (by
        intro i0 _
        dsimp only [termI0]
        have hph : normSq (phase6 i0) = 1 := by
          simp only [phase6]; rw [QC.normSq_mul, QC.normSq_zpow_one hζφ_ns, QC.normSq_zpow_one hζm_ns, RatQ.mul_one]
        have hy := QC.normLe_sumList_const (List.range Ny)
          (fun y : Nat => zpow ζ_Ny (c1Of i0 * (y : Int) + c2Of i0 * (tri y : Int))) 1 (RatQ.ofNat_nonneg 1) (fun y _ =>
          QC.normLe_of_normSq_one (QC.normSq_zpow_one hζNy_ns _))
        rw [List.length_range, RatQ.mul_one] at hy
        have hm := QC.normLe_mul (QC.normLe_of_normSq_one hph) hy
        rwa [RatQ.one_mul] at hm)
      apply QC.normLe_mono hsum_b
      rw [← RatQ.ofNat_mul, ← ratQ_div_one (RatQ.ofNat (badI0.length * Ny)), ← RatQ.ofNat_one]
      apply ratQ_div_le_div_of_mul (by omega : 0 < 1) hB_pos
      rw [Nat.mul_one]
      have hbadB_le : badI0.length * B ≤ 4 * φ_r := by
        have hexp : s / 2 + (r - s) + k / 24 ≤ r := by omega
        have hqr_le_2φr : q ^ r ≤ 2 * φ_r := by
          have hqr : q ^ r = q * q ^ (r - 1) := by
            have : r = (r - 1) + 1 := by omega
            calc q ^ r = q ^ ((r - 1) + 1) := congrArg (q ^ ·) this
              _ = q ^ (r - 1) * q := Nat.pow_succ q (r - 1)
              _ = q * q ^ (r - 1) := Nat.mul_comm _ _
          rw [hqr]; simp only [φ_r]
          have : q ≤ 2 * (q - 1) := by omega
          calc q * q ^ (r - 1) ≤ (2 * (q - 1)) * q ^ (r - 1) := Nat.mul_le_mul_right _ this
            _ = 2 * ((q - 1) * q ^ (r - 1)) := by ac_rfl
        calc badI0.length * B
            ≤ (2 * q ^ (s / 2) * q ^ (r - s)) * q ^ (k / 24) := Nat.mul_le_mul_right B hbadI0_len
          _ = 2 * (q ^ (s / 2) * q ^ (r - s) * q ^ (k / 24)) := by ac_rfl
          _ = 2 * q ^ (s / 2 + (r - s) + k / 24) := by rw [← Nat.pow_add, ← Nat.pow_add]
          _ ≤ 2 * q ^ r := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hexp)
          _ ≤ 2 * (2 * φ_r) := Nat.mul_le_mul_left 2 hqr_le_2φr
          _ = 4 * φ_r := by omega
      calc badI0.length * Ny * B = (badI0.length * B) * Ny := by ac_rfl
        _ ≤ (4 * φ_r) * Ny := Nat.mul_le_mul_right Ny hbadB_le
        _ = 4 * (φ_r * Ny) := by ac_rfl
        _ = 4 * φ := by rw [hφ_fac]
    -- Step 2b: Bound `okI0` via `weyl_quad_sum_bound` + `weyl_cs_outer` (`≤ φ / B`):
    have hokI0_bound : NormLe (sumList (okI0.map termI0)) (RatQ.ofNat φ / RatQ.ofNat B) := by
      let t_exp := r + v + s
      have ht_pos : 1 ≤ t_exp := by omega
      have ht_le : t_exp ≤ k - r := by omega
      let D_bad := q ^ (t_exp - 1)
      have hD_bad_le : 2 * D_bad * B * B ≤ Ny := by
        have hexp : t_exp - 1 + k / 24 + k / 24 + 1 ≤ k - r := by omega
        have h5 : 2 * q ^ (t_exp - 1 + k / 24 + k / 24) ≤ q ^ (t_exp - 1 + k / 24 + k / 24 + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm _ q]; exact Nat.mul_le_mul_right _ (by omega)
        calc 2 * D_bad * B * B
            = 2 * (q ^ (t_exp - 1) * q ^ (k / 24) * q ^ (k / 24)) := by simp only [D_bad, B]; ac_rfl
          _ = 2 * q ^ (t_exp - 1 + k / 24 + k / 24) := by rw [← Nat.pow_add, ← Nat.pow_add]
          _ ≤ q ^ (t_exp - 1 + k / 24 + k / 24 + 1) := h5
          _ ≤ q ^ (k - r) := Nat.pow_le_pow_right (by omega) hexp
      have hper_ok : ∀ i0 ∈ okI0, normSq (termI0 i0) ≤ RatQ.ofNat (Ny * Ny) / RatQ.ofNat (B * B) := by
        intro i0 hi0
        have hi0_good : i0 ∈ goodI0 := (List.mem_filter.mp hi0).1
        have hi0_f := List.mem_filter.mp hi0_good
        have hi0_c : i0 % q ≠ 0 := by have := ((Bool.and_eq_true _ _).mp hi0_f.2).1; simpa using this
        have hj0_c : j0Of i0 % q ≠ 0 := by
          have h1 : (α + β * i0) % q ≠ 0 := by have := ((Bool.and_eq_true _ _).mp hi0_f.2).2; simpa using this
          simp only [j0Of]; rwa [Nat.mod_mod_of_dvd _ hq_dvd_m]
        have hnd_P : ¬(((q ^ s : Nat) : Int) ∣ A' * (i0 : Int) * (i0 : Int) + B' * (i0 : Int) + C') := by
          have hb := (List.mem_filter.mp hi0).2
          simp only [isBadI0, Bool.not_eq_true', beq_eq_false_iff_ne] at hb
          intro hd; exact hb (Int.emod_eq_zero_of_dvd hd)
        -- Key algebraic congruence: `Ny ∣ c2Of i0 * W + q^(r+v) * P'(i0)`:
        let j0 := j0Of i0
        let W : Int := (uStep q k : Int) * (i0 : Int) * (i0 : Int) * (j0 : Int) * (j0 : Int)
        have hcongr_c2 : ((Ny : Int) ∣ c2Of i0 * W +
            ((q ^ (r + v) : Nat) : Int) * (A' * (i0 : Int) * (i0 : Int) + B' * (i0 : Int) + C')) := by
          have hqi := Int.dvd_of_emod_eq_zero (quadCoeff_mul_congr (b_step := 1) hq hk4_ge hi0_c)
          have hqj := Int.dvd_of_emod_eq_zero (quadCoeff_mul_congr (b_step := β) hq hk4_ge hj0_c)
          obtain ⟨ui, hui⟩ := hqi
          obtain ⟨uj, huj⟩ := hqj
          have hj0_sub : ((Ny : Int) ∣ (j0 : Int) - ((α : Int) + (β : Int) * (i0 : Int))) := by
            have hdm := Nat.div_add_mod (α + β * i0) m
            obtain ⟨um, hum⟩ := hNy_dvd_m
            refine ⟨-((um : Int) * (((α + β * i0) / m : Nat) : Int)), ?_⟩
            have hc := congrArg (fun n : Nat => (n : Int)) hdm
            simp only [Int.natCast_add, Int.natCast_mul] at hc
            have hm_i : (m : Int) = (Ny : Int) * (um : Int) := by rw [hum, Int.natCast_mul]
            rw [hm_i] at hc
            simp only [j0, j0Of]; rw [Int.mul_neg, ← Int.mul_assoc]; omega
          obtain ⟨u_j0, hu_j0⟩ := hj0_sub
          have hj0_sq : (j0 : Int) * (j0 : Int) =
              ((α : Int) + (β : Int) * (i0 : Int)) * ((α : Int) + (β : Int) * (i0 : Int)) +
              (Ny : Int) * (u_j0 * ((j0 : Int) + ((α : Int) + (β : Int) * (i0 : Int)))) := by
            have hdiff : ∀ x y : Int, x * x - y * y = (x - y) * (x + y) := fun x y => by
              rw [Int.sub_mul, Int.mul_add x, Int.mul_add y, Int.mul_comm y x]; omega
            have hd := hdiff (j0 : Int) ((α : Int) + (β : Int) * (i0 : Int))
            rw [hu_j0, Int.mul_assoc] at hd; omega
          -- Expand `c2Of i0 * W`:
          have h1 : (quadCoeff q k i0 1 : Int) * (uStep q k : Int) * (i0 : Int) * (i0 : Int) =
              (Ny : Int) * ui - ((q ^ r : Nat) : Int) := by
            dsimp only [Ny, r] at hui ⊢
            simp only [Int.natCast_one, Int.mul_one] at hui; omega
          have h2 : (quadCoeff q k j0 β : Int) * (uStep q k : Int) * (j0 : Int) * (j0 : Int) =
              (Ny : Int) * uj - ((q ^ r : Nat) : Int) * (β : Int) * (β : Int) := by
            dsimp only [Ny, r, j0] at huj ⊢; omega
          have hW_expand : c2Of i0 * W =
              (Ny : Int) * (K12 * ui * (j0 : Int) * (j0 : Int) + k3 * uj * (i0 : Int) * (i0 : Int)) -
              ((q ^ r : Nat) : Int) * (K12 * ((j0 : Int) * (j0 : Int)) + k3 * (β : Int) * (β : Int) * ((i0 : Int) * (i0 : Int))) := by
            simp only [c2Of, W]
            rw [Int.add_mul]
            have ha : K12 * (quadCoeff q k i0 1 : Int) * ((uStep q k : Int) * (i0 : Int) * (i0 : Int) * (j0 : Int) * (j0 : Int)) =
                K12 * ((quadCoeff q k i0 1 : Int) * (uStep q k : Int) * (i0 : Int) * (i0 : Int)) * ((j0 : Int) * (j0 : Int)) := by ac_rfl
            have hb : k3 * (quadCoeff q k j0 β : Int) * ((uStep q k : Int) * (i0 : Int) * (i0 : Int) * (j0 : Int) * (j0 : Int)) =
                k3 * ((quadCoeff q k j0 β : Int) * (uStep q k : Int) * (j0 : Int) * (j0 : Int)) * ((i0 : Int) * (i0 : Int)) := by ac_rfl
            rw [ha, hb, h1, h2, Int.mul_sub K12, Int.mul_sub k3, Int.sub_mul, Int.sub_mul, Int.mul_add (Ny : Int), Int.mul_add ((q ^ r : Nat) : Int)]
            have c1 : K12 * ((Ny : Int) * ui) * ((j0 : Int) * (j0 : Int)) = (Ny : Int) * (K12 * ui * (j0 : Int) * (j0 : Int)) := by ac_rfl
            have c2 : k3 * ((Ny : Int) * uj) * ((i0 : Int) * (i0 : Int)) = (Ny : Int) * (k3 * uj * (i0 : Int) * (i0 : Int)) := by ac_rfl
            have c3 : K12 * ((q ^ r : Nat) : Int) * ((j0 : Int) * (j0 : Int)) = ((q ^ r : Nat) : Int) * (K12 * ((j0 : Int) * (j0 : Int))) := by ac_rfl
            have c4 : k3 * (((q ^ r : Nat) : Int) * (β : Int) * (β : Int)) * ((i0 : Int) * (i0 : Int)) =
                ((q ^ r : Nat) : Int) * (k3 * (β : Int) * (β : Int) * ((i0 : Int) * (i0 : Int))) := by ac_rfl
            rw [c1, c2, c3, c4]; omega
          have hpoly_eq : K12 * (((α : Int) + (β : Int) * (i0 : Int)) * ((α : Int) + (β : Int) * (i0 : Int))) +
              k3 * (β : Int) * (β : Int) * ((i0 : Int) * (i0 : Int)) =
              ((q ^ v : Nat) : Int) * (A' * (i0 : Int) * (i0 : Int) + B' * (i0 : Int) + C') := by
            rw [hK12_eq, hk3_eq]
            simp only [A', B', C']
            have hsq : ((α : Int) + (β : Int) * (i0 : Int)) * ((α : Int) + (β : Int) * (i0 : Int)) =
                (β : Int) * (β : Int) * ((i0 : Int) * (i0 : Int)) +
                2 * (α : Int) * (β : Int) * (i0 : Int) + (α : Int) * (α : Int) := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add]
              have e1 : (β : Int) * (i0 : Int) * (α : Int) = (α : Int) * (β : Int) * (i0 : Int) := by ac_rfl
              have e2 : (α : Int) * ((β : Int) * (i0 : Int)) = (α : Int) * (β : Int) * (i0 : Int) := by ac_rfl
              have e3 : (β : Int) * (i0 : Int) * ((β : Int) * (i0 : Int)) = (β : Int) * (β : Int) * ((i0 : Int) * (i0 : Int)) := by ac_rfl
              have e4 : 2 * (α : Int) * (β : Int) * (i0 : Int) =
                  (α : Int) * (β : Int) * (i0 : Int) + (α : Int) * (β : Int) * (i0 : Int) := by
                rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
              rw [e1, e2, e3, e4]; omega
            rw [hsq, Int.mul_add (((q ^ v : Nat) : Int) * K12'), Int.mul_add (((q ^ v : Nat) : Int) * K12'),
                Int.mul_add ((q ^ v : Nat) : Int), Int.mul_add ((q ^ v : Nat) : Int),
                Int.add_mul K12' k3', Int.add_mul (K12' * (β : Int)), Int.add_mul (K12' * (β : Int) * (β : Int)),
                Int.add_mul (K12' * (β : Int) * (β : Int) * (i0 : Int)),
                Int.mul_add ((q ^ v : Nat) : Int)]
            have f1 : ((q ^ v : Nat) : Int) * K12' * ((β : Int) * (β : Int) * ((i0 : Int) * (i0 : Int))) =
                ((q ^ v : Nat) : Int) * (K12' * (β : Int) * (β : Int) * (i0 : Int) * (i0 : Int)) := by ac_rfl
            have f2 : ((q ^ v : Nat) : Int) * k3' * (β : Int) * (β : Int) * ((i0 : Int) * (i0 : Int)) =
                ((q ^ v : Nat) : Int) * (k3' * (β : Int) * (β : Int) * (i0 : Int) * (i0 : Int)) := by ac_rfl
            have f3 : ((q ^ v : Nat) : Int) * K12' * (2 * (α : Int) * (β : Int) * (i0 : Int)) =
                ((q ^ v : Nat) : Int) * (2 * K12' * (α : Int) * (β : Int) * (i0 : Int)) := by ac_rfl
            have f4 : ((q ^ v : Nat) : Int) * K12' * ((α : Int) * (α : Int)) =
                ((q ^ v : Nat) : Int) * (K12' * (α : Int) * (α : Int)) := by ac_rfl
            rw [f1, f2, f3, f4]; omega
          have hqrv : ((q ^ (r + v) : Nat) : Int) = ((q ^ r : Nat) : Int) * ((q ^ v : Nat) : Int) := by
            rw [Nat.pow_add, Int.natCast_mul]
          refine ⟨K12 * ui * (j0 : Int) * (j0 : Int) + k3 * uj * (i0 : Int) * (i0 : Int) -
              ((q ^ r : Nat) : Int) * (K12 * (u_j0 * ((j0 : Int) + ((α : Int) + (β : Int) * (i0 : Int))))), ?_⟩
          rw [hW_expand, hj0_sq, Int.mul_add K12, Int.add_right_comm, hpoly_eq,
              Int.mul_add ((q ^ r : Nat) : Int), ← Int.mul_assoc ((q ^ r : Nat) : Int) ((q ^ v : Nat) : Int),
              ← hqrv, Int.mul_sub (Ny : Int)]
          have f5 : ((q ^ r : Nat) : Int) * (K12 * ((Ny : Int) * (u_j0 * ((j0 : Int) + ((α : Int) + (β : Int) * (i0 : Int)))))) =
              (Ny : Int) * (((q ^ r : Nat) : Int) * (K12 * (u_j0 * ((j0 : Int) + ((α : Int) + (β : Int) * (i0 : Int)))))) := by ac_rfl
          rw [f5]; omega
        -- Deduce `¬(q^(r + v + s) ∣ c2Of i0)`:
        have hnd_c2 : ¬(((q ^ t_exp : Nat) : Int) ∣ c2Of i0) := by
          intro hd_c2
          apply hnd_P
          obtain ⟨uc, huc⟩ := hd_c2
          obtain ⟨un, hun⟩ := hcongr_c2
          obtain ⟨uq, huq⟩ := pow_dvd_pow_of_le q ht_le
          have hNy_t : (Ny : Int) = ((q ^ t_exp : Nat) : Int) * (uq : Int) := by
            simp only [Ny]; rw [huq, Int.natCast_mul]
          rw [hNy_t, huc] at hun
          have hqt_split : ((q ^ t_exp : Nat) : Int) = ((q ^ (r + v) : Nat) : Int) * ((q ^ s : Nat) : Int) := by
            simp only [t_exp]; rw [Nat.pow_add, Int.natCast_mul]
          have hmul_eq : ((q ^ (r + v) : Nat) : Int) * (A' * (i0 : Int) * (i0 : Int) + B' * (i0 : Int) + C') =
              ((q ^ (r + v) : Nat) : Int) * (((q ^ s : Nat) : Int) * ((uq : Int) * un - uc * W)) := by
            rw [← Int.mul_assoc ((q ^ (r + v) : Nat) : Int) ((q ^ s : Nat) : Int), ← hqt_split,
                Int.mul_sub ((q ^ t_exp : Nat) : Int), ← Int.mul_assoc ((q ^ t_exp : Nat) : Int) (uq : Int),
                ← Int.mul_assoc ((q ^ t_exp : Nat) : Int) uc]
            omega
          have hqrv_ne : ((q ^ (r + v) : Nat) : Int) ≠ 0 := by
            have := Nat.pow_pos (a := q) (n := r + v) (by omega); omega
          exact ⟨(uq : Int) * un - uc * W, Int.eq_of_mul_eq_mul_left hqrv_ne hmul_eq⟩
        -- Apply `mul_mod_zero_count_le` + `weyl_quad_sum_bound`:
        have hD_cnt := mul_mod_zero_count_le hq.1 ht_pos ht_le (c2Of i0) hnd_c2
        have hc1_le : (c1Of i0).natAbs ≤ 6 * M * H := by
          change (K12 * (linCoeff q k i0 1 : Int) + k3 * (linCoeff q k j0 β : Int) + k4 + k5 * (lam : Int) + k6 * (β : Int)).natAbs ≤ 6 * M * H
          have hl1 : linCoeff q k i0 1 < Ny := Nat.mod_lt _ hNy_pos
          have hl2 : linCoeff q k j0 β < Ny := Nat.mod_lt _ hNy_pos
          have hlam_lt : lam < m := Nat.mod_lt _ hm_pos
          have hK12_le : K12.natAbs ≤ 2 * H := by have := Int.natAbs_add_le k1 k2; omega
          have h1 := Int.natAbs_add_le (K12 * (linCoeff q k i0 1 : Int) + k3 * (linCoeff q k j0 β : Int) + k4 + k5 * (lam : Int)) (k6 * (β : Int))
          have h2 := Int.natAbs_add_le (K12 * (linCoeff q k i0 1 : Int) + k3 * (linCoeff q k j0 β : Int) + k4) (k5 * (lam : Int))
          have h3 := Int.natAbs_add_le (K12 * (linCoeff q k i0 1 : Int) + k3 * (linCoeff q k j0 β : Int)) k4
          have h4 := Int.natAbs_add_le (K12 * (linCoeff q k i0 1 : Int)) (k3 * (linCoeff q k j0 β : Int))
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1 h2 h3 h4
          have a1 : K12.natAbs * linCoeff q k i0 1 ≤ 2 * (M * H) := by
            calc K12.natAbs * linCoeff q k i0 1 ≤ (2 * H) * M := Nat.mul_le_mul hK12_le (by omega)
              _ = 2 * (M * H) := by ac_rfl
          have a2 : k3.natAbs * linCoeff q k j0 β ≤ M * H := by
            calc k3.natAbs * linCoeff q k j0 β ≤ H * M := Nat.mul_le_mul (by omega) (by omega)
              _ = M * H := Nat.mul_comm H M
          have a3 : k4.natAbs ≤ M * H := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left H hM_pos)
          have a4 : k5.natAbs * lam ≤ M * H := by
            calc k5.natAbs * lam ≤ H * M := Nat.mul_le_mul (by omega) (by omega)
              _ = M * H := Nat.mul_comm H M
          have a5 : k6.natAbs * β ≤ M * H := by
            calc k6.natAbs * β ≤ H * M := Nat.mul_le_mul (by omega) (by omega)
              _ = M * H := Nat.mul_comm H M
          have e6 : 6 * M * H = 6 * (M * H) := by ac_rfl
          omega
        have hc2_le : (c2Of i0).natAbs ≤ 3 * M * H := by
          change (K12 * (quadCoeff q k i0 1 : Int) + k3 * (quadCoeff q k j0 β : Int)).natAbs ≤ 3 * M * H
          have hq1 : quadCoeff q k i0 1 < Ny := Nat.mod_lt _ hNy_pos
          have hq2 : quadCoeff q k j0 β < Ny := Nat.mod_lt _ hNy_pos
          have hK12_le : K12.natAbs ≤ 2 * H := by have := Int.natAbs_add_le k1 k2; omega
          have h1 := Int.natAbs_add_le (K12 * (quadCoeff q k i0 1 : Int)) (k3 * (quadCoeff q k j0 β : Int))
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
          have a1 : K12.natAbs * quadCoeff q k i0 1 ≤ 2 * (M * H) := by
            calc K12.natAbs * quadCoeff q k i0 1 ≤ (2 * H) * M := Nat.mul_le_mul hK12_le (by omega)
              _ = 2 * (M * H) := by ac_rfl
          have a2 : k3.natAbs * quadCoeff q k j0 β ≤ M * H := by
            calc k3.natAbs * quadCoeff q k j0 β ≤ H * M := Nat.mul_le_mul (by omega) (by omega)
              _ = M * H := Nat.mul_comm H M
          have e3 : 3 * M * H = 3 * (M * H) := by ac_rfl
          omega
        have hL_w : 512 * M * M * M * ((c2Of i0).natAbs * Ny + 1) ≤ L := by
          have h1 : (c2Of i0).natAbs * Ny + 1 ≤ 4 * M * M * H := by
            have ha : (c2Of i0).natAbs * Ny ≤ 3 * (M * M * H) := by
              calc (c2Of i0).natAbs * Ny ≤ (3 * M * H) * M := Nat.mul_le_mul hc2_le hNy_le_M
                _ = 3 * (M * M * H) := by ac_rfl
            have hb : 1 ≤ M * M * H := Nat.mul_pos (Nat.mul_pos hM_pos hM_pos) hH
            have e4 : 4 * M * M * H = 4 * (M * M * H) := by ac_rfl
            omega
          have h2 : 512 * M * M * M * ((c2Of i0).natAbs * Ny + 1) ≤ 2048 * M ^ 5 * H := by
            calc 512 * M * M * M * ((c2Of i0).natAbs * Ny + 1)
                ≤ 512 * M * M * M * (4 * M * M * H) := Nat.mul_le_mul_left _ h1
              _ = (512 * 4) * (M * M * M * M * M) * H := by ac_rfl
              _ = 2048 * M ^ 5 * H := by rw [show 512 * 4 = 2048 from rfl]; congr 2; simp [Nat.pow_succ, Nat.mul_assoc]
          have h3 : 2048 * M ^ 5 * H ≤ 1000 * M ^ 8 * H * H := by
            have hM3 : 2048 ≤ 1000 * M ^ 3 := by
              have : 1000 ≤ M ^ 3 := Nat.le_trans hM_ge (by
                have : M ^ 1 ≤ M ^ 3 := Nat.pow_le_pow_right hM_pos (by omega); rwa [Nat.pow_one] at this)
              omega
            have e8 : M ^ 8 = M ^ 3 * M ^ 5 := by rw [← Nat.pow_add]
            calc 2048 * M ^ 5 * H ≤ (1000 * M ^ 3) * M ^ 5 * H := Nat.mul_le_mul_right H (Nat.mul_le_mul_right _ hM3)
              _ = 1000 * M ^ 8 * H := by rw [e8]; ac_rfl
              _ ≤ 1000 * M ^ 8 * H * H := Nat.le_mul_of_pos_right _ hH
          omega
        have hw := weyl_quad_sum_bound hNy_pos hNy_odd (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
          hM_Ny hLpos hns hM_err hchord (c1Of i0) (c2Of i0) D_bad hD_cnt hL_w
        dsimp only at hw
        have hph : normSq (phase6 i0) = 1 := by
          simp only [phase6]; rw [QC.normSq_mul, QC.normSq_zpow_one hζφ_ns, QC.normSq_zpow_one hζm_ns, RatQ.mul_one]
        have hterm_sq : normSq (termI0 i0) = normSq (sumList ((List.range Ny).map
            (fun y : Nat => zpow ζ_Ny (c1Of i0 * (y : Int) + c2Of i0 * (tri y : Int))))) := by
          simp only [termI0]; rw [QC.normSq_mul, hph, RatQ.one_mul]
        rw [hterm_sq]
        apply RatQ.le_trans hw
        -- Bound each of the 2 Weyl terms by `(Ny * Ny) / (2 * B * B)`:
        have hhalf_add : RatQ.ofNat (Ny * Ny) / RatQ.ofNat (2 * B * B) +
            RatQ.ofNat (Ny * Ny) / RatQ.ofNat (2 * B * B) =
            RatQ.ofNat (Ny * Ny) / RatQ.ofNat (B * B) := by
          rw [← RatQ.add_div, ← RatQ.ofNat_add]
          apply ratQ_div_eq_div_of_mul (Nat.mul_pos (Nat.mul_pos (by omega) hB_pos) hB_pos) (Nat.mul_pos hB_pos hB_pos)
          have e1 : (Ny * Ny + Ny * Ny) * (B * B) = Ny * Ny * (2 * B * B) := by
            rw [← Nat.two_mul]; ac_rfl
          exact e1
        rw [← hhalf_add]
        apply RatQ.add_le_add
        · rw [← ratQ_div_one (RatQ.ofNat (D_bad * Ny)), ← RatQ.ofNat_one]
          apply ratQ_div_le_div_of_mul (by omega : 0 < 1) (Nat.mul_pos (Nat.mul_pos (by omega) hB_pos) hB_pos)
          rw [Nat.mul_one]
          calc D_bad * Ny * (2 * B * B) = (2 * D_bad * B * B) * Ny := by ac_rfl
            _ ≤ Ny * Ny := Nat.mul_le_mul_right Ny hD_bad_le
        · apply ratQ_div_le_div_of_mul hLpos (Nat.mul_pos (Nat.mul_pos (by omega) hB_pos) hB_pos)
          have hsum_c : (c1Of i0).natAbs + (c2Of i0).natAbs + 1 ≤ 10 * M * H := by
            have h1 : 1 ≤ M * H := Nat.mul_pos hM_pos hH
            have e6 : 6 * M * H = 6 * (M * H) := by ac_rfl
            have e3 : 3 * M * H = 3 * (M * H) := by ac_rfl
            have e10 : 10 * M * H = 10 * (M * H) := by ac_rfl
            omega
          have hL_err : 64 * M * M * M * ((c1Of i0).natAbs + (c2Of i0).natAbs + 1) * (2 * B * B) ≤ L := by
            have h1 : 64 * M * M * M * ((c1Of i0).natAbs + (c2Of i0).natAbs + 1) * (2 * B * B) ≤ 1280 * M ^ 6 * H := by
              calc 64 * M * M * M * ((c1Of i0).natAbs + (c2Of i0).natAbs + 1) * (2 * B * B)
                  ≤ 64 * M * M * M * (10 * M * H) * (2 * M * M) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left _ hsum_c) (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hB_le_M) hB_le_M)
                _ = (64 * 10 * 2) * (M * M * M * M * M * M) * H := by ac_rfl
                _ = 1280 * M ^ 6 * H := by rw [show 64 * 10 * 2 = 1280 from rfl]; congr 2; simp [Nat.pow_succ, Nat.mul_assoc]
            have h2 : 1280 * M ^ 6 * H ≤ 1000 * M ^ 8 * H * H := by
              have hM2 : 1280 ≤ 1000 * M ^ 2 := by
                have : 1000 ≤ M ^ 2 := Nat.le_trans hM_ge (by
                  have : M ^ 1 ≤ M ^ 2 := Nat.pow_le_pow_right hM_pos (by omega); rwa [Nat.pow_one] at this)
                omega
              have e8 : M ^ 8 = M ^ 2 * M ^ 6 := by rw [← Nat.pow_add]
              calc 1280 * M ^ 6 * H ≤ (1000 * M ^ 2) * M ^ 6 * H := Nat.mul_le_mul_right H (Nat.mul_le_mul_right _ hM2)
                _ = 1000 * M ^ 8 * H := by rw [e8]; ac_rfl
                _ ≤ 1000 * M ^ 8 * H * H := Nat.le_mul_of_pos_right _ hH
            omega
          calc 64 * M * M * M * ((c1Of i0).natAbs + (c2Of i0).natAbs + 1) * Ny * Ny * (2 * B * B)
              = (64 * M * M * M * ((c1Of i0).natAbs + (c2Of i0).natAbs + 1) * (2 * B * B)) * (Ny * Ny) := by ac_rfl
            _ ≤ L * (Ny * Ny) := Nat.mul_le_mul_right (Ny * Ny) hL_err
            _ = Ny * Ny * L := Nat.mul_comm L (Ny * Ny)
      have hok_len : okI0.length ≤ φ_r := Nat.le_trans (List.length_filter_le _ _) hgoodI0_le
      have hcs := weyl_cs_outer okI0 termI0 φ_r (RatQ.ofNat (Ny * Ny) / RatQ.ofNat (B * B))
        hok_len (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos (Nat.mul_pos hB_pos hB_pos))) hper_ok
      apply normLe_of_normSq_le (RatQ.div_nonneg (RatQ.ofNat_nonneg φ) (RatQ.ofNat_pos hB_pos))
      apply RatQ.le_trans hcs
      rw [ratQ_mul_div, ← RatQ.ofNat_mul,
          RatQ.div_mul_div (RatQ.ofNat φ) (RatQ.ofNat B) (RatQ.ofNat φ) (RatQ.ofNat B)
            (RatQ.ofNat_ne_zero hB_pos) (RatQ.ofNat_ne_zero hB_pos),
          ← RatQ.ofNat_mul, ← RatQ.ofNat_mul]
      have eφ2 : φ_r * φ_r * (Ny * Ny) = φ * φ := by rw [hφ_fac]; ac_rfl
      rw [eφ2]; exact RatQ.le_refl _
    -- Combine inner approx (`φ/B`) + `badI0` (`4φ/B`) + `okI0` (`φ/B`) = `6φ/B`:
    have happrox_bd : NormLe (sumList (goodI0.map termI0))
        (RatQ.ofNat (4 * φ) / RatQ.ofNat B + RatQ.ofNat φ / RatQ.ofNat B) := by
      rw [hsplit]; exact QC.normLe_add hbadI0_bound hokI0_bound
    have htot := normLe_of_approx happrox_clean happrox_bd
    apply QC.normLe_mono htot
    rw [← RatQ.add_div, ← RatQ.add_div, ← RatQ.ofNat_add, ← RatQ.ofNat_add]
    apply RatQ.div_le_div_of_pos _ (RatQ.ofNat_pos hB_pos)
    rw [RatQ.ofNat_le_iff]; omega
  -- Sum per-`d` bound over `d ∈ lambdaSet` (`length ≤ φ`):
  have hsum := QC.normLe_sumList_const (lambdaSet q φ e) _ (RatQ.ofNat (6 * φ) / RatQ.ofNat B)
    (RatQ.div_nonneg (RatQ.ofNat_nonneg _) (RatQ.ofNat_pos hB_pos)) hper_d
  apply QC.normLe_mono hsum
  rw [ratQ_mul_div, ← RatQ.ofNat_mul]
  apply RatQ.div_le_div_of_pos _ (RatQ.ofNat_pos hB_pos)
  rw [RatQ.ofNat_le_iff]
  calc (lambdaSet q φ e).length * (6 * φ) ≤ φ * (6 * φ) := Nat.mul_le_mul_right _ hlam_len
    _ = 6 * φ * φ := by ac_rfl

/-- **UNIFIED 6D CHARACTER-SUM POWER-SAVING BOUND (`char_sum_6d_bound`):**
    For EVERY qualifying prime `q`, EVERY `k ≥ 36`, `e ∈ {1, 2}`, EVERY `H ≥ 1` with
    `2 * H ≤ q^(k / 24)`, EVERY approximate `M`-th root of unity `ζ` (`L ≥ 1000 * M⁸ * H²`),
    and EVERY nonzero 6D frequency `(k1, …, k6) ∈ [-(H-1), H-1]⁶ \ {0}`:
      `NormLe (∑_{(t, d) ∈ validPairs q k e} char6Term(t, d)) (6 · φ² / q^(k / 24))`! -/
theorem char_sum_6d_bound {q k e H L : Nat} {ζ : QC}
    (hq : IsQualifyingPrime q) (hk : 36 ≤ k) (he : e = 1 ∨ e = 2)
    (hH : 1 ≤ H) (hH_small : 2 * H ≤ q ^ (k / 24))
    (hns : normSq ζ = 1)
    (hL_big : 1000 * ((q - 1) * q ^ k) ^ 8 * H * H ≤ L)
    (hM_err : NormLe (pow ζ ((q - 1) * q ^ k) - 1) (RatQ.ofNat (4 * ((q - 1) * q ^ k)) / RatQ.ofNat L))
    (hchord : ∀ a, 1 ≤ a → a < (q - 1) * q ^ k →
      (1 / RatQ.ofNat 16) * ((RatQ.ofNat (Nat.min a ((q - 1) * q ^ k - a)) / RatQ.ofNat ((q - 1) * q ^ k)) *
        (RatQ.ofNat (Nat.min a ((q - 1) * q ^ k - a)) / RatQ.ofNat ((q - 1) * q ^ k))) ≤ normSq (pow ζ a - 1))
    (k1 k2 k3 k4 k5 k6 : Int)
    (hne : k1 ≠ 0 ∨ k2 ≠ 0 ∨ k3 ≠ 0 ∨ k4 ≠ 0 ∨ k5 ≠ 0 ∨ k6 ≠ 0)
    (hk1 : k1.natAbs < H) (hk2 : k2.natAbs < H) (hk3 : k3.natAbs < H)
    (hk4 : k4.natAbs < H) (hk5 : k5.natAbs < H) (hk6 : k6.natAbs < H) :
    let φ := (q - 1) * q ^ (k - 1)
    let ζ_φ := pow ζ q
    let ζ_m := pow ζ (q - 1)
    NormLe
      (sumList ((validPairs q k e).map (char6Term hq (show 1 ≤ k by omega) e ζ_φ ζ_m k1 k2 k3 k4 k5 k6)))
      (RatQ.ofNat (6 * φ * φ) / RatQ.ofNat (q ^ (k / 24))) := by
  by_cases h12 : k1 + k2 = 0
  · by_cases h3 : k3 = 0
    · subst h3
      by_cases h456 : k4 = 0 ∧ k5 = 0 ∧ k6 = 0
      · obtain ⟨rfl, rfl, rfl⟩ := h456
        have hk2_ne : k2 ≠ 0 := by
          intro h0; subst h0
          have hk1_0 : k1 = 0 := by omega
          rcases hne with h | h | h | h | h | h <;> exact h (by omega)
        exact char_sum_6d_case1 hq hk he hH hH_small hns hL_big hM_err hchord k1 k2 h12 hk2_ne hk2
      · have hne456 : k4 ≠ 0 ∨ k5 ≠ 0 ∨ k6 ≠ 0 := by
          by_cases h4 : k4 = 0
          · by_cases h5 : k5 = 0
            · by_cases h6 : k6 = 0
              · exact absurd ⟨h4, h5, h6⟩ h456
              · exact Or.inr (Or.inr h6)
            · exact Or.inr (Or.inl h5)
          · exact Or.inl h4
        exact char_sum_6d_case2 hq hk he hH hH_small hns hL_big hM_err hchord k1 k2 k4 k5 k6 h12 hne456 hk1 hk2 hk4 hk5 hk6
    · exact char_sum_6d_case3 hq hk he hH hH_small hns hL_big hM_err hchord k1 k2 k3 k4 k5 k6 (Or.inr h3) hk1 hk2 hk3 hk4 hk5 hk6
  · exact char_sum_6d_case3 hq hk he hH hH_small hns hL_big hM_err hchord k1 k2 k3 k4 k5 k6 (Or.inl h12) hk1 hk2 hk3 hk4 hk5 hk6

end E34UncondSep
