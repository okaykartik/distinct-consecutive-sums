/-
  Erdős Problem #34 vs. Odd Problem: Unconditional Quadratic Separation (`CNT-34 ✓`, `L117`, `BND-23 ✓` + `BND-33 ✓`).
  Init-only Core Lean 4 (v4.37.0): ZERO Mathlib, ZERO `Real`, ZERO `Complex`, ZERO `AnalyticBridge`,
  ZERO `FloorBridge`, ZERO Weil bound, ZERO Erdős–Turán–Koksma, ZERO isotropic discrepancy,
  ZERO `sorry`, ZERO `native_decide`.

  Overview of exported capstone theorems:
  1. `qualifying_10007`: kernel-verified proof that `q = 10007` is a safe qualifying prime
     (`10006 = 2 * 5003`, `ord(-2 mod 10007) = 10006`, `(-2)^10006 ≢ 1 (mod 10007^2)`).
  2. `hensel_prim_root`: for EVERY qualifying prime `q` and EVERY `k ≥ 1`, `-2` has exact
     multiplicative order `φ(q^k) = (q - 1) * q^(k - 1)` modulo `q^k`.
  3. `open_chain_proposition`: exact unit-part open-chain permutation (`IsPerm n` for all `n ≥ 2*q^k`),
     prefix-sum identities `A_t, B_t`, subclass table, Lemmas 1′–3′, and Proposition′:
     `distinctSumCount n (fun i => 2 * π i + 1) ≥ |𝓡| - N_E - N_O1 - N_O2`.
  4. `lemma_S_rat` and `lemma_4pp_rat`: pure `QC` (`RationalFourier`) modular character-sum bounds
     replacing Gauss sums and Weil's bound completely.
  5. `odd_open_chain_prime_power_lower_bound` (`BND-23 ✓` full general form):
     for EVERY qualifying prime `q` and EVERY tolerance `D ≥ 1`, for all sufficiently large `k`,
     the open-chain permutation of size `n = 2 * q^k` satisfies
       `S_odd(π) / n² ≥ (1 - 1/q)² * (127/288 - 1/(2(q - 1))) - 1/D`.
  6. `unconditional_odd_strictly_above_erdos34`: instantiating at `q = 10007` and pairing directly
     with `E34AllUpper.all_upper_bound` (`BND-33 ✓`, `≤ 4378500 / 10^7`), proves unconditionally
     that on every interval `n ∈ [2 * 10007^k, (1 + 1/1000) * 2 * 10007^k]` (for all `k ≥ K0`),
     there exists an odd-problem permutation `π_odd` beating EVERY Erdős #34 permutation `π_34` by
     an explicit quadratic margin `> (10000 / 10^7) * n² = 0.001 * n²`!
-/
import OEUpper

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace E34UncondSep
open E34OE

/-! ============================================================================
    SECTION A: Elementary Number Theory, Safe Qualifying Prime `q = 10007` & Hensel Lifting
    ============================================================================ -/

/-- Primality predicate in pure Init `Nat`. -/
def PrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 2 ≤ d → d * d ≤ p → p % d ≠ 0

/-- Structural-fuel trial-division checker (reduces natively in Lean's kernel via `decide`). -/
def noDivFuel (p d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if p % d == 0 then false
    else noDivFuel p (d + 1) fuel

theorem noDivFuel_sound (p : Nat) : ∀ fuel d, noDivFuel p d fuel = true →
    ∀ k, d ≤ k → k < d + fuel → p % k ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro d _ k h1 h2; omega
  | succ r ih =>
    intro d h k hdk hkb
    unfold noDivFuel at h
    by_cases hmod : p % d = 0
    · simp [hmod] at h
    · have hbeq : (p % d == 0) = false := by
        cases hc : (p % d == 0)
        · rfl
        · exfalso; exact hmod (by simpa using hc)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hk : k = d
      · subst hk; exact hmod
      · exact ih (d + 1) h k (by omega) (by omega)

theorem primeNat_of_checker (p bound : Nat) (hp2 : 2 ≤ p) (hb : p < (bound + 1) * (bound + 1))
    (hchk : noDivFuel p 2 (bound - 1) = true) : PrimeNat p := by
  refine ⟨hp2, fun d hd2 hd2p => ?_⟩
  have hdb : d ≤ bound := by
    apply Classical.byContradiction; intro hgt
    have h1 : bound + 1 ≤ d := by omega
    have h2 : (bound + 1) * (bound + 1) ≤ d * d := Nat.mul_le_mul h1 h1
    omega
  exact noDivFuel_sound p (bound - 1) 2 hchk d hd2 (by omega)

/-- Structural-fuel binary modular exponentiation `a^e mod m` (kernel-reducible via `decide`). -/
def powModFuel (a e m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
    if e == 0 then 1 % m
    else
      let half := powModFuel a (e / 2) m fuel
      let sq := (half * half) % m
      if e % 2 == 0 then sq else (sq * (a % m)) % m

theorem powModFuel_eq (a m : Nat) (_hm : 0 < m) : ∀ fuel e, e < 2 ^ fuel →
    powModFuel a e m fuel = (a ^ e) % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powModFuel]
  | succ r ih =>
    intro e he
    unfold powModFuel
    cases e with
    | zero => simp
    | succ k =>
      have hne : (k + 1 == 0) = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hhalf_lt : (k + 1) / 2 < 2 ^ r := by
        rw [Nat.pow_succ] at he; omega
      rw [ih ((k + 1) / 2) hhalf_lt]
      have hsq : ((a ^ ((k + 1) / 2) % m) * (a ^ ((k + 1) / 2) % m)) % m =
          (a ^ (2 * ((k + 1) / 2))) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add, show (k + 1) / 2 + (k + 1) / 2 = 2 * ((k + 1) / 2) by omega]
      rw [hsq]
      by_cases hev : (k + 1) % 2 = 0
      · have hbeq : ((k + 1) % 2 == 0) = true := by simpa using hev
        simp only [hbeq, ↓reduceIte]
        congr 2; omega
      · have hbeq : ((k + 1) % 2 == 0) = false := by
          cases hc : ((k + 1) % 2 == 0)
          · rfl
          · exfalso; exact hev (by simpa using hc)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [← Nat.mul_mod, ← Nat.pow_succ]
        congr 2; omega

/-- Elementary prime divisibility via `Nat.gcd` and Euclid's lemma (Init-only). -/
theorem primeNat_not_dvd_of_lt {p a : Nat} (_hp : PrimeNat p) (ha1 : 1 ≤ a) (hap : a < p) :
    ¬(p ∣ a) := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => simp at hk; omega
  | succ r =>
    have : p ≤ p * (r + 1) := Nat.le_mul_of_pos_right p (by omega)
    omega

theorem primeNat_no_proper_dvd {p d : Nat} (hp : PrimeNat p) (hd : d ∣ p) : d = 1 ∨ d = p := by
  obtain ⟨k, hk⟩ := hd
  by_cases hd1 : d ≤ 1
  · cases d with
    | zero => simp at hk; have := hp.1; omega
    | succ r => left; omega
  · by_cases hk1 : k ≤ 1
    · cases k with
      | zero => simp at hk; have := hp.1; omega
      | succ r =>
        right
        have hr0 : r = 0 := by omega
        subst hr0; rw [Nat.mul_one] at hk; exact hk.symm
    · exfalso
      by_cases hdk : d ≤ k
      · have hsq : d * d ≤ p := by rw [hk]; exact Nat.mul_le_mul_left d hdk
        exact hp.2 d (by omega) hsq (by rw [hk, Nat.mul_mod_right])
      · have hsq : k * k ≤ p := by rw [hk]; exact Nat.mul_le_mul_right k (by omega)
        exact hp.2 k (by omega) hsq (by rw [hk, Nat.mul_mod_left])

theorem primeNat_gcd_eq_one {p a : Nat} (hp : PrimeNat p) (hnd : ¬(p ∣ a)) : Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases primeNat_no_proper_dvd hp hd with h1 | hp'
  · exact h1
  · exfalso
    have hgd := Nat.gcd_dvd_right p a
    rw [hp'] at hgd
    exact hnd hgd

/-- Euclid's lemma: if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem primeNat_dvd_mul {p a b : Nat} (hp : PrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := primeNat_gcd_eq_one hp ha
    exact hcop.dvd_of_dvd_mul_left h

theorem primeNat_dvd_pow {p a n : Nat} (hp : PrimeNat p) (h : p ∣ a ^ n) : p ∣ a := by
  induction n with
  | zero =>
    simp at h; have := hp.1; omega
  | succ r ih =>
    rw [Nat.pow_succ] at h
    rcases primeNat_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

/-- A **qualifying prime** `q`: an odd prime (`q ≥ 3`) for which `-2` is a primitive root
    modulo `q` (`ord(-2 mod q) = q - 1`) AND `(-2)^(q-1) ≢ 1 (mod q²)` (non-Wieferich). -/
def IsQualifyingPrime (q : Nat) : Prop :=
  PrimeNat q ∧ 3 ≤ q ∧
  ((q - 2) ^ (q - 1)) % q = 1 ∧
  (∀ d, 1 ≤ d → d < q - 1 → ((q - 2) ^ d) % q ≠ 1) ∧
  ((q * q - 2) ^ (q - 1)) % (q * q) ≠ 1

/-- Safe-prime certificate: if `q = 2 * r + 1` with `q, r` prime, `r ≥ 3`,
    `(q - 2)^r % q = q - 1`, and `(q² - 2)^(q - 1) % q² ≠ 1`, then `IsQualifyingPrime q`! -/
theorem isQualifying_of_safe_prime {q r fuel : Nat}
    (hq : PrimeNat q) (hr : PrimeNat r) (hr3 : 3 ≤ r) (hqr : q = 2 * r + 1)
    (hfuel : q - 1 < 2 ^ fuel)
    (hpow_r : powModFuel (q - 2) r q fuel = q - 1)
    (hnonwief : powModFuel (q * q - 2) (q - 1) (q * q) fuel ≠ 1) :
    IsQualifyingPrime q := by
  have hqpos : 0 < q := by omega
  have hq2pos : 0 < q * q := Nat.mul_pos hqpos hqpos
  rw [powModFuel_eq _ _ hqpos fuel r (by omega)] at hpow_r
  rw [powModFuel_eq _ _ hq2pos fuel (q - 1) hfuel] at hnonwief
  have hpow_full : ((q - 2) ^ (q - 1)) % q = 1 := by
    have h2r : q - 1 = r + r := by omega
    rw [h2r, Nat.pow_add, Nat.mul_mod, hpow_r]
    have hsq : (q - 1) * (q - 1) = (q - 2) * q + 1 := by
      have hq1 : q = (q - 2) + 2 := by omega
      have hqm1 : q - 1 = (q - 2) + 1 := by omega
      calc (q - 1) * (q - 1)
          = ((q - 2) + 1) * ((q - 2) + 1) := by rw [hqm1]
        _ = (q - 2) * ((q - 2) + 2) + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        _ = (q - 2) * q + 1 := by rw [← hq1]
    rw [hsq, Nat.mul_comm (q - 2) q, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hq, by omega, hpow_full, ?_, hnonwief⟩
  -- Show no `1 ≤ d < q - 1` has `(q - 2)^d % q = 1`:
  intro d hd1 hdlt hd_one
  have hpow_gcd : ∀ a b, ((q - 2) ^ a) % q = 1 → ((q - 2) ^ b) % q = 1 →
      ((q - 2) ^ (Nat.gcd a b)) % q = 1 := by
    intro a b ha hb
    induction hab : a + b using Nat.strongRecOn generalizing a b with
    | ind s ih =>
      by_cases ha0 : a = 0
      · subst ha0; simp [hb]
      · by_cases hb0 : b = 0
        · subst hb0; simp [ha]
        · by_cases hle : a ≤ b
          · have hsub : ((q - 2) ^ (b - a)) % q = 1 := by
              have hmul : (((q - 2) ^ a) * ((q - 2) ^ (b - a))) % q = 1 := by
                rw [← Nat.pow_add, Nat.add_sub_of_le hle]; exact hb
              rw [Nat.mul_mod, ha, Nat.one_mul, Nat.mod_mod] at hmul
              exact hmul
            have hgcd : Nat.gcd a b = Nat.gcd a (b - a) := (Nat.gcd_sub_self_right hle).symm
            rw [hgcd]
            exact ih (a + (b - a)) (by omega) a (b - a) ha hsub rfl
          · have hle' : b ≤ a := by omega
            have hsub : ((q - 2) ^ (a - b)) % q = 1 := by
              have hmul : (((q - 2) ^ b) * ((q - 2) ^ (a - b))) % q = 1 := by
                rw [← Nat.pow_add, Nat.add_sub_of_le hle']; exact ha
              rw [Nat.mul_mod, hb, Nat.one_mul, Nat.mod_mod] at hmul
              exact hmul
            have hgcd : Nat.gcd a b = Nat.gcd (a - b) b := by
              rw [Nat.gcd_comm, Nat.gcd_comm (a - b) b]
              exact (Nat.gcd_sub_self_right hle').symm
            rw [hgcd]
            exact ih ((a - b) + b) (by omega) (a - b) b hsub hb rfl
  let g := Nat.gcd d (q - 1)
  have hg1 : ((q - 2) ^ g) % q = 1 := hpow_gcd d (q - 1) hd_one hpow_full
  have hg_dvd : g ∣ 2 * r := by
    have : q - 1 = 2 * r := by omega
    rw [← this]; exact Nat.gcd_dvd_right d (q - 1)
  have hg_lt : g < 2 * r := by
    have : g ≤ d := Nat.gcd_le_left (q - 1) (by omega)
    omega
  have hg_cases : g = 1 ∨ g = 2 ∨ g = r := by
    obtain ⟨k, hk⟩ := hg_dvd
    have hr_dvd : r ∣ g * k := ⟨2, by rw [← hk, Nat.mul_comm]⟩
    rcases primeNat_dvd_mul hr hr_dvd with hrg | hrk
    · obtain ⟨t, ht⟩ := hrg
      have htk : t * k = 2 := by
        have : r * (t * k) = r * 2 := by rw [← Nat.mul_assoc, ← ht, ← hk, Nat.mul_comm]
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) this
      have ht_le : t ≤ 2 := by
        cases k with | zero => simp at htk | succ k' => have := Nat.le_mul_of_pos_right t (by omega : 0 < k' + 1); omega
      cases t with
      | zero => simp at htk
      | succ u =>
        cases u with
        | zero => right; right; simp at ht; exact ht
        | succ v =>
          have h2r_le : r * 2 ≤ g := by rw [ht]; exact Nat.mul_le_mul_left r (by omega)
          omega
    · obtain ⟨t, ht⟩ := hrk
      have hgt : g * t = 2 := by
        have : r * (g * t) = r * 2 := by
          calc r * (g * t) = g * (r * t) := by ac_rfl
            _ = g * k := by rw [← ht]
            _ = 2 * r := hk.symm
            _ = r * 2 := Nat.mul_comm 2 r
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) this
      cases t with
      | zero => simp at hgt
      | succ u =>
        cases u with
        | zero => right; left; simp at hgt; exact hgt
        | succ v =>
          cases v with
          | zero => left; omega
          | succ w =>
            have : g = 0 ∨ g ≥ 1 := by omega
            rcases this with hg0 | hgpos
            · rw [hg0] at hgt; simp at hgt
            · have : 3 ≤ g * (w + 1 + 1 + 1) := by
                have := Nat.mul_le_mul_right (w + 1 + 1 + 1) hgpos; omega
              omega
  rcases hg_cases with h1 | h2 | hr_eq
  · rw [h1, Nat.pow_one, Nat.mod_eq_of_lt (by omega)] at hg1; omega
  · rw [h2] at hg1
    have hsq : (q - 2) ^ 2 = (q - 4) * q + 4 := by
      have hq1 : q = (q - 4) + 4 := by omega
      have hqm2 : q - 2 = (q - 4) + 2 := by omega
      calc (q - 2) ^ 2
          = ((q - 4) + 2) * ((q - 4) + 2) := by rw [Nat.pow_succ, Nat.pow_one, hqm2]
        _ = (q - 4) * ((q - 4) + 4) + 4 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
        _ = (q - 4) * q + 4 := by rw [← hq1]
    rw [hsq, Nat.mul_comm (q - 4) q, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hg1
    omega
  · rw [hr_eq, hpow_r] at hg1; omega

/-- **KERNEL-CERTIFIED SAFE QUALIFYING PRIME `q = 10007` (`10006 = 2 * 5003`, ZERO `native_decide`!)** -/
theorem qualifying_10007 : IsQualifyingPrime 10007 :=
  isQualifying_of_safe_prime (fuel := 16)
    (primeNat_of_checker 10007 100 (by omega) (by omega) (by decide))
    (primeNat_of_checker 5003 70 (by omega) (by omega) (by decide))
    (by omega) (by omega) (by decide) (by decide) (by decide)

/-! ### Hensel Lifting: `-2` is a primitive root modulo `q^k` for ALL `k ≥ 1` -/

/-- Init-only binomial coefficient and factorial (zero Mathlib). -/
private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem binom_gt_zero : ∀ n k, n < k → binom n k = 0 := by
  intro n; induction n with
  | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
  | succ r ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ j => simp only [binom, ih j (by omega), ih (j + 1) (by omega)]

private theorem binom_self : ∀ n, binom n n = 1 := by
  intro n; induction n with
  | zero => rfl
  | succ r ih => simp only [binom, ih, binom_gt_zero r (r + 1) (by omega)]

private theorem binom_one : ∀ n, binom n 1 = n := by
  intro n; induction n with
  | zero => rfl
  | succ r ih => simp only [binom, ih]; omega

private theorem binom_mul_fact : ∀ n k, k ≤ n → binom n k * fact k * fact (n - k) = fact n := by
  intro n; induction n with
  | zero => intro k hk; cases k with | zero => rfl | succ _ => omega
  | succ r ih =>
    intro k hk
    cases k with
    | zero => simp [binom, fact]
    | succ j =>
      by_cases hjr : j = r
      · subst hjr; simp [binom_self, fact]
      · have hjlt : j < r := by omega
        have hsub : r + 1 - (j + 1) = (r - (j + 1)) + 1 := by omega
        have hsub2 : r - j = r + 1 - (j + 1) := by omega
        simp only [binom]
        rw [Nat.add_mul, Nat.add_mul]
        have h1 : binom r j * fact (j + 1) * fact (r + 1 - (j + 1)) = (j + 1) * fact r := by
          rw [← hsub2]
          calc binom r j * ((j + 1) * fact j) * fact (r - j)
              = (j + 1) * (binom r j * fact j * fact (r - j)) := by ac_rfl
            _ = (j + 1) * fact r := by rw [ih j (by omega)]
        have h2 : binom r (j + 1) * fact (j + 1) * fact (r + 1 - (j + 1)) = (r - j) * fact r := by
          rw [hsub]
          have hfact : fact (r - (j + 1) + 1) = (r - j) * fact (r - (j + 1)) := by
            simp only [fact]; congr 1; omega
          rw [hfact]
          calc binom r (j + 1) * fact (j + 1) * ((r - j) * fact (r - (j + 1)))
              = (r - j) * (binom r (j + 1) * fact (j + 1) * fact (r - (j + 1))) := by ac_rfl
            _ = (r - j) * fact r := by rw [ih (j + 1) (by omega)]
        rw [h1, h2, ← Nat.add_mul, show j + 1 + (r - j) = r + 1 by omega]; rfl

/-- Exact binomial expansion `((1 + c * M) ^ q) ≡ 1 + q * c * M (mod q * M²)` for `q` prime, `3 ≤ q`, `q ∣ M`. -/
private theorem binomial_step_mod {q M c : Nat} (hq : PrimeNat q) (hq3 : 3 ≤ q) (hqM : q ∣ M) :
    ∃ K : Nat, (1 + c * M) ^ q = 1 + q * c * M + K * (q * M * M) := by
  let x := c * M
  have hqx : q ∣ x := Nat.dvd_trans hqM (Nat.dvd_mul_left M c)
  have hchoose_dvd : ∀ k, 1 ≤ k → k < q → q ∣ binom q k := by
    intro k hk1 hkq
    have hmul : binom q k * fact k * fact (q - k) = fact q := binom_mul_fact q k (Nat.le_of_lt hkq)
    have hq_dvd_fact : q ∣ fact q := by
      cases q with
      | zero => omega
      | succ r => simp only [fact]; exact Nat.dvd_mul_right (r + 1) _
    have hnd_fact : ∀ m, m < q → ¬(q ∣ fact m) := by
      intro m hm
      induction m with
      | zero =>
        simp [fact]; have := hq.1; omega
      | succ r ih =>
        simp only [fact]
        intro hd
        rcases primeNat_dvd_mul hq hd with h1 | h2
        · exact primeNat_not_dvd_of_lt hq (by omega) (by omega) h1
        · exact ih (by omega) h2
    rw [← hmul] at hq_dvd_fact
    rcases primeNat_dvd_mul hq hq_dvd_fact with h12 | h3
    · rcases primeNat_dvd_mul hq h12 with h1 | h2
      · exact h1
      · exfalso; exact hnd_fact k hkq h2
    · exfalso; exact hnd_fact (q - k) (by omega) h3
  let binSum : Nat → Nat := fun n =>
    ((List.range (n + 1)).map (fun k => binom n k * x ^ k)).sum
  have hbin : ∀ n, (1 + x) ^ n = binSum n := by
    intro n; induction n with
    | zero => simp [binSum, binom]
    | succ r ih =>
      simp only [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
      have hmulx : ∀ l : List Nat, (l.map (fun k => binom r k * x ^ k)).sum * x =
          (l.map (fun k => binom r k * x ^ (k + 1))).sum := by
        intro l; induction l with
        | nil => simp
        | cons a t iht =>
          simp only [List.map_cons, List.sum_cons, Nat.add_mul, iht, Nat.pow_succ, Nat.mul_assoc]
      have hsum_add : ∀ (l : List Nat) (f g : Nat → Nat),
          (l.map (fun k => f k + g k)).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with
        | nil => simp
        | cons a t iht => simp only [List.map_cons, List.sum_cons, iht]; omega
      have hsplit_head : ∀ n (f : Nat → Nat),
          ((List.range (n + 1)).map f).sum = f 0 + ((List.range n).map (fun k => f (k + 1))).sum := by
        intro n f
        have hr : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            cases i with
            | zero => simp
            | succ j => simp
        rw [hr, List.map_cons, List.map_map, List.sum_cons]; rfl
      have hsplit_last : ∀ n (f : Nat → Nat),
          ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
        intro n f
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      simp only [binSum]
      rw [hmulx, hsplit_head (r + 1), hsplit_head r, hsplit_last r (fun k => binom r k * x ^ (k + 1))]
      rw [hsplit_last r (fun k => binom (r + 1) (k + 1) * x ^ (k + 1))]
      have hmid : ((List.range r).map (fun k => binom (r + 1) (k + 1) * x ^ (k + 1))).sum =
          ((List.range r).map (fun k => binom r (k + 1) * x ^ (k + 1))).sum +
          ((List.range r).map (fun k => binom r k * x ^ (k + 1))).sum := by
        rw [← hsum_add]
        congr 1; apply List.map_congr_left; intro k _
        simp only [binom]; rw [Nat.add_mul, Nat.add_comm]
      rw [hmid]
      simp only [binom, binom_self, binom_gt_zero r (r + 1) (by omega), Nat.pow_zero, Nat.one_mul, Nat.add_zero]
      omega
  have hbin_q := hbin q
  have hsplit2 : binSum q = 1 + q * x +
      ((List.range (q - 1)).map (fun j => binom q (j + 2) * x ^ (j + 2))).sum := by
    simp only [binSum]
    have hrange : List.range (q + 1) = 0 :: 1 :: (List.range (q - 1)).map (· + 2) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        cases i with
        | zero => simp
        | succ j =>
          cases j with
          | zero => simp
          | succ t => simp
    rw [hrange, List.map_cons, List.map_cons, List.map_map, List.sum_cons, List.sum_cons]
    simp only [binom, binom_one, Nat.pow_zero, Nat.pow_one]
    have : 1 + (q * x + ((List.range (q - 1)).map ((fun k => binom q k * x ^ k) ∘ (· + 2))).sum) =
        1 + q * x + ((List.range (q - 1)).map (fun j => binom q (j + 2) * x ^ (j + 2))).sum := by
      rw [Nat.add_assoc]; rfl
    exact this
  have hdvd_tail : (q * M * M) ∣
      ((List.range (q - 1)).map (fun j => binom q (j + 2) * x ^ (j + 2))).sum := by
    have hall : ∀ l : List Nat, (∀ j ∈ l, (q * M * M) ∣ binom q (j + 2) * x ^ (j + 2)) →
        (q * M * M) ∣ (l.map (fun j => binom q (j + 2) * x ^ (j + 2))).sum := by
      intro l hl; induction l with
      | nil => exact ⟨0, by simp⟩
      | cons a t iht =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.dvd_add (hl a (List.mem_cons_self ..)) (iht (fun j hj => hl j (List.mem_cons_of_mem _ hj)))
    apply hall
    intro j hj
    have hjlt : j < q - 1 := List.mem_range.mp hj
    have hx2 : M * M ∣ x ^ (j + 2) := by
      have : x ^ (j + 2) = (x ^ j) * (x * x) := by rw [Nat.pow_add, Nat.pow_succ, Nat.pow_one]
      rw [this]
      exact ⟨x ^ j * (c * c), by simp only [x]; ac_rfl⟩
    by_cases hlast : j + 2 = q
    · rw [hlast, binom_self, Nat.one_mul]
      have hxq_split : x ^ q = x ^ (q - 3) * x ^ 3 := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      rw [hxq_split]
      have hx3 : (q * M * M) ∣ x ^ 3 := by
        obtain ⟨u, hu⟩ := hqx
        refine ⟨u * c * c * x ^ 0, ?_⟩
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        calc x * x * x = (q * u) * (c * M) * (c * M) := by rw [← hu]
          _ = q * M * M * (u * c * c * 1) := by ac_rfl
      exact Nat.dvd_trans hx3 (Nat.dvd_mul_left _ _)
    · obtain ⟨u, hu⟩ := hchoose_dvd (j + 2) (by omega) (by omega)
      obtain ⟨v, hv⟩ := hx2
      exact ⟨u * v, by rw [hu, hv]; ac_rfl⟩
  obtain ⟨K, hK⟩ := hdvd_tail
  refine ⟨K, ?_⟩
  rw [hbin_q, hsplit2, hK, Nat.mul_comm (q * M * M) K]
  simp only [x, Nat.mul_assoc]

theorem pow_mod_congr {a b e m : Nat} (h : a % m = b % m) : (a ^ e) % m = (b ^ e) % m := by
  induction e with
  | zero => rfl
  | succ r ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, h, ← Nat.mul_mod]

private theorem pow_gcd_mod_one {a m x y : Nat} (hx : (a ^ x) % m = 1) (hy : (a ^ y) % m = 1) :
    (a ^ (Nat.gcd x y)) % m = 1 := by
  induction hxy : x + y using Nat.strongRecOn generalizing x y with
  | ind s ih =>
    by_cases hx0 : x = 0
    · subst hx0; simp [hy]
    · by_cases hy0 : y = 0
      · subst hy0; simp [hx]
      · by_cases hle : x ≤ y
        · have hsub : (a ^ (y - x)) % m = 1 := by
            have hmul : ((a ^ x) * (a ^ (y - x))) % m = 1 := by
              rw [← Nat.pow_add, Nat.add_sub_of_le hle]; exact hy
            rw [Nat.mul_mod, hx, Nat.one_mul, Nat.mod_mod] at hmul; exact hmul
          rw [← Nat.gcd_sub_self_right hle]
          exact ih (x + (y - x)) (by omega) hx hsub rfl
        · have hle' : y ≤ x := by omega
          have hsub : (a ^ (x - y)) % m = 1 := by
            have hmul : ((a ^ y) * (a ^ (x - y))) % m = 1 := by
              rw [← Nat.pow_add, Nat.add_sub_of_le hle']; exact hx
            rw [Nat.mul_mod, hy, Nat.one_mul, Nat.mod_mod] at hmul; exact hmul
          rw [Nat.gcd_comm, ← Nat.gcd_sub_self_right hle', Nat.gcd_comm]
          exact ih ((x - y) + y) (by omega) hsub hy rfl

private theorem dvd_prime_pow_cases {q t n : Nat} (hq : PrimeNat q) (hd : t ∣ q ^ n) :
    ∃ s ≤ n, t = q ^ s := by
  induction n generalizing t with
  | zero =>
    simp at hd; exact ⟨0, Nat.le_refl 0, hd⟩
  | succ r ih =>
    by_cases hqt : q ∣ t
    · obtain ⟨u, rfl⟩ := hqt
      have hu : u ∣ q ^ r := by
        obtain ⟨v, hv⟩ := hd
        refine ⟨v, ?_⟩
        have hqpos : 0 < q := by have := hq.1; omega
        have heq : q * (u * v) = q * q ^ r := by
          calc q * (u * v) = q * u * v := (Nat.mul_assoc q u v).symm
            _ = q ^ (r + 1) := hv.symm
            _ = q * q ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        exact (Nat.eq_of_mul_eq_mul_left hqpos heq).symm
      obtain ⟨s, hs, rfl⟩ := ih hu
      exact ⟨s + 1, by omega, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · have hcop : Nat.Coprime t q := by
        rw [Nat.Coprime, Nat.gcd_comm]; exact primeNat_gcd_eq_one hq hqt
      have hcop_pow : Nat.Coprime t (q ^ (r + 1)) := hcop.pow_right (r + 1)
      have ht1 : t = 1 := by
        have h1 : t ∣ Nat.gcd t (q ^ (r + 1)) := Nat.dvd_gcd (Nat.dvd_refl t) hd
        rw [hcop_pow] at h1
        exact Nat.dvd_one.mp h1
      exact ⟨0, by omega, ht1⟩

theorem sub_two_mod_pow {q a b : Nat} (hq3 : 3 ≤ q) (hab : 1 ≤ a) (hle : a ≤ b) :
    (q ^ b - 2) % (q ^ a) = (q ^ a - 2) % (q ^ a) := by
  have hqa2 : 2 ≤ q ^ a := by
    have : q ^ 1 ≤ q ^ a := Nat.pow_le_pow_right (by omega) hab
    rw [Nat.pow_one] at this; omega
  have hqb_eq : q ^ b = q ^ (b - a) * q ^ a := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hle]
  have hpos : 1 ≤ q ^ (b - a) := Nat.pow_pos (by omega)
  have heq : q ^ b - 2 = (q ^ (b - a) - 1) * q ^ a + (q ^ a - 2) := by
    rw [hqb_eq, Nat.sub_mul, Nat.one_mul]
    have h1 : q ^ a ≤ q ^ (b - a) * q ^ a := Nat.le_mul_of_pos_left _ hpos
    omega
  rw [heq, Nat.mul_comm (q ^ (b - a) - 1) (q ^ a), Nat.mul_add_mod]

/-- **Hensel Lifting of Non-Wieferich Order (`j`-th power):**
    For any qualifying prime `q` and every `j : Nat`:
      `((q^(j+2) - 2)^((q - 1) * q^j)) % q^(j+2) = 1 + b * q^(j+1)` with `1 ≤ b < q`! -/
theorem hensel_lift_step {q : Nat} (hq : IsQualifyingPrime q) :
    ∀ j : Nat, ∃ b : Nat, 1 ≤ b ∧ b < q ∧
      ((q ^ (j + 2) - 2) ^ ((q - 1) * q ^ j)) % (q ^ (j + 2)) = 1 + b * q ^ (j + 1) := by
  obtain ⟨hprime, hq3, hpow1, hord1, hnonwief⟩ := hq
  intro j
  induction j with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one]
    have hq2 : q ^ 2 = q * q := by rw [Nat.pow_succ, Nat.pow_one]
    rw [hq2]
    let r := ((q * q - 2) ^ (q - 1)) % (q * q)
    have hr_lt : r < q * q := Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
    have hr_mod_q : r % q = 1 := by
      have h1 : r % q = ((q * q - 2) ^ (q - 1)) % q :=
        Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left q q)
      rw [h1]
      have hbase : (q * q - 2) % q = (q - 2) % q := by
        have := sub_two_mod_pow hq3 (a := 1) (b := 2) (by omega) (by omega)
        rwa [Nat.pow_one, hq2] at this
      rw [pow_mod_congr hbase, hpow1]
    have hr_eq : r = 1 + (r / q) * q := by
      have hdm := Nat.div_add_mod r q
      rw [hr_mod_q, Nat.mul_comm] at hdm; omega
    have hb_lt : r / q < q := by
      apply Classical.byContradiction; intro hge
      have h1 : q * q ≤ (r / q) * q := Nat.mul_le_mul_right q (by omega)
      omega
    have hb_ge1 : 1 ≤ r / q := by
      cases hrq : r / q with
      | zero =>
        rw [hrq, Nat.zero_mul, Nat.add_zero] at hr_eq
        exact False.elim (hnonwief hr_eq)
      | succ _ => omega
    exact ⟨r / q, hb_ge1, hb_lt, by rw [Nat.pow_one]; exact hr_eq⟩
  | succ j ih =>
    obtain ⟨b, hb1, hbq, hprev⟩ := ih
    let A := ((q ^ (j + 3) - 2) ^ ((q - 1) * q ^ j)) % (q ^ (j + 3))
    have hA_mod : A % (q ^ (j + 2)) = 1 + b * q ^ (j + 1) := by
      have h1 : A % (q ^ (j + 2)) = ((q ^ (j + 3) - 2) ^ ((q - 1) * q ^ j)) % (q ^ (j + 2)) :=
        Nat.mod_mod_of_dvd _ (by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _)
      rw [h1]
      have hbase := sub_two_mod_pow hq3 (a := j + 2) (b := j + 3) (by omega) (by omega)
      rw [pow_mod_congr hbase, hprev]
    have hA_eq : ∃ u, A = 1 + (b + q * u) * q ^ (j + 1) := by
      refine ⟨A / (q ^ (j + 2)), ?_⟩
      have hdm := Nat.div_add_mod A (q ^ (j + 2))
      rw [hA_mod] at hdm
      have hpow : q ^ (j + 2) = q * q ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      calc A = q ^ (j + 2) * (A / q ^ (j + 2)) + (1 + b * q ^ (j + 1)) := hdm.symm
        _ = 1 + (b + q * (A / q ^ (j + 2))) * q ^ (j + 1) := by rw [hpow, Nat.add_mul]; ac_rfl
    obtain ⟨u, hu⟩ := hA_eq
    have hqM : q ∣ q ^ (j + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    obtain ⟨K, hK⟩ := binomial_step_mod hprime hq3 hqM (c := b + q * u)
    have hAq_mod : (A ^ q) % (q ^ (j + 3)) = 1 + b * q ^ (j + 2) := by
      rw [hu, hK]
      have hpow2 : q ^ (j + 2) = q * q ^ (j + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpow3 : q ^ (j + 3) = q * q * q ^ (j + 1) := by
        rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
      have hqM2 : q ^ (j + 3) ∣ q * q ^ (j + 1) * q ^ (j + 1) := by
        refine ⟨q ^ j, ?_⟩
        calc q * q ^ (j + 1) * q ^ (j + 1)
            = q * (q ^ (j + 1) * (q * q ^ j)) := by rw [Nat.pow_succ q j]; ac_rfl
          _ = q ^ (j + 3) * q ^ j := by rw [hpow3]; ac_rfl
      obtain ⟨t, ht⟩ := hqM2
      have hexp : 1 + q * (b + q * u) * q ^ (j + 1) + K * (q * q ^ (j + 1) * q ^ (j + 1)) =
          (u + K * t) * q ^ (j + 3) + (1 + b * q ^ (j + 2)) := by
        rw [ht, Nat.mul_add, Nat.add_mul, hpow2, hpow3]
        have h1 : q * (q * u) * q ^ (j + 1) = u * (q * q * q ^ (j + 1)) := by ac_rfl
        have h2 : q * b * q ^ (j + 1) = b * (q * q ^ (j + 1)) := by ac_rfl
        rw [h1, h2, Nat.add_mul]
        have h3 : K * (q * q * q ^ (j + 1) * t) = K * t * (q * q * q ^ (j + 1)) := by ac_rfl
        rw [h3]; omega
      rw [hexp, Nat.mul_comm (u + K * t), Nat.mul_add_mod]
      apply Nat.mod_eq_of_lt
      have h1 : b + 1 ≤ q := by omega
      have h2 : (b + 1) * q ^ (j + 2) ≤ q * q ^ (j + 2) := Nat.mul_le_mul_right _ h1
      have h3 : q * q ^ (j + 2) = q ^ (j + 3) := by rw [Nat.pow_succ q (j + 2), Nat.mul_comm]
      have h4 : 1 < q ^ (j + 2) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ q) (show 1 ≤ j + 2 by omega)
        rw [Nat.pow_one] at this; omega
      rw [Nat.add_mul, Nat.one_mul] at h2; omega
    refine ⟨b, hb1, hbq, ?_⟩
    have hexp_eq : (q - 1) * q ^ (j + 1) = ((q - 1) * q ^ j) * q := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [hexp_eq, Nat.pow_mul]
    rw [pow_mod_congr (a := (q ^ (j + 3) - 2) ^ ((q - 1) * q ^ j)) (b := A) (m := q ^ (j + 3))
      (by simp only [A, Nat.mod_mod])]
    exact hAq_mod

/-- **Hensel Primitive-Root Theorem (`∀ q qualifying, ∀ k ≥ 1`):**
    Let `m = q^k` and `φ = (q - 1) * q^(k - 1)`. Then `-2 ≡ m - 2 (mod m)` has exact
    multiplicative order `φ` modulo `m`, and `(-2)^(φ/2) ≡ m - 1 (mod m)`! -/
theorem hensel_prim_root {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    ((m - 2) ^ φ) % m = 1 ∧
    (∀ d, 1 ≤ d → d < φ → ((m - 2) ^ d) % m ≠ 1) ∧
    ((m - 2) ^ (φ / 2)) % m = m - 1 := by
  obtain ⟨hprime, hq3, hpow1, hord1, hnonwief⟩ := hq
  intro m φ
  have hm_pos : 0 < m := Nat.pow_pos (by omega)
  have hm3 : 3 ≤ m := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hfull : ((m - 2) ^ φ) % m = 1 := by
    cases k with
    | zero => omega
    | succ r =>
      cases r with
      | zero => simp only [m, φ, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.pow_one]; exact hpow1
      | succ j =>
        obtain ⟨b, _, _, hstep⟩ := hensel_lift_step ⟨hprime, hq3, hpow1, hord1, hnonwief⟩ j
        let A := ((q ^ (j + 2) - 2) ^ ((q - 1) * q ^ j)) % (q ^ (j + 2))
        have hA : A = 1 + b * q ^ (j + 1) := hstep
        have hqM : q ∣ q ^ (j + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
        obtain ⟨K, hK⟩ := binomial_step_mod hprime hq3 hqM (c := b)
        have hφ_eq : φ = ((q - 1) * q ^ j) * q := by
          simp only [φ, Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_assoc]
        have hm_eq : m = q ^ (j + 2) := rfl
        rw [hφ_eq, Nat.pow_mul, hm_eq]
        rw [pow_mod_congr (a := (q ^ (j + 2) - 2) ^ ((q - 1) * q ^ j)) (b := A) (m := q ^ (j + 2))
          (by simp only [A, Nat.mod_mod])]
        rw [hA, hK]
        have hdiv1 : q ^ (j + 2) ∣ q * b * q ^ (j + 1) := by
          refine ⟨b, ?_⟩; rw [Nat.pow_succ q (j + 1)]; ac_rfl
        have hdiv2 : q ^ (j + 2) ∣ K * (q * q ^ (j + 1) * q ^ (j + 1)) := by
          refine ⟨K * q ^ (j + 1), ?_⟩; rw [Nat.pow_succ q (j + 1)]; ac_rfl
        obtain ⟨u1, hu1⟩ := hdiv1
        obtain ⟨u2, hu2⟩ := hdiv2
        have hsum : 1 + q * b * q ^ (j + 1) + K * (q * q ^ (j + 1) * q ^ (j + 1)) =
            q ^ (j + 2) * (u1 + u2) + 1 := by rw [hu1, hu2, Nat.mul_add]; omega
        rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hord : ∀ d, 1 ≤ d → d < φ → ((m - 2) ^ d) % m ≠ 1 := by
    intro d hd1 hdlt hd_one
    let g := Nat.gcd d φ
    have hg1 : ((m - 2) ^ g) % m = 1 := pow_gcd_mod_one hd_one hfull
    have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by intro h0; have := Nat.gcd_eq_zero_iff.mp h0; omega)
    have hg_lt : g < φ := by have := Nat.gcd_le_left φ (by omega : 0 < d); omega
    have hg_dvd : g ∣ φ := Nat.gcd_dvd_right d φ
    -- Show `(q - 1) ∣ g` via mod `q`:
    have hqm1_dvd : (q - 1) ∣ g := by
      have hg_modq : ((q - 2) ^ g) % q = 1 := by
        have h1 : (((m - 2) ^ g) % m) % q = ((m - 2) ^ g) % q :=
          Nat.mod_mod_of_dvd _ (by
            have : q ^ 1 ∣ q ^ k := ⟨q ^ (k - 1), by rw [← Nat.pow_add, Nat.add_sub_of_le hk]⟩
            rwa [Nat.pow_one] at this)
        rw [hg1, Nat.mod_eq_of_lt (by omega)] at h1
        have hbase : (m - 2) % q = (q - 2) % q := by
          have := sub_two_mod_pow hq3 (a := 1) (b := k) (by omega) hk
          rwa [Nat.pow_one] at this
        rw [← pow_mod_congr hbase, ← h1]
      have hrem : ((q - 2) ^ (g % (q - 1))) % q = 1 := by
        have hdm := Nat.div_add_mod g (q - 1)
        have h1 : ((q - 2) ^ ((q - 1) * (g / (q - 1)) + g % (q - 1))) % q = 1 := by rwa [hdm]
        have hpow1' : ((q - 2) ^ (q - 1)) % q = 1 % q :=
          hpow1.trans (Nat.mod_eq_of_lt (by omega : 1 < q)).symm
        rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, pow_mod_congr hpow1',
            Nat.one_pow, Nat.mod_eq_of_lt (a := 1) (by omega : 1 < q), Nat.one_mul, Nat.mod_mod] at h1
        exact h1
      have hmod0 : g % (q - 1) = 0 := by
        apply Classical.byContradiction; intro hne
        have hlt := Nat.mod_lt g (by omega : 0 < q - 1)
        exact hord1 (g % (q - 1)) (by omega) hlt hrem
      exact Nat.dvd_of_mod_eq_zero hmod0
    obtain ⟨t, ht⟩ := hqm1_dvd
    have ht_dvd : t ∣ q ^ (k - 1) := by
      obtain ⟨v, hv⟩ := hg_dvd
      refine ⟨v, ?_⟩
      have h1 : (q - 1) * (t * v) = (q - 1) * q ^ (k - 1) := by
        calc (q - 1) * (t * v) = g * v := by rw [ht, Nat.mul_assoc]
          _ = φ := hv.symm
      exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) h1).symm
    obtain ⟨s, hs_le, hs_eq⟩ := dvd_prime_pow_cases hprime ht_dvd
    have hs_lt : s < k - 1 := by
      apply Classical.byContradiction; intro hge
      have hseq : s = k - 1 := by omega
      rw [hseq] at hs_eq; rw [hs_eq] at ht; omega
    -- Therefore `k ≥ 2`, write `k = j + 2`, and `g ∣ (q - 1) * q^j`:
    cases k with
    | zero => omega
    | succ r =>
      cases r with
      | zero => omega
      | succ j =>
        have hg_dvd_prev : g ∣ (q - 1) * q ^ j := by
          refine ⟨q ^ (j - s), ?_⟩
          rw [ht, hs_eq, Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        obtain ⟨u, hu⟩ := hg_dvd_prev
        have hq_j2 : 1 < q ^ (j + 2) := by change 1 < m; omega
        have hprev1 : ((q ^ (j + 2) - 2) ^ ((q - 1) * q ^ j)) % (q ^ (j + 2)) = 1 := by
          have hg1' : ((q ^ (j + 2) - 2) ^ g) % (q ^ (j + 2)) = 1 % (q ^ (j + 2)) :=
            hg1.trans (Nat.mod_eq_of_lt hq_j2).symm
          rw [hu, Nat.pow_mul, pow_mod_congr hg1', Nat.one_pow, Nat.mod_eq_of_lt hq_j2]
        obtain ⟨b, hb1, hbq, hstep⟩ := hensel_lift_step ⟨hprime, hq3, hpow1, hord1, hnonwief⟩ j
        rw [hstep] at hprev1
        have hpos : 0 < b * q ^ (j + 1) := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
        omega
  -- Part 3: `((m - 2) ^ (φ / 2)) % m = m - 1`:
  have hq_odd : q % 2 = 1 := by
    by_cases hev : q % 2 = 0
    · exfalso; exact hprime.2 2 (by omega) (by omega) hev
    · omega
  have hφ_even : 2 * (φ / 2) = φ := by
    have : 2 ∣ (q - 1) := by omega
    obtain ⟨u, hu⟩ := this
    have hφ2 : φ = 2 * (u * q ^ (k - 1)) := by simp only [φ, hu, Nat.mul_assoc]
    omega
  let x := ((m - 2) ^ (φ / 2)) % m
  have hx_lt : x < m := Nat.mod_lt _ hm_pos
  have hx_pos : 1 ≤ x := by
    apply Classical.byContradiction; intro hx0
    have h0 : x = 0 := by omega
    have hsq : (x * x) % m = 1 := by
      simp only [x]; rw [← Nat.mul_mod, ← Nat.pow_add, show φ / 2 + φ / 2 = φ by omega]; exact hfull
    rw [h0, Nat.zero_mul, Nat.zero_mod] at hsq; omega
  have hx_sq : (x * x) % m = 1 := by
    simp only [x]; rw [← Nat.mul_mod, ← Nat.pow_add, show φ / 2 + φ / 2 = φ by omega]; exact hfull
  -- Show `¬(q ∣ (x - 1))`:
  have hq_not_dvd : ¬(q ∣ (x - 1)) := by
    intro hqd
    have hx_modq : x % q = 1 := by
      obtain ⟨u, hu⟩ := hqd
      have : x = q * u + 1 := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    -- Meanwhile `x % q = ((q - 2) ^ (φ / 2)) % q = ((q - 2) ^ ((q - 1) / 2)) % q ≠ 1`!
    have h1 : x % q = ((m - 2) ^ (φ / 2)) % q :=
      Nat.mod_mod_of_dvd _ (by
        have : q ^ 1 ∣ q ^ k := ⟨q ^ (k - 1), by rw [← Nat.pow_add, Nat.add_sub_of_le hk]⟩
        rwa [Nat.pow_one] at this)
    have hbase : (m - 2) % q = (q - 2) % q := by
      have := sub_two_mod_pow hq3 (a := 1) (b := k) (by omega) hk
      rwa [Nat.pow_one] at this
    rw [pow_mod_congr hbase] at h1
    -- Since `q^(k-1)` is odd, `φ / 2 = (q - 1) * ((q^(k-1) - 1) / 2) + (q - 1) / 2`!
    have hqk_odd : (q ^ (k - 1)) % 2 = 1 := by
      induction (k - 1) with
      | zero => simp
      | succ r ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hq_odd]
    have hφhalf : φ / 2 = (q - 1) * ((q ^ (k - 1) - 1) / 2) + (q - 1) / 2 := by
      have h1' : 2 * ((q ^ (k - 1) - 1) / 2) + 1 = q ^ (k - 1) := by omega
      have h2' : 2 * ((q - 1) / 2) = q - 1 := by omega
      have hmul : φ = 2 * ((q - 1) * ((q ^ (k - 1) - 1) / 2) + (q - 1) / 2) := by
        simp only [φ]
        calc (q - 1) * q ^ (k - 1)
            = (q - 1) * (2 * ((q ^ (k - 1) - 1) / 2) + 1) := by rw [h1']
          _ = 2 * ((q - 1) * ((q ^ (k - 1) - 1) / 2)) + (q - 1) := by rw [Nat.mul_add, Nat.mul_one]; ac_rfl
          _ = 2 * ((q - 1) * ((q ^ (k - 1) - 1) / 2) + (q - 1) / 2) := by rw [Nat.mul_add, h2']
      omega
    have hpow1' : ((q - 2) ^ (q - 1)) % q = 1 % q :=
      hpow1.trans (Nat.mod_eq_of_lt (by omega : 1 < q)).symm
    rw [hφhalf, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, pow_mod_congr hpow1',
        Nat.one_pow, Nat.mod_eq_of_lt (a := 1) (by omega : 1 < q), Nat.one_mul, Nat.mod_mod] at h1
    rw [hx_modq] at h1
    exact hord1 ((q - 1) / 2) (by omega) (by omega) h1.symm
  have hm_dvd_prod : m ∣ (x - 1) * (x + 1) := by
    have hdiff : (x - 1) * (x + 1) = x * x - 1 := by
      rw [Nat.sub_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have : x ≤ x * x := Nat.le_mul_of_pos_right x hx_pos
      omega
    rw [hdiff]
    have hdm := Nat.div_add_mod (x * x) m
    rw [hx_sq] at hdm
    exact ⟨x * x / m, by omega⟩
  have hcop : Nat.Coprime m (x - 1) := by
    have hcq : Nat.Coprime q (x - 1) := primeNat_gcd_eq_one hprime hq_not_dvd
    exact hcq.pow_left k
  have hm_dvd_x1 : m ∣ (x + 1) := hcop.dvd_of_dvd_mul_left hm_dvd_prod
  obtain ⟨t, ht⟩ := hm_dvd_x1
  cases t with
  | zero => simp at ht
  | succ r =>
    cases r with
    | zero => simp at ht; exact ⟨hfull, hord, by omega⟩
    | succ s =>
      have : 2 * m ≤ m * (s + 1 + 1) := by
        have := Nat.mul_le_mul_left m (show 2 ≤ s + 1 + 1 by omega); rw [Nat.mul_comm] at this; exact this
      omega

/-! ### Unit-Orbit Bijection `iSeq` and Discrete Logarithm `dlog` / `T` -/

/-- The unit orbit `i_t = (-2)^(t+1) mod m` for `t = 0, ..., φ - 1`. -/
def iSeq (m t : Nat) : Nat := ((m - 2) ^ (t + 1)) % m

/-- Half-cutoff indicator `ε(i) = 1` if `i > (m - 1) / 2`, else `0`. -/
def eps (m i : Nat) : Nat := if (m - 1) / 2 < i then 1 else 0

/-- All units in `[1, m - 1]` modulo `m = q^k` (residues coprime to `q`). -/
def unitList (q k : Nat) : List Nat :=
  (List.range (q ^ k)).filter (fun u => u % q != 0)

theorem unitList_length {q k : Nat} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    (unitList q k).length = (q - 1) * q ^ (k - 1) := by
  -- Every block `[j*q, (j+1)*q)` for `j < q^(k-1)` has exactly `q - 1` residues with `u % q ≠ 0`!
  unfold unitList
  have hqk : q ^ k = q ^ (k - 1) * q := by
    have hk_eq : k = (k - 1) + 1 := by omega
    calc q ^ k = q ^ ((k - 1) + 1) := congrArg (q ^ ·) hk_eq
      _ = q ^ (k - 1) * q := Nat.pow_succ q (k - 1)
  rw [hqk]
  have haux : ∀ n, ((List.range (n * q)).filter (fun u => u % q != 0)).length = (q - 1) * n := by
    intro n; induction n with
    | zero => simp
    | succ r ih =>
      have hsplit : List.range ((r + 1) * q) = List.range (r * q) ++ (List.range q).map (fun j => r * q + j) := by
        apply List.ext_getElem
        · simp; rw [Nat.add_mul, Nat.one_mul]
        · intro i h1 h2
          rw [List.getElem_range, List.getElem_append]
          simp only [List.length_range] at *
          split
          · simp
          · simp; omega
      rw [hsplit, List.filter_append, List.length_append, ih]
      have hblock : (((List.range q).map (fun j => r * q + j)).filter (fun u => u % q != 0)).length = q - 1 := by
        have hmap : ((List.range q).map (fun j => r * q + j)).filter (fun u => u % q != 0) =
            ((List.range q).filter (fun j => j != 0)).map (fun j => r * q + j) := by
          have hgen : ∀ l : List Nat, (∀ j ∈ l, j < q) →
              (l.map (fun j => r * q + j)).filter (fun u => u % q != 0) =
              (l.filter (fun j => j != 0)).map (fun j => r * q + j) := by
            intro l hl; induction l with
            | nil => rfl
            | cons a t iht =>
              have ha : a < q := hl a (List.mem_cons_self ..)
              have hmod : (r * q + a) % q = a := by
                rw [Nat.mul_comm r q, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
              simp only [List.map_cons, List.filter_cons, hmod]
              cases (a != 0) <;> simp [iht (fun j hj => hl j (List.mem_cons_of_mem _ hj))]
          exact hgen (List.range q) (fun j hj => List.mem_range.mp hj)
        rw [hmap, List.length_map]
        have hrq : List.range q = 0 :: (List.range (q - 1)).map (· + 1) := by
          apply List.ext_getElem
          · simp; omega
          · intro i h1 h2; cases i with | zero => simp | succ j => simp
        rw [hrq, List.filter_cons]
        have hfilt : ((List.range (q - 1)).map (· + 1)).filter (fun j => j != 0) =
            (List.range (q - 1)).map (· + 1) := by
          rw [List.filter_eq_self]; intro x hx
          simp only [List.mem_map] at hx; obtain ⟨j, _, rfl⟩ := hx; simp
        simp [hfilt]
      rw [hblock, Nat.mul_add, Nat.mul_one]
  rw [haux (q ^ (k - 1))]

/-- Pigeonhole bijection: if `l1` (`Nodup`) maps into `l2` (`Nodup`) and `l1.length = l2.length`,
    then every element of `l2` is in `l1`. -/
private theorem surj_of_nodup_subset_len {α : Type} [DecidableEq α] {l1 l2 : List α}
    (hnd1 : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) (hlen : l1.length = l2.length) :
    ∀ y ∈ l2, y ∈ l1 := by
  have haux : ∀ (a b : List α), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length ∧
      (a.length = b.length → ∀ y ∈ b, y ∈ a) := by
    intro a; induction a with
    | nil =>
      intro b _ _
      refine ⟨Nat.zero_le _, fun hlen y hy => ?_⟩
      cases b with | nil => simp at hy | cons _ _ => simp at hlen
    | cons x xs ih =>
      intro b hnd hsub
      have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hxb : x ∈ b := hsub x (List.mem_cons_self ..)
      have hsub' : ∀ z ∈ xs, z ∈ b.erase x := by
        intro z hz
        have hne : z ≠ x := fun heq => hx_not (heq ▸ hz)
        exact E34OE.mem_erase_of_ne (hsub z (List.mem_cons_of_mem _ hz)) hne
      have ⟨hle', hsurj'⟩ := ih (b.erase x) hxs_nd hsub'
      have herase_len := E34OE.length_erase_lt hxb
      refine ⟨by simp only [List.length_cons]; omega, fun hlen y hy => ?_⟩
      by_cases hyx : y = x
      · subst hyx; exact List.mem_cons_self ..
      · have hy' : y ∈ b.erase x := E34OE.mem_erase_of_ne hy hyx
        exact List.mem_cons_of_mem _ (hsurj' (by simp only [List.length_cons] at hlen; omega) y hy')
  exact (haux l1 l2 hnd1 hsub).2 hlen

theorem iSeq_props {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    (∀ t, 1 ≤ iSeq m t ∧ iSeq m t < m ∧ iSeq m t % q ≠ 0) ∧
    (∀ t1 t2, t1 < φ → t2 < φ → iSeq m t1 = iSeq m t2 → t1 = t2) ∧
    (∀ u, u < m → u % q ≠ 0 → ∃ t < φ, iSeq m t = u) ∧
    iSeq m (φ - 1) = 1 ∧
    (∀ t, iSeq m (t + φ) = iSeq m t) ∧
    (∀ t, iSeq m (t + 1) = m * (1 + eps m (iSeq m t)) - 2 * iSeq m t) ∧
    (∀ t, iSeq m (t + φ / 2) = m - iSeq m t) := by
  obtain ⟨hfull, hord, hhalf⟩ := hensel_prim_root hq hk
  have hprime := hq.1
  have hq3 := hq.2.1
  intro m φ
  have hm_pos : 0 < m := Nat.pow_pos (by omega)
  have hm3 : 3 ≤ m := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hφ_pos : 1 ≤ φ := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hq_dvd_m : q ∣ m := by
    have : q ^ 1 ∣ q ^ k := ⟨q ^ (k - 1), by rw [← Nat.pow_add, Nat.add_sub_of_le hk]⟩
    rwa [Nat.pow_one] at this
  have hunit : ∀ t, 1 ≤ iSeq m t ∧ iSeq m t < m ∧ iSeq m t % q ≠ 0 := by
    intro t
    have hlt : iSeq m t < m := Nat.mod_lt _ hm_pos
    have hmodq : iSeq m t % q ≠ 0 := by
      intro h0
      have h1 : ((m - 2) ^ (t + 1)) % q = 0 := by
        have := Nat.mod_mod_of_dvd ((m - 2) ^ (t + 1)) hq_dvd_m
        rwa [← this]
      have hqd : q ∣ (m - 2) ^ (t + 1) := Nat.dvd_of_mod_eq_zero h1
      have hqd2 : q ∣ m - 2 := primeNat_dvd_pow hprime hqd
      have hqd_two : q ∣ 2 := by
        obtain ⟨u, hu⟩ := hq_dvd_m
        obtain ⟨v, hv⟩ := hqd2
        exact ⟨u - v, by rw [Nat.mul_sub, ← hu, ← hv]; omega⟩
      exact primeNat_not_dvd_of_lt hprime (by omega) (by omega) hqd_two
    have hpos : 1 ≤ iSeq m t := by
      apply Classical.byContradiction; intro h0
      have : iSeq m t = 0 := by omega
      rw [this, Nat.zero_mod] at hmodq; exact hmodq rfl
    exact ⟨hpos, hlt, hmodq⟩
  have hinj : ∀ t1 t2, t1 < φ → t2 < φ → iSeq m t1 = iSeq m t2 → t1 = t2 := by
    intro t1 t2 ht1 ht2 heq
    have haux : ∀ a b, a < b → b < φ → iSeq m a = iSeq m b → False := by
      intro a b hab hb heq'
      have hmul : ((m - 2) ^ (a + 1) * (m - 2) ^ (b - a)) % m = ((m - 2) ^ (a + 1) * 1) % m := by
        rw [← Nat.pow_add, show a + 1 + (b - a) = b + 1 by omega, Nat.mul_one]
        exact heq'.symm
      -- Multiply both sides by `(m - 2)^(φ - (a + 1))` (inverse of `(m - 2)^(a + 1)` mod `m`)!
      have hinv : ((m - 2) ^ (b - a)) % m = 1 := by
        have hstep := congrArg (fun z => (z * (m - 2) ^ (φ - (a + 1))) % m) hmul
        simp only [Nat.mod_mul_mod] at hstep
        have hl : (m - 2) ^ (a + 1) * (m - 2) ^ (b - a) * (m - 2) ^ (φ - (a + 1)) =
            (m - 2) ^ φ * (m - 2) ^ (b - a) := by
          rw [Nat.mul_right_comm, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        have hr : (m - 2) ^ (a + 1) * 1 * (m - 2) ^ (φ - (a + 1)) = (m - 2) ^ φ := by
          rw [Nat.mul_one, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [hl, hr, Nat.mul_mod, hfull, Nat.one_mul, Nat.mod_mod] at hstep
        exact hstep
      exact hord (b - a) (by omega) (by omega) hinv
    by_cases hlt : t1 < t2
    · exact False.elim (haux t1 t2 hlt ht2 heq)
    · by_cases hgt : t2 < t1
      · exact False.elim (haux t2 t1 hgt ht1 heq.symm)
      · omega
  have hsurj : ∀ u, u < m → u % q ≠ 0 → ∃ t < φ, iSeq m t = u := by
    intro u hum huq
    let orb := (List.range φ).map (iSeq m)
    have hnd_orb : orb.Nodup := by
      have haux : ∀ l : List Nat, l.Nodup → (∀ a ∈ l, a < φ) → (l.map (iSeq m)).Nodup := by
        intro l; induction l with
        | nil => intros; exact List.nodup_nil
        | cons x xs ih =>
          intro hnd hlt
          have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
          refine List.nodup_cons.mpr ⟨?_, ih hxs (fun a ha => hlt a (List.mem_cons_of_mem _ ha))⟩
          intro hm
          obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
          have := hinj y x (hlt y (List.mem_cons_of_mem _ hy)) (hlt x (List.mem_cons_self ..)) hyx
          exact hx (this ▸ hy)
      exact haux (List.range φ) List.nodup_range (fun a ha => List.mem_range.mp ha)
    have hsub : ∀ v ∈ orb, v ∈ unitList q k := by
      intro v hv
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
      have hu := hunit t
      unfold unitList; rw [List.mem_filter, List.mem_range]
      refine ⟨hu.2.1, ?_⟩
      cases hc : (iSeq m t % q != 0)
      · exfalso; exact hu.2.2 (by simpa using hc)
      · rfl
    have hlen : orb.length = (unitList q k).length := by
      rw [List.length_map, List.length_range, unitList_length (by omega) hk]
    have hu_in : u ∈ unitList q k := by
      unfold unitList; rw [List.mem_filter, List.mem_range]
      refine ⟨hum, ?_⟩
      cases hc : (u % q != 0)
      · exfalso; exact huq (by simpa using hc)
      · rfl
    have hu_orb := surj_of_nodup_subset_len hnd_orb hsub hlen u hu_in
    obtain ⟨t, ht, htu⟩ := List.mem_map.mp hu_orb
    exact ⟨t, List.mem_range.mp ht, htu⟩
  have hlast : iSeq m (φ - 1) = 1 := by
    unfold iSeq; rw [Nat.sub_add_cancel hφ_pos]; exact hfull
  have hper : ∀ t, iSeq m (t + φ) = iSeq m t := by
    intro t; unfold iSeq
    rw [show t + φ + 1 = (t + 1) + φ by omega, Nat.pow_add, Nat.mul_mod, hfull, Nat.mul_one, Nat.mod_mod]
  have hstep : ∀ t, iSeq m (t + 1) = m * (1 + eps m (iSeq m t)) - 2 * iSeq m t := by
    intro t
    have hi := hunit t
    have hm_odd : m % 2 = 1 := by
      have hq_odd : q % 2 = 1 := by
        by_cases hev : q % 2 = 0
        · exfalso; exact hprime.2 2 (by omega) (by omega) hev
        · omega
      have hpow_odd : ∀ e, (q ^ e) % 2 = 1 := by
        intro e; induction e with
        | zero => simp
        | succ r ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hq_odd]
      exact hpow_odd k
    have hrec : iSeq m (t + 1) = (iSeq m t * (m - 2)) % m := by
      unfold iSeq; rw [Nat.pow_succ, Nat.mul_mod, Nat.mod_eq_of_lt (by omega : m - 2 < m)]
    rw [hrec]
    unfold eps
    by_cases hbig : (m - 1) / 2 < iSeq m t
    · simp only [hbig, ↓reduceIte]
      have h2m : iSeq m t * (m - 2) = (iSeq m t - 2) * m + (2 * m - 2 * iSeq m t) := by
        rw [Nat.mul_sub, Nat.sub_mul]
        have h1 : 2 * iSeq m t ≤ 2 * m := by omega
        have h2 : 2 * m ≤ iSeq m t * m := Nat.mul_le_mul_right m (by omega)
        omega
      rw [h2m, Nat.mul_comm (iSeq m t - 2) m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hbig, ↓reduceIte]
      have h1m : iSeq m t * (m - 2) = (iSeq m t - 1) * m + (m - 2 * iSeq m t) := by
        rw [Nat.mul_sub, Nat.sub_mul, Nat.one_mul]
        have h1 : 2 * iSeq m t < m := by omega
        have h2 : m ≤ iSeq m t * m := Nat.le_mul_of_pos_left m hi.1
        omega
      rw [h1m, Nat.mul_comm (iSeq m t - 1) m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
  have hant : ∀ t, iSeq m (t + φ / 2) = m - iSeq m t := by
    intro t
    have hi := hunit t
    unfold iSeq
    rw [show t + φ / 2 + 1 = (t + 1) + φ / 2 by omega, Nat.pow_add, Nat.mul_mod, hhalf]
    have h1 : iSeq m t * (m - 1) = (iSeq m t - 1) * m + (m - iSeq m t) := by
      rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_one, Nat.one_mul]
      have : m ≤ iSeq m t * m := Nat.le_mul_of_pos_left m hi.1
      omega
    change (iSeq m t * (m - 1)) % m = m - iSeq m t
    rw [h1, Nat.mul_comm (iSeq m t - 1) m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hunit, hinj, hsurj, hlast, hper, hstep, hant⟩

/-! ============================================================================
    SECTION B: Unit-Part Open-Chain Permutation, Exact Prefix Sums & Proposition′
    ============================================================================ -/

/-- Every qualifying prime satisfies `q ≥ 5` (since at `q = 3`, `-2 ≡ 1 (mod 3)` has order `1 ≠ 2`). -/
theorem IsQualifyingPrime_ge5 {q : Nat} (hq : IsQualifyingPrime q) : 5 ≤ q := by
  obtain ⟨hprime, hq3, _, hord1, _⟩ := hq
  by_cases h3 : q = 3
  · subst h3; exfalso; exact hord1 1 (by omega) (by omega) (by decide)
  · by_cases h4 : q = 4
    · subst h4; exfalso; exact hprime.2 2 (by omega) (by omega) (by decide)
    · omega

/-- Modular inverse on units mod `m = q^k` via `a^(φ - 1) mod m`. -/
def invUnit (m φ a : Nat) : Nat := (a ^ (φ - 1)) % m

theorem invUnit_props {q k a : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) (ha : a % q ≠ 0) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    (a * invUnit m φ a) % m = 1 ∧ (invUnit m φ a) % q ≠ 0 ∧ invUnit m φ a < m := by
  intro m φ
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm_pos : 0 < m := Nat.pow_pos (by omega)
  have hm3 : 3 ≤ m := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hφ_pos : 1 ≤ φ := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hq_dvd_m : q ∣ m := by
    have : q ^ 1 ∣ q ^ k := ⟨q ^ (k - 1), by rw [← Nat.pow_add, Nat.add_sub_of_le hk]⟩
    rwa [Nat.pow_one] at this
  have ham_modq : (a % m) % q ≠ 0 := by rw [Nat.mod_mod_of_dvd a hq_dvd_m]; exact ha
  obtain ⟨t, _, ht⟩ := (iSeq_props hq hk).2.2.1 (a % m) (Nat.mod_lt a hm_pos) ham_modq
  have hfull := (hensel_prim_root hq hk).1
  have hpow_phi : (a ^ φ) % m = 1 := by
    have h1 : (a ^ φ) % m = ((iSeq m t) ^ φ) % m := pow_mod_congr (by rw [ht, Nat.mod_mod])
    rw [h1]
    have h2 : ((iSeq m t) ^ φ) % m = (((m - 2) ^ (t + 1)) ^ φ) % m :=
      pow_mod_congr (by unfold iSeq; rw [Nat.mod_mod])
    rw [h2, ← Nat.pow_mul, Nat.mul_comm (t + 1) φ, Nat.pow_mul]
    have hfull' : ((m - 2) ^ φ) % m = 1 % m := hfull.trans (Nat.mod_eq_of_lt (by omega : 1 < m)).symm
    rw [pow_mod_congr hfull', Nat.one_pow, Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hmul : (a * invUnit m φ a) % m = 1 := by
    unfold invUnit
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ', show (φ - 1).succ = φ by omega]
    exact hpow_phi
  have hinv_modq : (invUnit m φ a) % q ≠ 0 := by
    intro h0
    have h1 : (a * invUnit m φ a) % q = 1 := by
      have := congrArg (· % q) hmul
      rw [Nat.mod_mod_of_dvd _ hq_dvd_m, Nat.mod_eq_of_lt (by omega : 1 < q)] at this
      exact this
    rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod] at h1
    omega
  exact ⟨hmul, hinv_modq, Nat.mod_lt _ hm_pos⟩

/-- Discrete logarithm `dlog hq hk u ∈ [0, φ)` such that `iSeq (q^k) (dlog hq hk u) = u % q^k`. -/
noncomputable def dlog {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) (u : Nat) : Nat :=
  if h : u % q ^ k < q ^ k ∧ (u % q ^ k) % q ≠ 0 then
    Classical.choose ((iSeq_props hq hk).2.2.1 (u % q ^ k) h.1 h.2)
  else 0

theorem dlog_props {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    (∀ u, u % q ≠ 0 → dlog hq hk u < φ ∧ iSeq m (dlog hq hk u) = u % m) ∧
    (∀ t, t < φ → dlog hq hk (iSeq m t) = t) ∧
    (∀ u v, u % q ≠ 0 → v % q ≠ 0 → dlog hq hk (u * v) = (dlog hq hk u + dlog hq hk v + 1) % φ) := by
  intro m φ
  dsimp only [m, φ]
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm_pos : 0 < q ^ k := Nat.pow_pos (by omega)
  have hφ_pos : 0 < (q - 1) * q ^ (k - 1) := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hq_dvd_m : q ∣ q ^ k := by
    have : q ^ 1 ∣ q ^ k := ⟨q ^ (k - 1), by rw [← Nat.pow_add, Nat.add_sub_of_le hk]⟩
    rwa [Nat.pow_one] at this
  have hprops := iSeq_props hq hk
  have h1 : ∀ u, u % q ≠ 0 → dlog hq hk u < (q - 1) * q ^ (k - 1) ∧ iSeq (q ^ k) (dlog hq hk u) = u % q ^ k := by
    intro u hu
    have hcond : u % q ^ k < q ^ k ∧ (u % q ^ k) % q ≠ 0 := by
      refine ⟨Nat.mod_lt u hm_pos, ?_⟩
      rw [Nat.mod_mod_of_dvd u hq_dvd_m]; exact hu
    unfold dlog; split
    · exact Classical.choose_spec (hprops.2.2.1 (u % q ^ k) hcond.1 hcond.2)
    · rename_i hneg; exact absurd hcond hneg
  have h2 : ∀ t, t < (q - 1) * q ^ (k - 1) → dlog hq hk (iSeq (q ^ k) t) = t := by
    intro t ht
    have hu := hprops.1 t
    have hd := h1 (iSeq (q ^ k) t) hu.2.2
    rw [Nat.mod_eq_of_lt hu.2.1] at hd
    exact hprops.2.1 _ _ hd.1 ht hd.2
  have h3 : ∀ u v, u % q ≠ 0 → v % q ≠ 0 →
      dlog hq hk (u * v) = (dlog hq hk u + dlog hq hk v + 1) % ((q - 1) * q ^ (k - 1)) := by
    intro u v hu hv
    have huv : (u * v) % q ≠ 0 := by
      intro h0
      have hd : q ∣ u * v := Nat.dvd_of_mod_eq_zero h0
      rcases primeNat_dvd_mul hq.1 hd with h | h
      · exact hu (Nat.mod_eq_zero_of_dvd h)
      · exact hv (Nat.mod_eq_zero_of_dvd h)
    have hdu := h1 u hu
    have hdv := h1 v hv
    have hduv := h1 (u * v) huv
    have hper_mod : ∀ s, iSeq (q ^ k) (s % ((q - 1) * q ^ (k - 1))) = iSeq (q ^ k) s := by
      intro s
      have hdm := Nat.div_add_mod s ((q - 1) * q ^ (k - 1))
      have haux : ∀ c r, iSeq (q ^ k) (c * ((q - 1) * q ^ (k - 1)) + r) = iSeq (q ^ k) r := by
        intro c; induction c with
        | zero => intro r; simp
        | succ r' ih =>
          intro r; rw [Nat.add_mul, Nat.one_mul,
            show r' * ((q - 1) * q ^ (k - 1)) + (q - 1) * q ^ (k - 1) + r =
              (r' * ((q - 1) * q ^ (k - 1)) + r) + (q - 1) * q ^ (k - 1) by omega]
          rw [hprops.2.2.2.2.1, ih]
      calc iSeq (q ^ k) (s % ((q - 1) * q ^ (k - 1)))
          = iSeq (q ^ k) ((s / ((q - 1) * q ^ (k - 1))) * ((q - 1) * q ^ (k - 1)) + s % ((q - 1) * q ^ (k - 1))) :=
            (haux _ _).symm
        _ = iSeq (q ^ k) s := by rw [Nat.mul_comm, hdm]
    have hseq_eq : iSeq (q ^ k) ((dlog hq hk u + dlog hq hk v + 1) % ((q - 1) * q ^ (k - 1))) = (u * v) % q ^ k := by
      rw [hper_mod]
      unfold iSeq
      have hexp : dlog hq hk u + dlog hq hk v + 1 + 1 = (dlog hq hk u + 1) + (dlog hq hk v + 1) := by omega
      rw [hexp, Nat.pow_add, Nat.mul_mod]
      change (iSeq (q ^ k) (dlog hq hk u) * iSeq (q ^ k) (dlog hq hk v)) % q ^ k = (u * v) % q ^ k
      rw [hdu.2, hdv.2, ← Nat.mul_mod]
    exact hprops.2.1 _ _ hduv.1 (Nat.mod_lt _ hφ_pos) (hduv.2.trans hseq_eq.symm)
  exact ⟨h1, h2, h3⟩

/-- Every power of a qualifying prime is odd. -/
theorem pow_odd_of_prime {q : Nat} (hq : IsQualifyingPrime q) (k : Nat) : (q ^ k) % 2 = 1 := by
  have hq5 := IsQualifyingPrime_ge5 hq
  have hq_odd : q % 2 = 1 := by
    by_cases hev : q % 2 = 0
    · exfalso; exact hq.1.2 2 (by omega) (by omega) hev
    · omega
  induction k with
  | zero => simp
  | succ r ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hq_odd]

theorem list_nodup_filter {α : Type} (p : α → Bool) {l : List α} (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    cases p a
    · exact ih ht
    · refine List.nodup_cons.mpr ⟨?_, ih ht⟩
      intro hm; exact ha (List.mem_filter.mp hm).1

private theorem list_nodup_getElem_inj {α : Type} {l : List α} (h : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exfalso; exact ha (heq ▸ List.getElem_mem (by simp at hj; omega : j' < t.length))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exfalso; exact ha (heq.symm ▸ List.getElem_mem (by simp at hi; omega : i' < t.length))
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih ht (by simp at hi; omega) (by simp at hj; omega) heq)

theorem mod_add_cancel_right {m a b c : Nat} (hm : 0 < m)
    (h : (a + c) % m = (b + c) % m) : a % m = b % m := by
  have h1 := Nat.mod_lt a hm; have h2 := Nat.mod_lt b hm; have h3 := Nat.mod_lt c hm
  rw [Nat.add_mod a, Nat.add_mod b] at h
  have hsub : ∀ x y, x < m → y < m → ¬(x + y < m) → (x + y) % m = x + y - m := fun x y hx hy hge => by
    have e : x + y = (x + y - m) + m := by omega
    calc (x + y) % m = ((x + y - m) + m) % m := congrArg (· % m) e
      _ = x + y - m := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  by_cases ha : a % m + c % m < m
  · by_cases hb : b % m + c % m < m
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; omega
    · rw [Nat.mod_eq_of_lt ha, hsub _ _ h2 h3 hb] at h; omega
  · by_cases hb : b % m + c % m < m
    · rw [hsub _ _ h1 h3 ha, Nat.mod_eq_of_lt hb] at h; omega
    · rw [hsub _ _ h1 h3 ha, hsub _ _ h2 h3 hb] at h; omega

/-- Unit-part open-chain prefix entries (`j < 2 * φ - 1`):
    - `j = 0`: `m + 1 + i_0`
    - `j = 2*t + 1`: `m + 1 + i_{t+1}`
    - `j = 2*t + 2`: `m - i_t`. -/
def unitPrefixVal (m j : Nat) : Nat :=
  if j == 0 then m + 1 + iSeq m 0
  else if j % 2 == 1 then m + 1 + iSeq m (j / 2 + 1)
  else m - iSeq m (j / 2 - 1)

def unitPrefixList (m φ : Nat) : List Nat :=
  (List.range (2 * φ - 1)).map (unitPrefixVal m)

def restList (m φ n : Nat) : List Nat :=
  ((List.range n).map (· + 1)).filter (fun v => !(unitPrefixList m φ).contains v)

def openChainList (m φ n : Nat) : List Nat :=
  unitPrefixList m φ ++ restList m φ n

/-- The unit-part open-chain permutation on `{0, ..., n - 1}` (valid `IsPerm n` for all `n ≥ 2 * q^k`). -/
def openChainPerm (m φ n : Nat) (j : Nat) : Nat :=
  (openChainList m φ n).getD j 0

theorem list_nodup_append {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hdisj : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => simpa using h2
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp h1
    simp only [List.cons_append, List.nodup_cons]
    refine ⟨?_, ih ht (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩
    intro hm
    rcases List.mem_append.mp hm with hm1 | hm2
    · exact ha hm1
    · exact hdisj a (List.mem_cons_self ..) hm2

private theorem nodup_filter_contains_len {l1 l2 : List Nat}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) :
    l1.length + (l2.filter (fun v => !l1.contains v)).length = l2.length := by
  have hpart : ∀ (a : List Nat), a.Nodup → (∀ x ∈ a, x ∈ l2) →
      a.length + (l2.filter (fun v => !a.contains v)).length = l2.length := by
    intro a; induction a with
    | nil =>
      intro _ _
      simp only [List.length_nil, Nat.zero_add]
      have hself : l2.filter (fun v => ![].contains v) = l2 := List.filter_eq_self.mpr (fun _ _ => rfl)
      rw [hself]
    | cons x xs ih =>
      intro hnd hs
      have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hih := ih hxs_nd (fun z hz => hs z (List.mem_cons_of_mem _ hz))
      have hxin : x ∈ l2.filter (fun v => !xs.contains v) := by
        rw [List.mem_filter]
        refine ⟨hs x (List.mem_cons_self ..), ?_⟩
        cases hc : xs.contains x
        · rfl
        · exfalso; exact hx_not (List.elem_iff.mp hc)
      have hfilt_eq : ∀ l : List Nat, l.filter (fun v => !(x :: xs).contains v) =
          (l.filter (fun v => !xs.contains v)).filter (fun v => v != x) := by
        intro l; induction l with
        | nil => rfl
        | cons y ys ihy =>
          simp only [List.filter_cons]
          have hcont : (x :: xs).contains y = (y == x || xs.contains y) := by
            by_cases hyx : y = x
            · subst hyx
              have : (y :: xs).contains y = true := List.elem_iff.mpr (List.mem_cons_self ..)
              rw [this]; simp
            · have hbeq : (y == x) = false := beq_false_of_ne hyx
              rw [hbeq, Bool.false_or]
              cases hc : xs.contains y
              · cases hc2 : (x :: xs).contains y
                · rfl
                · exfalso
                  rcases List.mem_cons.mp (List.elem_iff.mp hc2) with h | h
                  · exact hyx h
                  · have : xs.contains y = true := List.elem_iff.mpr h
                    rw [hc] at this; exact Bool.noConfusion this
              · exact List.elem_iff.mpr (List.mem_cons_of_mem _ (List.elem_iff.mp hc))
          rw [hcont]
          by_cases hyx : y = x
          · subst hyx
            have hne : (y != y) = false := by simp
            simp only [beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases xs.contains y
            · simp only [Bool.not_false, ↓reduceIte, List.filter_cons, hne, Bool.false_eq_true, ihy]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ihy]
          · have hbeq : (y == x) = false := beq_false_of_ne hyx
            have hbne : (y != x) = true := by simp [hyx]
            simp only [hbeq, Bool.false_or]
            cases xs.contains y
            · simp only [Bool.not_false, ↓reduceIte, List.filter_cons, hbne, ihy]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ihy]
      have hnodup_f : (l2.filter (fun v => !xs.contains v)).Nodup := list_nodup_filter _ h2
      have hlen_sub : ∀ (l : List Nat), l.Nodup → x ∈ l →
          (l.filter (fun v => v != x)).length + 1 = l.length := by
        intro l; induction l with
        | nil => intro _ hm; simp at hm
        | cons y ys ihy =>
          intro hndy hm
          have ⟨hy_not, hys_nd⟩ := List.nodup_cons.mp hndy
          simp only [List.filter_cons, List.length_cons]
          by_cases hyx : y = x
          · subst hyx
            have hneq : (y != y) = false := by simp
            simp only [hneq, Bool.false_eq_true, ↓reduceIte]
            have hkeep : ys.filter (fun v => v != y) = ys := by
              rw [List.filter_eq_self]; intro z hz
              have hne : z ≠ y := fun heq => hy_not (heq ▸ hz)
              simp [hne]
            rw [hkeep]
          · have hneq : (y != x) = true := by simp [hyx]
            simp only [hneq, ↓reduceIte, List.length_cons]
            have hxm : x ∈ ys := by
              rcases List.mem_cons.mp hm with h | h'
              · exact absurd h.symm hyx
              · exact h'
            have := ihy hys_nd hxm; omega
      rw [hfilt_eq l2]
      have hstep := hlen_sub _ hnodup_f hxin
      simp only [List.length_cons]; omega
  exact hpart l1 h1 hsub

theorem openChainPerm_isPerm {q k n : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) (hn : 2 * q ^ k ≤ n) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    IsPerm n (openChainPerm m φ n) ∧
    (∀ j, j < 2 * φ - 1 → openChainPerm m φ n j = unitPrefixVal m j) := by
  intro m φ
  dsimp only [m, φ]
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm_pos : 0 < q ^ k := Nat.pow_pos (by omega)
  have hφ_pos : 2 ≤ (q - 1) * q ^ (k - 1) := by
    have : 1 ≤ q ^ (k - 1) := Nat.pow_pos (by omega)
    have : 4 ≤ q - 1 := by omega
    have := Nat.mul_le_mul this (show 1 ≤ q ^ (k - 1) by omega)
    omega
  have hprops := iSeq_props hq hk
  have hval_bounds : ∀ j < 2 * ((q - 1) * q ^ (k - 1)) - 1,
      1 ≤ unitPrefixVal (q ^ k) j ∧ unitPrefixVal (q ^ k) j ≤ n := by
    intro j hj
    unfold unitPrefixVal
    split
    · have hu := hprops.1 0; omega
    · split
      · have hu := hprops.1 (j / 2 + 1); omega
      · have hu := hprops.1 (j / 2 - 1); omega
  have hval_inj : ∀ j1 j2, j1 < 2 * ((q - 1) * q ^ (k - 1)) - 1 → j2 < 2 * ((q - 1) * q ^ (k - 1)) - 1 →
      unitPrefixVal (q ^ k) j1 = unitPrefixVal (q ^ k) j2 → j1 = j2 := by
    intro j1 j2 hj1 hj2 heq
    have hcase : ∀ j, j < 2 * ((q - 1) * q ^ (k - 1)) - 1 →
        (unitPrefixVal (q ^ k) j ≤ q ^ k ∧ j > 0 ∧ j % 2 = 0 ∧ unitPrefixVal (q ^ k) j = q ^ k - iSeq (q ^ k) (j / 2 - 1)) ∨
        (q ^ k + 2 ≤ unitPrefixVal (q ^ k) j ∧
          ((j = 0 ∧ unitPrefixVal (q ^ k) j = q ^ k + 1 + iSeq (q ^ k) 0) ∨
           (j > 0 ∧ j % 2 = 1 ∧ unitPrefixVal (q ^ k) j = q ^ k + 1 + iSeq (q ^ k) (j / 2 + 1)))) := by
      intro j hj
      by_cases h0 : j = 0
      · subst h0
        have hv : unitPrefixVal (q ^ k) 0 = q ^ k + 1 + iSeq (q ^ k) 0 := by unfold unitPrefixVal; rfl
        have hu := hprops.1 0; right; exact ⟨by rw [hv]; omega, Or.inl ⟨rfl, hv⟩⟩
      · by_cases hodd : j % 2 = 1
        · have hv : unitPrefixVal (q ^ k) j = q ^ k + 1 + iSeq (q ^ k) (j / 2 + 1) := by
            unfold unitPrefixVal
            have h0b : (j == 0) = false := beq_false_of_ne h0
            have hob : (j % 2 == 1) = true := by simp [hodd]
            simp only [h0b, hob, Bool.false_eq_true, ↓reduceIte]
          have hu := hprops.1 (j / 2 + 1); right; exact ⟨by rw [hv]; omega, Or.inr ⟨by omega, hodd, hv⟩⟩
        · have hv : unitPrefixVal (q ^ k) j = q ^ k - iSeq (q ^ k) (j / 2 - 1) := by
            unfold unitPrefixVal
            have h0b : (j == 0) = false := beq_false_of_ne h0
            have hob : (j % 2 == 1) = false := by
              cases hc : (j % 2 == 1)
              · rfl
              · exfalso; exact hodd (by simpa using hc)
            simp only [h0b, hob, Bool.false_eq_true, ↓reduceIte]
          have hu := hprops.1 (j / 2 - 1); left; exact ⟨by rw [hv]; omega, by omega, by omega, hv⟩
    rcases hcase j1 hj1 with ⟨h1le, h1pos, h1ev, h1eq⟩ | ⟨h1ge, h1hi⟩
    · rcases hcase j2 hj2 with ⟨h2le, h2pos, h2ev, h2eq⟩ | ⟨h2ge, _⟩
      · have hu1 := hprops.1 (j1 / 2 - 1)
        have hu2 := hprops.1 (j2 / 2 - 1)
        have his : iSeq (q ^ k) (j1 / 2 - 1) = iSeq (q ^ k) (j2 / 2 - 1) := by omega
        have := hprops.2.1 _ _ (by omega) (by omega) his
        omega
      · omega
    · rcases hcase j2 hj2 with ⟨h2le, _, _, _⟩ | ⟨h2ge, h2hi⟩
      · omega
      · rcases h1hi with ⟨rfl, h1eq⟩ | ⟨h1pos, h1odd, h1eq⟩
        · rcases h2hi with ⟨rfl, _⟩ | ⟨h2pos, h2odd, h2eq⟩
          · rfl
          · have his : iSeq (q ^ k) 0 = iSeq (q ^ k) (j2 / 2 + 1) := by omega
            have := hprops.2.1 0 (j2 / 2 + 1) (by omega) (by omega) his
            omega
        · rcases h2hi with ⟨rfl, h2eq⟩ | ⟨h2pos, h2odd, h2eq⟩
          · have his : iSeq (q ^ k) (j1 / 2 + 1) = iSeq (q ^ k) 0 := by omega
            have := hprops.2.1 (j1 / 2 + 1) 0 (by omega) (by omega) his
            omega
          · have his : iSeq (q ^ k) (j1 / 2 + 1) = iSeq (q ^ k) (j2 / 2 + 1) := by omega
            have := hprops.2.1 (j1 / 2 + 1) (j2 / 2 + 1) (by omega) (by omega) his
            omega
  have hpref_nd : (unitPrefixList (q ^ k) ((q - 1) * q ^ (k - 1))).Nodup := by
    unfold unitPrefixList
    have haux : ∀ l : List Nat, l.Nodup → (∀ j ∈ l, j < 2 * ((q - 1) * q ^ (k - 1)) - 1) →
        (l.map (unitPrefixVal (q ^ k))).Nodup := by
      intro l; induction l with
      | nil => intros; exact List.nodup_nil
      | cons a t ih =>
        intro hnd hlt
        have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih ht (fun j hj => hlt j (List.mem_cons_of_mem _ hj))⟩
        intro hm; obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hm
        have := hval_inj j a (hlt j (List.mem_cons_of_mem _ hj)) (hlt a (List.mem_cons_self ..)) hjeq
        exact ha (this ▸ hj)
    exact haux (List.range (2 * ((q - 1) * q ^ (k - 1)) - 1)) List.nodup_range (fun j hj => List.mem_range.mp hj)
  let baseList := (List.range n).map (· + 1)
  have hbase_nd : baseList.Nodup := by
    have haux : ∀ l : List Nat, l.Nodup → (l.map (· + 1)).Nodup := by
      intro l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hnd; have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih ht⟩
        intro hm; obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hm
        dsimp only at hjeq
        exact ha ((show j = a by omega) ▸ hj)
    exact haux (List.range n) List.nodup_range
  have hpref_sub : ∀ x ∈ unitPrefixList (q ^ k) ((q - 1) * q ^ (k - 1)), x ∈ baseList := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hb := hval_bounds j (List.mem_range.mp hj)
    rw [List.mem_map]; exact ⟨unitPrefixVal (q ^ k) j - 1, List.mem_range.mpr (by omega), by omega⟩
  have hlen_full : (openChainList (q ^ k) ((q - 1) * q ^ (k - 1)) n).length = n := by
    unfold openChainList restList
    rw [List.length_append]
    have h1 := nodup_filter_contains_len hpref_nd hbase_nd hpref_sub
    simpa [baseList] using h1
  have hnd_full : (openChainList (q ^ k) ((q - 1) * q ^ (k - 1)) n).Nodup := by
    unfold openChainList restList
    apply list_nodup_append hpref_nd (list_nodup_filter _ hbase_nd)
    intro x hx hmem
    rw [List.mem_filter] at hmem
    have hnot : x ∉ unitPrefixList (q ^ k) ((q - 1) * q ^ (k - 1)) := by simpa using hmem.2
    exact hnot hx
  have hmem_full : ∀ y, 1 ≤ y → y ≤ n → y ∈ openChainList (q ^ k) ((q - 1) * q ^ (k - 1)) n := by
    intro y hy1 hyn
    unfold openChainList restList
    rw [List.mem_append]
    by_cases hy : y ∈ unitPrefixList (q ^ k) ((q - 1) * q ^ (k - 1))
    · exact Or.inl hy
    · right; rw [List.mem_filter]
      refine ⟨List.mem_map.mpr ⟨y - 1, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
      cases hc : (unitPrefixList (q ^ k) ((q - 1) * q ^ (k - 1))).contains y
      · rfl
      · exfalso; exact hy (List.elem_iff.mp hc)
  have hgetD_eq : ∀ j (hj : j < (openChainList (q ^ k) ((q - 1) * q ^ (k - 1)) n).length),
      openChainPerm (q ^ k) ((q - 1) * q ^ (k - 1)) n j = (openChainList (q ^ k) ((q - 1) * q ^ (k - 1)) n)[j]'hj := by
    intro j hj; unfold openChainPerm; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hperm : IsPerm n (openChainPerm (q ^ k) ((q - 1) * q ^ (k - 1)) n) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hi' : i < (openChainList (q ^ k) ((q - 1) * q ^ (k - 1)) n).length := by omega
      rw [hgetD_eq i hi']
      have hmem : (openChainList (q ^ k) ((q - 1) * q ^ (k - 1)) n)[i]'hi' ∈
          openChainList (q ^ k) ((q - 1) * q ^ (k - 1)) n := List.getElem_mem hi'
      have hmem2 : (openChainList (q ^ k) ((q - 1) * q ^ (k - 1)) n)[i]'hi' ∈
          unitPrefixList (q ^ k) ((q - 1) * q ^ (k - 1)) ++ restList (q ^ k) ((q - 1) * q ^ (k - 1)) n := hmem
      rcases List.mem_append.mp hmem2 with h1 | h2
      · unfold unitPrefixList at h1
        obtain ⟨j, hj, heq⟩ := List.mem_map.mp h1
        rw [← heq]; exact hval_bounds j (List.mem_range.mp hj)
      · unfold restList at h2
        rw [List.mem_filter] at h2
        obtain ⟨j, hj, heq⟩ := List.mem_map.mp h2.1
        have := List.mem_range.mp hj; omega
    · intro i j hi hj heq
      have hi' : i < (openChainList (q ^ k) ((q - 1) * q ^ (k - 1)) n).length := by omega
      have hj' : j < (openChainList (q ^ k) ((q - 1) * q ^ (k - 1)) n).length := by omega
      rw [hgetD_eq i hi', hgetD_eq j hj'] at heq
      exact list_nodup_getElem_inj hnd_full hi' hj' heq
    · intro y hy1 hyn
      obtain ⟨idx, hidx, hyeq⟩ := List.getElem_of_mem (hmem_full y hy1 hyn)
      exact ⟨idx, by omega, by rw [hgetD_eq idx hidx]; exact hyeq⟩
  refine ⟨hperm, fun j hj => ?_⟩
  have hj' : j < (openChainList (q ^ k) ((q - 1) * q ^ (k - 1)) n).length := by
    have : 2 * ((q - 1) * q ^ (k - 1)) - 1 ≤ 2 * q ^ k := by
      have : (q - 1) * q ^ (k - 1) ≤ q ^ k := by
        have hqk : q ^ k = q * q ^ (k - 1) := by
          have hk1 : k = (k - 1) + 1 := by omega
          calc q ^ k = q ^ ((k - 1) + 1) := congrArg (q ^ ·) hk1
            _ = q ^ (k - 1) * q := Nat.pow_succ q (k - 1)
            _ = q * q ^ (k - 1) := Nat.mul_comm _ _
        rw [hqk]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  rw [hgetD_eq j hj']
  have hjpref : j < (unitPrefixList (q ^ k) ((q - 1) * q ^ (k - 1))).length := by unfold unitPrefixList; simp; omega
  have happ : (openChainList (q ^ k) ((q - 1) * q ^ (k - 1)) n)[j]'hj' =
      (unitPrefixList (q ^ k) ((q - 1) * q ^ (k - 1)))[j]'hjpref := by
    simp only [openChainList]
    exact List.getElem_append_left hjpref
  rw [happ]
  have hmap_get : (unitPrefixList (q ^ k) ((q - 1) * q ^ (k - 1)))[j]'hjpref = unitPrefixVal (q ^ k) j := by
    simp only [unitPrefixList, List.getElem_map, List.getElem_range]
  exact hmap_get

/-- Closed-form odd-problem prefix sums `A_t = P(2t+1)` and `B_t = P(2t+2)`. -/
def AVal (m t : Nat) : Nat := t * (4 * m + 4) + 2 * m + 3 + 2 * iSeq m t
def BVal (m t : Nat) : Nat := t * (4 * m + 4) + 6 * m + 6 - 2 * iSeq m t + 2 * m * eps m (iSeq m t)

theorem openChain_prefix_AB {q k n : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) (hn : 2 * q ^ k ≤ n) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    let π_odd := fun j => 2 * openChainPerm m φ n j + 1
    (∀ t < φ, rangeSum π_odd 0 (2 * t + 1) = AVal m t) ∧
    (∀ t < φ - 1, rangeSum π_odd 0 (2 * t + 2) = BVal m t) := by
  intro m φ π_odd
  dsimp only [m, φ, π_odd]
  have hpref := (openChainPerm_isPerm hq hk hn).2
  have hprops := iSeq_props hq hk
  have hA : ∀ t < (q - 1) * q ^ (k - 1),
      rangeSum (fun j => 2 * openChainPerm (q ^ k) ((q - 1) * q ^ (k - 1)) n j + 1) 0 (2 * t + 1) = AVal (q ^ k) t := by
    intro t
    induction t with
    | zero =>
      intro h0
      simp only [rangeSum, AVal]
      rw [hpref 0 (by omega)]
      unfold unitPrefixVal; simp; omega
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have h1 : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
      rw [h1, rangeSum, rangeSum, hprev]
      simp only [Nat.zero_add]
      rw [hpref (2 * r + 1) (by omega), hpref (2 * r + 2) (by omega)]
      have hv1 : unitPrefixVal (q ^ k) (2 * r + 1) = q ^ k + 1 + iSeq (q ^ k) (r + 1) := by
        unfold unitPrefixVal
        have hne : (2 * r + 1 == 0) = false := by cases r <;> rfl
        have hodd : ((2 * r + 1) % 2 == 1) = true := by simp
        simp only [hne, hodd, Bool.false_eq_true, ↓reduceIte]
        have : (2 * r + 1) / 2 = r := by omega
        rw [this]
      have hv2 : unitPrefixVal (q ^ k) (2 * r + 2) = q ^ k - iSeq (q ^ k) r := by
        unfold unitPrefixVal
        have hne : (2 * r + 2 == 0) = false := by cases r <;> rfl
        have hev : ((2 * r + 2) % 2 == 1) = false := by simp
        simp only [hne, hev, Bool.false_eq_true, ↓reduceIte]
        have : (2 * r + 2) / 2 - 1 = r := by omega
        rw [this]
      rw [hv1, hv2]
      have hur := hprops.1 r
      unfold AVal
      rw [Nat.add_mul, Nat.one_mul]; omega
  refine ⟨hA, fun t ht => ?_⟩
  have hAt := hA t (by omega)
  have h1 : 2 * t + 2 = (2 * t + 1) + 1 := by omega
  rw [h1, rangeSum, hAt]
  simp only [Nat.zero_add]
  rw [hpref (2 * t + 1) (by omega)]
  have hv1 : unitPrefixVal (q ^ k) (2 * t + 1) = q ^ k + 1 + iSeq (q ^ k) (t + 1) := by
    unfold unitPrefixVal
    have hne : (2 * t + 1 == 0) = false := by cases t <;> rfl
    have hodd : ((2 * t + 1) % 2 == 1) = true := by simp
    simp only [hne, hodd, Bool.false_eq_true, ↓reduceIte]
    have : (2 * t + 1) / 2 = t := by omega
    rw [this]
  rw [hv1]
  have hstep := hprops.2.2.2.2.2.1 t
  rw [Nat.mul_add, Nat.mul_one] at hstep
  have hut := hprops.1 t
  unfold AVal BVal
  rw [hstep]
  have hle : 2 * iSeq (q ^ k) t ≤ q ^ k + q ^ k * eps (q ^ k) (iSeq (q ^ k) t) := by
    by_cases hbig : (q ^ k - 1) / 2 < iSeq (q ^ k) t
    · simp only [eps, hbig, ↓reduceIte, Nat.mul_one]; omega
    · simp only [eps, hbig, ↓reduceIte, Nat.mul_zero, Nat.add_zero]; omega
  have h2m : 2 * q ^ k * eps (q ^ k) (iSeq (q ^ k) t) = 2 * (q ^ k * eps (q ^ k) (iSeq (q ^ k) t)) := by ac_rfl
  rw [h2m]; omega

/-- Good-distance filters for same-parity (`AA`/`BB`) and cross-parity (`AB`/`BA`) runs. -/
def goodSame (q d : Nat) : Bool := d % (q - 1) != 0
def goodCross (q d : Nat) : Bool := d % (q - 1) != (q - 1) / 2

def runsAA (q φ : Nat) : List (Nat × Nat) :=
  (List.range φ).flatMap (fun t =>
    ((List.range (φ - (t + 1))).map (fun s => (t, t + 1 + s))).filter (fun p => goodSame q (p.2 - p.1)))

def runsBB (q φ : Nat) : List (Nat × Nat) :=
  (List.range (φ - 1)).flatMap (fun t =>
    ((List.range (φ - 1 - (t + 1))).map (fun s => (t, t + 1 + s))).filter (fun p => goodSame q (p.2 - p.1)))

def runsAB (q φ : Nat) : List (Nat × Nat) :=
  (List.range (φ - 1)).flatMap (fun t =>
    ((List.range (φ - 1 - t)).map (fun s => (t, t + s))).filter (fun p => goodCross q (p.2 - p.1)))

def runsBA (q φ : Nat) : List (Nat × Nat) :=
  (List.range (φ - 1)).flatMap (fun t =>
    ((List.range (φ - (t + 1))).map (fun s => (t, t + 1 + s))).filter (fun p => goodCross q (p.2 - p.1)))

def sumAA (m : Nat) (p : Nat × Nat) : Nat := AVal m p.2 - AVal m p.1
def sumBB (m : Nat) (p : Nat × Nat) : Nat := BVal m p.2 - BVal m p.1
def sumAB (m : Nat) (p : Nat × Nat) : Nat := BVal m p.2 - AVal m p.1
def sumBA (m : Nat) (p : Nat × Nat) : Nat := AVal m p.2 - BVal m p.1

/-- `goodSame` ensures `(-2)^d ≢ 1 (mod q)`; `goodCross` ensures `(-2)^d ≢ -1 (mod q)`. -/
private theorem goodSame_unit {q k d : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k)
    (hg : goodSame q d = true) :
    let m := q ^ k
    ¬(q ∣ ((m - 2) ^ d + m - 1)) := by
  intro m hqd
  dsimp only [m] at hqd ⊢
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm3 : 3 ≤ q ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hq_dvd_m : q ∣ q ^ k := by
    have : q ^ 1 ∣ q ^ k := ⟨q ^ (k - 1), by rw [← Nat.pow_add, Nat.add_sub_of_le hk]⟩
    rwa [Nat.pow_one] at this
  have hmod1 : ((q - 2) ^ d) % q = 1 := by
    have h1 : ((q ^ k - 2) ^ d + q ^ k - 1) % q = 0 := Nat.mod_eq_zero_of_dvd hqd
    have hpos : 1 ≤ (q ^ k - 2) ^ d := Nat.pow_pos (by omega)
    have hadd : (q ^ k - 2) ^ d + q ^ k = ((q ^ k - 2) ^ d + q ^ k - 1) + 1 := by omega
    have h2 : ((q ^ k - 2) ^ d) % q = 1 := by
      have hm0 : (q ^ k) % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd_m
      have hstep : ((q ^ k - 2) ^ d + q ^ k) % q = 1 := by
        rw [hadd, Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
      rw [Nat.add_mod, hm0, Nat.add_zero, Nat.mod_mod] at hstep; exact hstep
    have hbase : (q ^ k - 2) % q = (q - 2) % q := by
      have := sub_two_mod_pow (q := q) (by omega) (a := 1) (b := k) (by omega) hk
      rwa [Nat.pow_one] at this
    rw [← pow_mod_congr hbase]; exact h2
  have hdm := Nat.div_add_mod d (q - 1)
  have hrem : ((q - 2) ^ (d % (q - 1))) % q = 1 := by
    have h1 : ((q - 2) ^ ((q - 1) * (d / (q - 1)) + d % (q - 1))) % q = 1 := by rwa [hdm]
    have hpow1' : ((q - 2) ^ (q - 1)) % q = 1 % q :=
      hq.2.2.1.trans (Nat.mod_eq_of_lt (by omega : 1 < q)).symm
    rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, pow_mod_congr hpow1',
        Nat.one_pow, Nat.mod_eq_of_lt (a := 1) (by omega : 1 < q), Nat.one_mul, Nat.mod_mod] at h1
    exact h1
  have hne : d % (q - 1) ≠ 0 := by unfold goodSame at hg; simpa using hg
  have hlt := Nat.mod_lt d (by omega : 0 < q - 1)
  exact hq.2.2.2.1 (d % (q - 1)) (by omega) hlt hrem

theorem goodCross_unit {q k d : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k)
    (hg : goodCross q d = true) :
    let m := q ^ k
    ¬(q ∣ ((m - 2) ^ d + 1)) := by
  intro m hqd
  dsimp only [m] at hqd ⊢
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm3 : 3 ≤ q ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hq_dvd_m : q ∣ q ^ k := by
    have : q ^ 1 ∣ q ^ k := ⟨q ^ (k - 1), by rw [← Nat.pow_add, Nat.add_sub_of_le hk]⟩
    rwa [Nat.pow_one] at this
  have hq_odd : q % 2 = 1 := by
    by_cases hev : q % 2 = 0
    · exfalso; exact hq.1.2 2 (by omega) (by omega) hev
    · omega
  have hmod_neg1 : ((q - 2) ^ d) % q = q - 1 := by
    have h1 : ((q ^ k - 2) ^ d + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hqd
    have h2 : ((q ^ k - 2) ^ d) % q = q - 1 := by
      have hlt : ((q ^ k - 2) ^ d) % q < q := Nat.mod_lt _ (by omega)
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at h1
      by_cases hlt1 : ((q ^ k - 2) ^ d) % q + 1 < q
      · rw [Nat.mod_eq_of_lt hlt1] at h1; omega
      · omega
    have hbase : (q ^ k - 2) % q = (q - 2) % q := by
      have := sub_two_mod_pow (q := q) (by omega) (a := 1) (b := k) (by omega) hk
      rwa [Nat.pow_one] at this
    rw [← pow_mod_congr hbase]; exact h2
  have hhalf_q : ((q - 2) ^ ((q - 1) / 2)) % q = q - 1 := by
    have := (hensel_prim_root hq (k := 1) (by omega)).2.2
    simp only [Nat.pow_one, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at this
    exact this
  have hdm := Nat.div_add_mod d (q - 1)
  have hrem : ((q - 2) ^ (d % (q - 1))) % q = q - 1 := by
    have h1 : ((q - 2) ^ ((q - 1) * (d / (q - 1)) + d % (q - 1))) % q = q - 1 := by rwa [hdm]
    have hpow1' : ((q - 2) ^ (q - 1)) % q = 1 % q :=
      hq.2.2.1.trans (Nat.mod_eq_of_lt (by omega : 1 < q)).symm
    rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, pow_mod_congr hpow1',
        Nat.one_pow, Nat.mod_eq_of_lt (a := 1) (by omega : 1 < q), Nat.one_mul, Nat.mod_mod] at h1
    exact h1
  let r := d % (q - 1)
  have hr_lt : r < q - 1 := Nat.mod_lt d (by omega)
  have hr_ne0 : r ≠ 0 := by
    intro h0; simp only [r] at h0; rw [h0, Nat.pow_zero, Nat.mod_eq_of_lt (by omega)] at hrem; omega
  have hr_ne_half : r ≠ (q - 1) / 2 := by unfold goodCross at hg; simpa [r] using hg
  have h2r_mod : ((q - 2) ^ (2 * r)) % q = 1 := by
    rw [show 2 * r = r + r by omega, Nat.pow_add, Nat.mul_mod, hrem]
    have hsq : (q - 1) * (q - 1) = (q - 2) * q + 1 := by
      have hq1 : q = (q - 2) + 2 := by omega
      have hqm1 : q - 1 = (q - 2) + 1 := by omega
      calc (q - 1) * (q - 1) = ((q - 2) + 1) * ((q - 2) + 1) := by rw [hqm1]
        _ = (q - 2) * ((q - 2) + 2) + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        _ = (q - 2) * q + 1 := by rw [← hq1]
    rw [hsq, Nat.mul_comm (q - 2) q, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  by_cases hlt : 2 * r < q - 1
  · exact hq.2.2.2.1 (2 * r) (by omega) hlt h2r_mod
  · have hsub : ((q - 2) ^ (2 * r - (q - 1))) % q = 1 := by
      have hmul : ((q - 2) ^ (q - 1) * (q - 2) ^ (2 * r - (q - 1))) % q = 1 := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]; exact h2r_mod
      rw [Nat.mul_mod, hq.2.2.1, Nat.one_mul, Nat.mod_mod] at hmul; exact hmul
    exact hq.2.2.2.1 (2 * r - (q - 1)) (by omega) (by omega) hsub

/-- Modular cancellation: if `m = q^k` and `¬(q ∣ c)` and `m ∣ c * z`, then `m ∣ z`. -/
theorem pow_dvd_of_coprime_mul {q k c : Nat} (hq : PrimeNat q) (hnd : ¬(q ∣ c))
    {z : Int} (hd : ((q ^ k : Nat) : Int) ∣ (c : Int) * z) : ((q ^ k : Nat) : Int) ∣ z := by
  have hcop : Nat.Coprime (q ^ k) c := Nat.Coprime.pow_left k (primeNat_gcd_eq_one hq hnd)
  obtain ⟨u, hu⟩ := hd
  have hnat : q ^ k ∣ c * z.natAbs := by
    refine ⟨u.natAbs, ?_⟩
    have := congrArg Int.natAbs hu
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
    exact this
  have hzd : q ^ k ∣ z.natAbs := hcop.dvd_of_dvd_mul_left hnat
  obtain ⟨w, hw⟩ := hzd
  by_cases hz : 0 ≤ z
  · refine ⟨(w : Int), ?_⟩
    have : z = (z.natAbs : Int) := by omega
    rw [this, hw, Int.natCast_mul]
  · refine ⟨-(w : Int), ?_⟩
    have : z = -(z.natAbs : Int) := by omega
    rw [this, hw, Int.natCast_mul, Int.mul_neg]

/-- Exact `iSeq` shift identity: `iSeq m (t + d) ≡ iSeq m t * (m - 2)^d (mod m)`. -/
theorem iSeq_add_mod {m t d : Nat} :
    iSeq m (t + d) % m = (iSeq m t * (m - 2) ^ d) % m := by
  unfold iSeq
  rw [Nat.mod_mod, show t + d + 1 = (t + 1) + d by omega, Nat.pow_add, Nat.mul_mod]
  symm
  rw [Nat.mul_mod, Nat.mod_mod]

/-- **Lemmas 1′–2′ (Exact Injectivity + Parity Separation + Collision Classification).** -/
private theorem runs_mem_AA {q φ : Nat} {p : Nat × Nat} (hp : p ∈ runsAA q φ) :
    p.1 < p.2 ∧ p.2 < φ ∧ goodSame q (p.2 - p.1) = true := by
  unfold runsAA at hp
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range] at hp
  obtain ⟨t, ht, ⟨s, hs, rfl⟩, hg⟩ := hp
  exact ⟨by omega, by omega, hg⟩

private theorem runs_mem_BB {q φ : Nat} {p : Nat × Nat} (hp : p ∈ runsBB q φ) :
    p.1 < p.2 ∧ p.2 < φ - 1 ∧ goodSame q (p.2 - p.1) = true := by
  unfold runsBB at hp
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range] at hp
  obtain ⟨t, ht, ⟨s, hs, rfl⟩, hg⟩ := hp
  exact ⟨by omega, by omega, hg⟩

private theorem runs_mem_AB {q φ : Nat} {p : Nat × Nat} (hp : p ∈ runsAB q φ) :
    p.1 ≤ p.2 ∧ p.2 < φ - 1 ∧ goodCross q (p.2 - p.1) = true := by
  unfold runsAB at hp
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range] at hp
  obtain ⟨t, ht, ⟨s, hs, rfl⟩, hg⟩ := hp
  exact ⟨by omega, by omega, hg⟩

private theorem runs_mem_BA {q φ : Nat} {p : Nat × Nat} (hp : p ∈ runsBA q φ) :
    p.1 < p.2 ∧ p.1 < φ - 1 ∧ p.2 < φ ∧ goodCross q (p.2 - p.1) = true := by
  unfold runsBA at hp
  simp only [List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range] at hp
  obtain ⟨t, ht, ⟨s, hs, rfl⟩, hg⟩ := hp
  exact ⟨by omega, by omega, by omega, hg⟩

private theorem runs_nodup_pair (l1 : List Nat) (f : Nat → List (Nat × Nat))
    (h1 : l1.Nodup)
    (h2 : ∀ t ∈ l1, (f t).Nodup ∧ ∀ p ∈ f t, p.1 = t) :
    (l1.flatMap f).Nodup := by
  induction l1 with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    have ⟨ha, ht⟩ := List.nodup_cons.mp h1
    rw [List.flatMap_cons]
    apply list_nodup_append (h2 a (List.mem_cons_self ..)).1
      (ih ht (fun x hx => h2 x (List.mem_cons_of_mem _ hx)))
    intro p hp hmem
    obtain ⟨b, hb, hpb⟩ := List.mem_flatMap.mp hmem
    have hpa := (h2 a (List.mem_cons_self ..)).2 p hp
    have hpb1 := (h2 b (List.mem_cons_of_mem _ hb)).2 p hpb
    exact ha ((hpa.symm.trans hpb1) ▸ hb)

private theorem runsAA_nodup (q φ : Nat) : (runsAA q φ).Nodup := by
  unfold runsAA
  apply runs_nodup_pair _ _ List.nodup_range
  intro t _
  have haux : ∀ l : List Nat, l.Nodup → (l.map (fun s => (t, t + 1 + s))).Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a r ih =>
      intro hnd; have ⟨ha, hr⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, ih hr⟩
      intro hm; obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hm
      have : s = a := by injection hseq with _ h2; omega
      exact ha (this ▸ hs)
  refine ⟨list_nodup_filter _ (haux _ List.nodup_range), fun p hp => ?_⟩
  simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
  obtain ⟨⟨s, _, rfl⟩, _⟩ := hp; rfl

private theorem runsBB_nodup (q φ : Nat) : (runsBB q φ).Nodup := by
  unfold runsBB
  apply runs_nodup_pair _ _ List.nodup_range
  intro t _
  have haux : ∀ l : List Nat, l.Nodup → (l.map (fun s => (t, t + 1 + s))).Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a r ih =>
      intro hnd; have ⟨ha, hr⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, ih hr⟩
      intro hm; obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hm
      have : s = a := by injection hseq with _ h2; omega
      exact ha (this ▸ hs)
  refine ⟨list_nodup_filter _ (haux _ List.nodup_range), fun p hp => ?_⟩
  simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
  obtain ⟨⟨s, _, rfl⟩, _⟩ := hp; rfl

private theorem runsAB_nodup (q φ : Nat) : (runsAB q φ).Nodup := by
  unfold runsAB
  apply runs_nodup_pair _ _ List.nodup_range
  intro t _
  have haux : ∀ l : List Nat, l.Nodup → (l.map (fun s => (t, t + s))).Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a r ih =>
      intro hnd; have ⟨ha, hr⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, ih hr⟩
      intro hm; obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hm
      have : s = a := by injection hseq with _ h2; omega
      exact ha (this ▸ hs)
  refine ⟨list_nodup_filter _ (haux _ List.nodup_range), fun p hp => ?_⟩
  simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
  obtain ⟨⟨s, _, rfl⟩, _⟩ := hp; rfl

private theorem runsBA_nodup (q φ : Nat) : (runsBA q φ).Nodup := by
  unfold runsBA
  apply runs_nodup_pair _ _ List.nodup_range
  intro t _
  have haux : ∀ l : List Nat, l.Nodup → (l.map (fun s => (t, t + 1 + s))).Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a r ih =>
      intro hnd; have ⟨ha, hr⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, ih hr⟩
      intro hm; obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hm
      have : s = a := by injection hseq with _ h2; omega
      exact ha (this ▸ hs)
  refine ⟨list_nodup_filter _ (haux _ List.nodup_range), fun p hp => ?_⟩
  simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
  obtain ⟨⟨s, _, rfl⟩, _⟩ := hp; rfl

/-- Exact signed offset formulas for `sumAA`, `sumBB`, `sumAB`, `sumBA`. -/
private theorem sumAA_int {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) {t tp : Nat} (hlt : t < tp) :
    let m := q ^ k
    (sumAA m (t, tp) : Int) = ((tp - t : Nat) : Int) * (4 * (m : Int) + 4) +
      2 * ((iSeq m tp : Int) - (iSeq m t : Int)) ∧
    sumAA m (t, tp) % 2 = 0 := by
  intro m
  dsimp only [m]
  have hu1 := (iSeq_props hq hk).1 t
  have hu2 := (iSeq_props hq hk).1 tp
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm5 : 5 ≤ q ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hle : AVal (q ^ k) t ≤ AVal (q ^ k) tp := by
    unfold AVal
    have hmul : (t + 1) * (4 * q ^ k + 4) ≤ tp * (4 * q ^ k + 4) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  unfold sumAA
  have hint : ((AVal (q ^ k) tp - AVal (q ^ k) t : Nat) : Int) = (AVal (q ^ k) tp : Int) - (AVal (q ^ k) t : Int) := by omega
  have hd_mul : ((tp : Int) - (t : Int)) * (4 * ((q ^ k : Nat) : Int) + 4) =
      ((tp - t : Nat) : Int) * (4 * ((q ^ k : Nat) : Int) + 4) := by congr 1; omega
  have heq_int : (AVal (q ^ k) tp - AVal (q ^ k) t : Int) =
      ((tp - t : Nat) : Int) * (4 * ((q ^ k : Nat) : Int) + 4) +
      2 * ((iSeq (q ^ k) tp : Int) - (iSeq (q ^ k) t : Int)) := by
    unfold AVal
    have : ((tp * (4 * q ^ k + 4) : Nat) : Int) - ((t * (4 * q ^ k + 4) : Nat) : Int) =
        ((tp - t : Nat) : Int) * (4 * ((q ^ k : Nat) : Int) + 4) := by
      rw [Int.natCast_mul, Int.natCast_mul, ← Int.sub_mul]; exact hd_mul
    omega
  refine ⟨by rw [hint]; exact heq_int, ?_⟩
  have h2dvd : ((AVal (q ^ k) tp - AVal (q ^ k) t : Nat) : Int) % 2 = 0 := by
    rw [hint, heq_int]
    have e1 : ((tp - t : Nat) : Int) * (4 * ((q ^ k : Nat) : Int) + 4) =
        2 * (((tp - t : Nat) : Int) * (2 * ((q ^ k : Nat) : Int) + 2)) := by
      have h4 : (4 * ((q ^ k : Nat) : Int) + 4) = 2 * (2 * ((q ^ k : Nat) : Int) + 2) := by omega
      rw [h4, Int.mul_left_comm]
    rw [e1, ← Int.mul_add]; omega
  dsimp only
  have hmod_cast := Int.natCast_emod (AVal (q ^ k) tp - AVal (q ^ k) t) 2
  omega

private theorem sumBB_int {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) {t tp : Nat} (hlt : t < tp) :
    let m := q ^ k
    (sumBB m (t, tp) : Int) = ((tp - t : Nat) : Int) * (4 * (m : Int) + 4) +
      (2 * (m : Int) * (eps m (iSeq m tp) : Int) - 2 * (iSeq m tp : Int)) -
      (2 * (m : Int) * (eps m (iSeq m t) : Int) - 2 * (iSeq m t : Int)) ∧
    sumBB m (t, tp) % 2 = 0 := by
  intro m
  dsimp only [m]
  have hu1 := (iSeq_props hq hk).1 t
  have hu2 := (iSeq_props hq hk).1 tp
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm5 : 5 ≤ q ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hm_odd := pow_odd_of_prime hq k
  have heps_le : ∀ x, 1 ≤ x → x < q ^ k →
      -((q ^ k : Nat) : Int) < 2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) x : Int) - 2 * (x : Int) ∧
      2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) x : Int) - 2 * (x : Int) < ((q ^ k : Nat) : Int) := by
    intro x hx1 hxm
    by_cases h : (q ^ k - 1) / 2 < x <;>
      simp only [eps, h, ↓reduceIte, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.mul_zero] <;> omega
  have hb1 := heps_le _ hu1.1 hu1.2.1
  have hb2 := heps_le _ hu2.1 hu2.2.1
  have hmul : (t + 1) * (4 * q ^ k + 4) ≤ tp * (4 * q ^ k + 4) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hm1 : ((2 * q ^ k * eps (q ^ k) (iSeq (q ^ k) t) : Nat) : Int) =
      2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) t) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul]; rfl
  have hm2 : ((2 * q ^ k * eps (q ^ k) (iSeq (q ^ k) tp) : Nat) : Int) =
      2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) tp) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul]; rfl
  have h2m1 : 2 * iSeq (q ^ k) t ≤ t * (4 * q ^ k + 4) + 6 * q ^ k + 6 := by omega
  have h2m2 : 2 * iSeq (q ^ k) tp ≤ tp * (4 * q ^ k + 4) + 6 * q ^ k + 6 := by omega
  have hle : BVal (q ^ k) t ≤ BVal (q ^ k) tp := by
    unfold BVal
    have h1 : ((t * (4 * q ^ k + 4) + 6 * q ^ k + 6 - 2 * iSeq (q ^ k) t + 2 * q ^ k * eps (q ^ k) (iSeq (q ^ k) t) : Nat) : Int) ≤
        ((tp * (4 * q ^ k + 4) + 6 * q ^ k + 6 - 2 * iSeq (q ^ k) tp + 2 * q ^ k * eps (q ^ k) (iSeq (q ^ k) tp) : Nat) : Int) := by
      omega
    omega
  unfold sumBB
  have hint : ((BVal (q ^ k) tp - BVal (q ^ k) t : Nat) : Int) = (BVal (q ^ k) tp : Int) - (BVal (q ^ k) t : Int) := by omega
  have hd_mul : ((tp * (4 * q ^ k + 4) : Nat) : Int) - ((t * (4 * q ^ k + 4) : Nat) : Int) =
      ((tp - t : Nat) : Int) * (4 * ((q ^ k : Nat) : Int) + 4) := by
    rw [Int.natCast_mul, Int.natCast_mul, ← Int.sub_mul]; congr 1; omega
  have heq_int : ((BVal (q ^ k) tp - BVal (q ^ k) t : Nat) : Int) =
      ((tp - t : Nat) : Int) * (4 * ((q ^ k : Nat) : Int) + 4) +
      (2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) tp) : Int) - 2 * (iSeq (q ^ k) tp : Int)) -
      (2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) t) : Int) - 2 * (iSeq (q ^ k) t : Int)) := by
    rw [hint]; unfold BVal; omega
  refine ⟨heq_int, ?_⟩
  have h2dvd : ((BVal (q ^ k) tp - BVal (q ^ k) t : Nat) : Int) % 2 = 0 := by
    rw [heq_int]
    have e1 : ((tp - t : Nat) : Int) * (4 * ((q ^ k : Nat) : Int) + 4) =
        2 * (((tp - t : Nat) : Int) * (2 * ((q ^ k : Nat) : Int) + 2)) := by
      have h4 : (4 * ((q ^ k : Nat) : Int) + 4) = 2 * (2 * ((q ^ k : Nat) : Int) + 2) := by omega
      rw [h4, Int.mul_left_comm]
    have e2 : 2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) tp) : Int) =
        2 * (((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) tp) : Int)) := by rw [Int.mul_assoc]
    have e3 : 2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) t) : Int) =
        2 * (((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) t) : Int)) := by rw [Int.mul_assoc]
    rw [e1, e2, e3]; omega
  dsimp only
  have hmod_cast := Int.natCast_emod (BVal (q ^ k) tp - BVal (q ^ k) t) 2
  omega

private theorem sumAB_int {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) {t tp : Nat} (hle : t ≤ tp) :
    let m := q ^ k
    (sumAB m (t, tp) : Int) = ((tp - t : Nat) : Int) * (4 * (m : Int) + 4) +
      (4 * (m : Int) + 3 - 2 * (iSeq m t : Int) - 2 * (iSeq m tp : Int) +
       2 * (m : Int) * (eps m (iSeq m tp) : Int)) ∧
    sumAB m (t, tp) % 2 = 1 := by
  intro m
  dsimp only [m]
  have hu1 := (iSeq_props hq hk).1 t
  have hu2 := (iSeq_props hq hk).1 tp
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm5 : 5 ≤ q ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hmul : t * (4 * q ^ k + 4) ≤ tp * (4 * q ^ k + 4) := Nat.mul_le_mul_right _ hle
  have hABle : AVal (q ^ k) t ≤ BVal (q ^ k) tp := by
    unfold AVal BVal; omega
  unfold sumAB
  have hint : ((BVal (q ^ k) tp - AVal (q ^ k) t : Nat) : Int) = (BVal (q ^ k) tp : Int) - (AVal (q ^ k) t : Int) := by omega
  have hd_mul : ((tp * (4 * q ^ k + 4) : Nat) : Int) - ((t * (4 * q ^ k + 4) : Nat) : Int) =
      ((tp - t : Nat) : Int) * (4 * ((q ^ k : Nat) : Int) + 4) := by
    rw [Int.natCast_mul, Int.natCast_mul, ← Int.sub_mul]; congr 1; omega
  have hm2 : ((2 * q ^ k * eps (q ^ k) (iSeq (q ^ k) tp) : Nat) : Int) =
      2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) tp) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul]; rfl
  have h2m2 : 2 * iSeq (q ^ k) tp ≤ tp * (4 * q ^ k + 4) + 6 * q ^ k + 6 := by omega
  have heq_int : ((BVal (q ^ k) tp - AVal (q ^ k) t : Nat) : Int) =
      ((tp - t : Nat) : Int) * (4 * ((q ^ k : Nat) : Int) + 4) +
      (4 * ((q ^ k : Nat) : Int) + 3 - 2 * (iSeq (q ^ k) t : Int) - 2 * (iSeq (q ^ k) tp : Int) +
       2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) tp) : Int)) := by
    rw [hint]; unfold AVal BVal; omega
  refine ⟨heq_int, ?_⟩
  have h2mod : ((BVal (q ^ k) tp - AVal (q ^ k) t : Nat) : Int) % 2 = 1 := by
    rw [heq_int]
    have e1 : ((tp - t : Nat) : Int) * (4 * ((q ^ k : Nat) : Int) + 4) =
        2 * (((tp - t : Nat) : Int) * (2 * ((q ^ k : Nat) : Int) + 2)) := by
      have h4 : (4 * ((q ^ k : Nat) : Int) + 4) = 2 * (2 * ((q ^ k : Nat) : Int) + 2) := by omega
      rw [h4, Int.mul_left_comm]
    have e2 : 2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) tp) : Int) =
        2 * (((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) tp) : Int)) := by rw [Int.mul_assoc]
    rw [e1, e2]; omega
  dsimp only
  have hmod_cast := Int.natCast_emod (BVal (q ^ k) tp - AVal (q ^ k) t) 2
  omega

private theorem sumBA_int {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) {t tp : Nat} (hlt : t < tp) :
    let m := q ^ k
    (sumBA m (t, tp) : Int) = ((tp - t : Nat) : Int) * (4 * (m : Int) + 4) -
      (4 * (m : Int) + 3 - 2 * (iSeq m tp : Int) - 2 * (iSeq m t : Int) +
       2 * (m : Int) * (eps m (iSeq m t) : Int)) ∧
    sumBA m (t, tp) % 2 = 1 := by
  intro m
  dsimp only [m]
  have hu1 := (iSeq_props hq hk).1 t
  have hu2 := (iSeq_props hq hk).1 tp
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm5 : 5 ≤ q ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hm_odd := pow_odd_of_prime hq k
  have hmul : (t + 1) * (4 * q ^ k + 4) ≤ tp * (4 * q ^ k + 4) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hm1 : ((2 * q ^ k * eps (q ^ k) (iSeq (q ^ k) t) : Nat) : Int) =
      2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) t) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul]; rfl
  have heps_bd : 2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) t) : Int) - 2 * (iSeq (q ^ k) t : Int) < ((q ^ k : Nat) : Int) := by
    by_cases h : (q ^ k - 1) / 2 < iSeq (q ^ k) t <;>
      simp only [eps, h, ↓reduceIte, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.mul_zero] <;> omega
  have h2m1 : 2 * iSeq (q ^ k) t ≤ t * (4 * q ^ k + 4) + 6 * q ^ k + 6 := by omega
  have hBAle : BVal (q ^ k) t ≤ AVal (q ^ k) tp := by
    unfold AVal BVal
    by_cases h : (q ^ k - 1) / 2 < iSeq (q ^ k) t
    · simp only [eps, h, ↓reduceIte, Nat.mul_one]
      by_cases htp1 : tp = t + 1
      · subst htp1
        have hi_next : iSeq (q ^ k) (t + 1) = 2 * q ^ k - 2 * iSeq (q ^ k) t := by
          have h1 := iSeq_add_mod (m := q ^ k) (t := t) (d := 1)
          rw [Nat.mod_eq_of_lt hu2.2.1, Nat.pow_one] at h1
          have h2 : iSeq (q ^ k) t * (q ^ k - 2) = (iSeq (q ^ k) t - 2) * q ^ k + (2 * q ^ k - 2 * iSeq (q ^ k) t) := by
            have hge2 : 2 ≤ iSeq (q ^ k) t := by omega
            have hle_mq : 2 * q ^ k ≤ iSeq (q ^ k) t * q ^ k := Nat.mul_le_mul_right _ hge2
            have hmul_sub := Nat.mul_sub (iSeq (q ^ k) t) (q ^ k) 2
            have hsub_mul := Nat.sub_mul (iSeq (q ^ k) t) 2 (q ^ k)
            rw [Nat.mul_comm (iSeq (q ^ k) t) 2] at hmul_sub
            rw [hmul_sub, hsub_mul]; omega
          rw [h1, h2, Nat.mul_comm (iSeq (q ^ k) t - 2) (q ^ k), Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by omega)]
        rw [hi_next, Nat.add_mul, Nat.one_mul]; omega
      · have hmul2 : (t + 2) * (4 * q ^ k + 4) ≤ tp * (4 * q ^ k + 4) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at hmul2
        have h2c : 2 * (4 * q ^ k + 4) = 8 * q ^ k + 8 := by omega
        rw [h2c] at hmul2; omega
    · simp only [eps, h, ↓reduceIte, Nat.mul_zero]; omega
  unfold sumBA
  have hint : ((AVal (q ^ k) tp - BVal (q ^ k) t : Nat) : Int) = (AVal (q ^ k) tp : Int) - (BVal (q ^ k) t : Int) := by omega
  have hd_mul : ((tp * (4 * q ^ k + 4) : Nat) : Int) - ((t * (4 * q ^ k + 4) : Nat) : Int) =
      ((tp - t : Nat) : Int) * (4 * ((q ^ k : Nat) : Int) + 4) := by
    rw [Int.natCast_mul, Int.natCast_mul, ← Int.sub_mul]; congr 1; omega
  have heq_int : ((AVal (q ^ k) tp - BVal (q ^ k) t : Nat) : Int) =
      ((tp - t : Nat) : Int) * (4 * ((q ^ k : Nat) : Int) + 4) -
      (4 * ((q ^ k : Nat) : Int) + 3 - 2 * (iSeq (q ^ k) tp : Int) - 2 * (iSeq (q ^ k) t : Int) +
       2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) t) : Int)) := by
    rw [hint]; unfold AVal BVal; omega
  refine ⟨heq_int, ?_⟩
  have h2mod : ((AVal (q ^ k) tp - BVal (q ^ k) t : Nat) : Int) % 2 = 1 := by
    rw [heq_int]
    have e1 : ((tp - t : Nat) : Int) * (4 * ((q ^ k : Nat) : Int) + 4) =
        2 * (((tp - t : Nat) : Int) * (2 * ((q ^ k : Nat) : Int) + 2)) := by
      have h4 : (4 * ((q ^ k : Nat) : Int) + 4) = 2 * (2 * ((q ^ k : Nat) : Int) + 2) := by omega
      rw [h4, Int.mul_left_comm]
    have e2 : 2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) t) : Int) =
        2 * (((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) t) : Int)) := by rw [Int.mul_assoc]
    rw [e1, e2]; omega
  dsimp only
  have hmod_cast := Int.natCast_emod (AVal (q ^ k) tp - BVal (q ^ k) t) 2
  omega

/-- Helper: if `|diff| * (4*m + 4) < 4*m + 4`, then `d1 = d2`. -/
private theorem eq_of_mul_C_lt {m d1 d2 : Nat}
    (h1 : ((d1 : Int) - (d2 : Int)) * (4 * (m : Int) + 4) < 4 * (m : Int) + 4)
    (h2 : -((4 * (m : Int) + 4)) < ((d1 : Int) - (d2 : Int)) * (4 * (m : Int) + 4)) : d1 = d2 := by
  by_cases hlt : d1 < d2
  · have : ((d1 : Int) - (d2 : Int)) ≤ -1 := by omega
    have := Int.mul_le_mul_of_nonneg_right this (by omega : (0 : Int) ≤ 4 * (m : Int) + 4)
    omega
  · by_cases hgt : d2 < d1
    · have : (1 : Int) ≤ (d1 : Int) - (d2 : Int) := by omega
      have := Int.mul_le_mul_of_nonneg_right this (by omega : (0 : Int) ≤ 4 * (m : Int) + 4)
      omega
    · omega

/-- Exact `Int` modular congruences for `iSeq m (t + d) ∓ iSeq m t`. -/
private theorem iSeq_mul_dvd {m t d : Nat} :
    ((m : Int)) ∣ ((iSeq m (t + d) : Int) - (((m - 2) ^ d : Nat) : Int) * (iSeq m t : Int)) := by
  have h1 : (iSeq m (t + d)) % m = (iSeq m t * (m - 2) ^ d) % m := iSeq_add_mod
  have hdm1 : (iSeq m (t + d) : Int) = (m : Int) * ((iSeq m (t + d) / m : Nat) : Int) + ((iSeq m (t + d) % m : Nat) : Int) := by
    have := Nat.div_add_mod (iSeq m (t + d)) m
    have hc := congrArg (fun x : Nat => (x : Int)) this
    rw [Int.natCast_add, Int.natCast_mul] at hc; exact hc.symm
  have hdm2 : ((iSeq m t * (m - 2) ^ d : Nat) : Int) =
      (m : Int) * ((iSeq m t * (m - 2) ^ d / m : Nat) : Int) + (((iSeq m t * (m - 2) ^ d) % m : Nat) : Int) := by
    have := Nat.div_add_mod (iSeq m t * (m - 2) ^ d) m
    have hc := congrArg (fun x : Nat => (x : Int)) this
    rw [Int.natCast_add, Int.natCast_mul] at hc; exact hc.symm
  rw [h1] at hdm1
  rw [Int.natCast_mul, Int.mul_comm (iSeq m t : Int)] at hdm2
  refine ⟨((iSeq m (t + d) / m : Nat) : Int) - ((iSeq m t * (m - 2) ^ d / m : Nat) : Int), ?_⟩
  rw [Int.mul_sub]
  omega

private theorem iSeq_diff_mod_dvd {m t d : Nat} (hm : 1 ≤ m) :
    ((m : Int)) ∣ ((iSeq m (t + d) : Int) - (iSeq m t : Int) -
      (((m - 2) ^ d + m - 1 : Nat) : Int) * (iSeq m t : Int)) := by
  obtain ⟨k, hk⟩ := iSeq_mul_dvd (m := m) (t := t) (d := d)
  have hc : (((m - 2) ^ d + m - 1 : Nat) : Int) = (((m - 2) ^ d : Nat) : Int) + (m : Int) - 1 := by omega
  refine ⟨k - (iSeq m t : Int), ?_⟩
  rw [hc, Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_sub]
  omega

private theorem iSeq_sum_mod_dvd {m t d : Nat} :
    ((m : Int)) ∣ ((iSeq m (t + d) : Int) + (iSeq m t : Int) -
      (((m - 2) ^ d + 1 : Nat) : Int) * (iSeq m t : Int)) := by
  obtain ⟨k, hk⟩ := iSeq_mul_dvd (m := m) (t := t) (d := d)
  refine ⟨k, ?_⟩
  rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
  omega

/-- Injectivity of `sumAA`, `sumBB`, `sumAB`, `sumBA` on their respective run lists (Lemma 1′). -/
private theorem sumAA_inj {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k)
    {p1 p2 : Nat × Nat} (hp1 : p1 ∈ runsAA q ((q - 1) * q ^ (k - 1)))
    (hp2 : p2 ∈ runsAA q ((q - 1) * q ^ (k - 1)))
    (heq : sumAA (q ^ k) p1 = sumAA (q ^ k) p2) : p1 = p2 := by
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm5 : 5 ≤ q ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have h1 := runs_mem_AA hp1; have h2 := runs_mem_AA hp2
  have hs1 := (sumAA_int hq hk h1.1).1; have hs2 := (sumAA_int hq hk h2.1).1
  have hu := (iSeq_props hq hk).1
  have hint : (sumAA (q ^ k) p1 : Int) = (sumAA (q ^ k) p2 : Int) := congrArg (fun x : Nat => (x : Int)) heq
  rw [hs1, hs2] at hint
  have hd_eq : p1.2 - p1.1 = p2.2 - p2.1 := by
    apply eq_of_mul_C_lt (m := q ^ k)
    · rw [Int.sub_mul]; have := hu p1.1; have := hu p1.2; have := hu p2.1; have := hu p2.2; omega
    · rw [Int.sub_mul]; have := hu p1.1; have := hu p1.2; have := hu p2.1; have := hu p2.2; omega
  let d := p1.2 - p1.1
  have htp1 : p1.2 = p1.1 + d := by omega
  have htp2 : p2.2 = p2.1 + d := by omega
  have hid : (iSeq (q ^ k) (p1.1 + d) : Int) - (iSeq (q ^ k) p1.1 : Int) =
      (iSeq (q ^ k) (p2.1 + d) : Int) - (iSeq (q ^ k) p2.1 : Int) := by
    rw [hd_eq] at hint; rw [← htp1, ← htp2]; omega
  obtain ⟨u1, hu1⟩ := iSeq_diff_mod_dvd (m := q ^ k) (t := p1.1) (d := d) (by omega)
  obtain ⟨u2, hu2⟩ := iSeq_diff_mod_dvd (m := q ^ k) (t := p2.1) (d := d) (by omega)
  have hdvd : ((q ^ k : Nat) : Int) ∣
      ((((q ^ k - 2) ^ d + q ^ k - 1 : Nat) : Int)) * ((iSeq (q ^ k) p1.1 : Int) - (iSeq (q ^ k) p2.1 : Int)) := by
    refine ⟨u2 - u1, ?_⟩
    rw [Int.mul_sub, Int.mul_sub]; omega
  have hnd := goodSame_unit hq hk h1.2.2
  obtain ⟨w, hw⟩ := pow_dvd_of_coprime_mul hq.1 hnd hdvd
  have hu1' := hu p1.1; have hu2' := hu p2.1
  have his_eq : iSeq (q ^ k) p1.1 = iSeq (q ^ k) p2.1 := by
    have hlo : -(((q ^ k : Nat) : Int)) < (iSeq (q ^ k) p1.1 : Int) - (iSeq (q ^ k) p2.1 : Int) := by omega
    have hhi : (iSeq (q ^ k) p1.1 : Int) - (iSeq (q ^ k) p2.1 : Int) < ((q ^ k : Nat) : Int) := by omega
    rw [hw] at hlo hhi
    have hw0 : w = 0 := by
      by_cases hpos : 1 ≤ w
      · have := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ ((q ^ k : Nat) : Int)); omega
      · by_cases hneg : w ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hneg (by omega : (0 : Int) ≤ ((q ^ k : Nat) : Int)); omega
        · omega
    rw [hw0, Int.mul_zero] at hw; omega
  have ht1_eq := (iSeq_props hq hk).2.1 p1.1 p2.1 (by omega) (by omega) his_eq
  exact Prod.ext ht1_eq (by omega)

private theorem sumBB_inj {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k)
    {p1 p2 : Nat × Nat} (hp1 : p1 ∈ runsBB q ((q - 1) * q ^ (k - 1)))
    (hp2 : p2 ∈ runsBB q ((q - 1) * q ^ (k - 1)))
    (heq : sumBB (q ^ k) p1 = sumBB (q ^ k) p2) : p1 = p2 := by
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm5 : 5 ≤ q ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hm_odd := pow_odd_of_prime hq k
  have h1 := runs_mem_BB hp1; have h2 := runs_mem_BB hp2
  have hs1 := (sumBB_int hq hk h1.1).1; have hs2 := (sumBB_int hq hk h2.1).1
  have hu := (iSeq_props hq hk).1
  have heps_b : ∀ x, 1 ≤ x → x < q ^ k →
      -((q ^ k : Nat) : Int) < 2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) x : Int) - 2 * (x : Int) ∧
      2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) x : Int) - 2 * (x : Int) < ((q ^ k : Nat) : Int) := by
    intro x hx1 hxm
    by_cases h : (q ^ k - 1) / 2 < x <;>
      simp only [eps, h, ↓reduceIte, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.mul_zero] <;> omega
  have hb11 := heps_b _ (hu p1.1).1 (hu p1.1).2.1; have hb12 := heps_b _ (hu p1.2).1 (hu p1.2).2.1
  have hb21 := heps_b _ (hu p2.1).1 (hu p2.1).2.1; have hb22 := heps_b _ (hu p2.2).1 (hu p2.2).2.1
  have hint : (sumBB (q ^ k) p1 : Int) = (sumBB (q ^ k) p2 : Int) := congrArg (fun x : Nat => (x : Int)) heq
  rw [hs1, hs2] at hint
  have hd_eq : p1.2 - p1.1 = p2.2 - p2.1 := by
    apply eq_of_mul_C_lt (m := q ^ k)
    · rw [Int.sub_mul]; omega
    · rw [Int.sub_mul]; omega
  let d := p1.2 - p1.1
  have htp1 : p1.2 = p1.1 + d := by omega
  have htp2 : p2.2 = p2.1 + d := by omega
  rw [hd_eq] at hint
  have hid_mod : (((q ^ k : Nat) : Int)) ∣ (((iSeq (q ^ k) (p1.1 + d) : Int) - (iSeq (q ^ k) p1.1 : Int)) -
      ((iSeq (q ^ k) (p2.1 + d) : Int) - (iSeq (q ^ k) p2.1 : Int))) := by
    refine ⟨(eps (q ^ k) (iSeq (q ^ k) p1.2) : Int) - (eps (q ^ k) (iSeq (q ^ k) p1.1) : Int) -
      ((eps (q ^ k) (iSeq (q ^ k) p2.2) : Int) - (eps (q ^ k) (iSeq (q ^ k) p2.1) : Int)), ?_⟩
    rw [← htp1, ← htp2, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    simp only [Int.mul_assoc] at hint
    omega
  obtain ⟨u1, hu1⟩ := iSeq_diff_mod_dvd (m := q ^ k) (t := p1.1) (d := d) (by omega)
  obtain ⟨u2, hu2⟩ := iSeq_diff_mod_dvd (m := q ^ k) (t := p2.1) (d := d) (by omega)
  obtain ⟨u3, hu3⟩ := hid_mod
  have hdvd : ((q ^ k : Nat) : Int) ∣
      ((((q ^ k - 2) ^ d + q ^ k - 1 : Nat) : Int)) * ((iSeq (q ^ k) p1.1 : Int) - (iSeq (q ^ k) p2.1 : Int)) := by
    refine ⟨u3 + u2 - u1, ?_⟩
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add]; omega
  have hnd := goodSame_unit hq hk h1.2.2
  obtain ⟨w, hw⟩ := pow_dvd_of_coprime_mul hq.1 hnd hdvd
  have hu1' := hu p1.1; have hu2' := hu p2.1
  have his_eq : iSeq (q ^ k) p1.1 = iSeq (q ^ k) p2.1 := by
    have hlo : -(((q ^ k : Nat) : Int)) < (iSeq (q ^ k) p1.1 : Int) - (iSeq (q ^ k) p2.1 : Int) := by omega
    have hhi : (iSeq (q ^ k) p1.1 : Int) - (iSeq (q ^ k) p2.1 : Int) < ((q ^ k : Nat) : Int) := by omega
    rw [hw] at hlo hhi
    have hw0 : w = 0 := by
      by_cases hpos : 1 ≤ w
      · have := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ ((q ^ k : Nat) : Int)); omega
      · by_cases hneg : w ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hneg (by omega : (0 : Int) ≤ ((q ^ k : Nat) : Int)); omega
        · omega
    rw [hw0, Int.mul_zero] at hw; omega
  have ht1_eq := (iSeq_props hq hk).2.1 p1.1 p2.1 (by omega) (by omega) his_eq
  exact Prod.ext ht1_eq (by omega)

private theorem gAB_bounds {m x y : Nat} (hm : 5 ≤ m) (hm_odd : m % 2 = 1) (hx1 : 1 ≤ x) (hxm : x < m)
    (hy1 : 1 ≤ y) (hym : y < m) :
    (m : Int) + 6 ≤ 4 * (m : Int) + 3 - 2 * (x : Int) - 2 * (y : Int) + 2 * (m : Int) * (eps m y : Int) ∧
    4 * (m : Int) + 3 - 2 * (x : Int) - 2 * (y : Int) + 2 * (m : Int) * (eps m y : Int) ≤ 5 * (m : Int) := by
  by_cases h : (m - 1) / 2 < y <;>
    simp only [eps, h, ↓reduceIte, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.mul_zero] <;> omega

private theorem sumAB_inj {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k)
    {p1 p2 : Nat × Nat} (hp1 : p1 ∈ runsAB q ((q - 1) * q ^ (k - 1)))
    (hp2 : p2 ∈ runsAB q ((q - 1) * q ^ (k - 1)))
    (heq : sumAB (q ^ k) p1 = sumAB (q ^ k) p2) : p1 = p2 := by
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm5 : 5 ≤ q ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hm_odd := pow_odd_of_prime hq k
  have h1 := runs_mem_AB hp1; have h2 := runs_mem_AB hp2
  have hs1 := (sumAB_int hq hk h1.1).1; have hs2 := (sumAB_int hq hk h2.1).1
  have hu := (iSeq_props hq hk).1
  have gb1 := gAB_bounds hm5 hm_odd (hu p1.1).1 (hu p1.1).2.1 (hu p1.2).1 (hu p1.2).2.1
  have gb2 := gAB_bounds hm5 hm_odd (hu p2.1).1 (hu p2.1).2.1 (hu p2.2).1 (hu p2.2).2.1
  have hint : (sumAB (q ^ k) p1 : Int) = (sumAB (q ^ k) p2 : Int) := congrArg (fun x : Nat => (x : Int)) heq
  rw [hs1, hs2] at hint
  have hd_eq : p1.2 - p1.1 = p2.2 - p2.1 := by
    apply eq_of_mul_C_lt (m := q ^ k)
    · rw [Int.sub_mul]; omega
    · rw [Int.sub_mul]; omega
  let d := p1.2 - p1.1
  have htp1 : p1.2 = p1.1 + d := by omega
  have htp2 : p2.2 = p2.1 + d := by omega
  rw [hd_eq] at hint
  have hid_mod : (((q ^ k : Nat) : Int)) ∣ (((iSeq (q ^ k) (p1.1 + d) : Int) + (iSeq (q ^ k) p1.1 : Int)) -
      ((iSeq (q ^ k) (p2.1 + d) : Int) + (iSeq (q ^ k) p2.1 : Int))) := by
    refine ⟨(eps (q ^ k) (iSeq (q ^ k) p1.2) : Int) - (eps (q ^ k) (iSeq (q ^ k) p2.2) : Int), ?_⟩
    rw [← htp1, ← htp2, Int.mul_sub]
    simp only [Int.mul_assoc] at hint; omega
  obtain ⟨u1, hu1⟩ := iSeq_sum_mod_dvd (m := q ^ k) (t := p1.1) (d := d)
  obtain ⟨u2, hu2⟩ := iSeq_sum_mod_dvd (m := q ^ k) (t := p2.1) (d := d)
  obtain ⟨u3, hu3⟩ := hid_mod
  have hdvd : ((q ^ k : Nat) : Int) ∣
      ((((q ^ k - 2) ^ d + 1 : Nat) : Int)) * ((iSeq (q ^ k) p1.1 : Int) - (iSeq (q ^ k) p2.1 : Int)) := by
    refine ⟨u3 + u2 - u1, ?_⟩
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add]; omega
  have hnd := goodCross_unit hq hk h1.2.2
  obtain ⟨w, hw⟩ := pow_dvd_of_coprime_mul hq.1 hnd hdvd
  have hu1' := hu p1.1; have hu2' := hu p2.1
  have his_eq : iSeq (q ^ k) p1.1 = iSeq (q ^ k) p2.1 := by
    have hlo : -(((q ^ k : Nat) : Int)) < (iSeq (q ^ k) p1.1 : Int) - (iSeq (q ^ k) p2.1 : Int) := by omega
    have hhi : (iSeq (q ^ k) p1.1 : Int) - (iSeq (q ^ k) p2.1 : Int) < ((q ^ k : Nat) : Int) := by omega
    rw [hw] at hlo hhi
    have hw0 : w = 0 := by
      by_cases hpos : 1 ≤ w
      · have := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ ((q ^ k : Nat) : Int)); omega
      · by_cases hneg : w ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hneg (by omega : (0 : Int) ≤ ((q ^ k : Nat) : Int)); omega
        · omega
    rw [hw0, Int.mul_zero] at hw; omega
  have ht1_eq := (iSeq_props hq hk).2.1 p1.1 p2.1 (by omega) (by omega) his_eq
  exact Prod.ext ht1_eq (by omega)

private theorem sumBA_inj {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k)
    {p1 p2 : Nat × Nat} (hp1 : p1 ∈ runsBA q ((q - 1) * q ^ (k - 1)))
    (hp2 : p2 ∈ runsBA q ((q - 1) * q ^ (k - 1)))
    (heq : sumBA (q ^ k) p1 = sumBA (q ^ k) p2) : p1 = p2 := by
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm5 : 5 ≤ q ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hm_odd := pow_odd_of_prime hq k
  have h1 := runs_mem_BA hp1; have h2 := runs_mem_BA hp2
  have hs1 := (sumBA_int hq hk h1.1).1; have hs2 := (sumBA_int hq hk h2.1).1
  have hu := (iSeq_props hq hk).1
  have gb1 := gAB_bounds hm5 hm_odd (hu p1.2).1 (hu p1.2).2.1 (hu p1.1).1 (hu p1.1).2.1
  have gb2 := gAB_bounds hm5 hm_odd (hu p2.2).1 (hu p2.2).2.1 (hu p2.1).1 (hu p2.1).2.1
  have hint : (sumBA (q ^ k) p1 : Int) = (sumBA (q ^ k) p2 : Int) := congrArg (fun x : Nat => (x : Int)) heq
  rw [hs1, hs2] at hint
  have hd_eq : p1.2 - p1.1 = p2.2 - p2.1 := by
    apply eq_of_mul_C_lt (m := q ^ k)
    · rw [Int.sub_mul]; omega
    · rw [Int.sub_mul]; omega
  let d := p1.2 - p1.1
  have htp1 : p1.2 = p1.1 + d := by omega
  have htp2 : p2.2 = p2.1 + d := by omega
  rw [hd_eq] at hint
  have hid_mod : (((q ^ k : Nat) : Int)) ∣ (((iSeq (q ^ k) (p1.1 + d) : Int) + (iSeq (q ^ k) p1.1 : Int)) -
      ((iSeq (q ^ k) (p2.1 + d) : Int) + (iSeq (q ^ k) p2.1 : Int))) := by
    refine ⟨(eps (q ^ k) (iSeq (q ^ k) p1.1) : Int) - (eps (q ^ k) (iSeq (q ^ k) p2.1) : Int), ?_⟩
    rw [← htp1, ← htp2, Int.mul_sub]
    simp only [Int.mul_assoc] at hint; omega
  obtain ⟨u1, hu1⟩ := iSeq_sum_mod_dvd (m := q ^ k) (t := p1.1) (d := d)
  obtain ⟨u2, hu2⟩ := iSeq_sum_mod_dvd (m := q ^ k) (t := p2.1) (d := d)
  obtain ⟨u3, hu3⟩ := hid_mod
  have hdvd : ((q ^ k : Nat) : Int) ∣
      ((((q ^ k - 2) ^ d + 1 : Nat) : Int)) * ((iSeq (q ^ k) p1.1 : Int) - (iSeq (q ^ k) p2.1 : Int)) := by
    refine ⟨u3 + u2 - u1, ?_⟩
    rw [Int.mul_sub, Int.mul_sub, Int.mul_add]; omega
  have hnd := goodCross_unit hq hk h1.2.2.2
  obtain ⟨w, hw⟩ := pow_dvd_of_coprime_mul hq.1 hnd hdvd
  have hu1' := hu p1.1; have hu2' := hu p2.1
  have his_eq : iSeq (q ^ k) p1.1 = iSeq (q ^ k) p2.1 := by
    have hlo : -(((q ^ k : Nat) : Int)) < (iSeq (q ^ k) p1.1 : Int) - (iSeq (q ^ k) p2.1 : Int) := by omega
    have hhi : (iSeq (q ^ k) p1.1 : Int) - (iSeq (q ^ k) p2.1 : Int) < ((q ^ k : Nat) : Int) := by omega
    rw [hw] at hlo hhi
    have hw0 : w = 0 := by
      by_cases hpos : 1 ≤ w
      · have := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ ((q ^ k : Nat) : Int)); omega
      · by_cases hneg : w ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hneg (by omega : (0 : Int) ≤ ((q ^ k : Nat) : Int)); omega
        · omega
    rw [hw0, Int.mul_zero] at hw; omega
  have ht1_eq := (iSeq_props hq hk).2.1 p1.1 p2.1 (by omega) (by omega) his_eq
  exact Prod.ext ht1_eq (by omega)

/-- Pigeonhole length inequality for injective maps between `Nodup` lists. -/
theorem nodup_len_le_of_inj {α β : Type} [DecidableEq β]
    {l1 : List α} {l2 : List β} (f : α → β)
    (hnd1 : l1.Nodup) (hinj : ∀ a ∈ l1, ∀ b ∈ l1, f a = f b → a = b)
    (hsub : ∀ a ∈ l1, f a ∈ l2) : l1.length ≤ l2.length := by
  have hnd_map : (l1.map f).Nodup := by
    have haux : ∀ l : List α, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by
      intro l; induction l with
      | nil => intros; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd hi
        have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih hxs (fun a ha b hb => hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
        intro hm; obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
        have := hi y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hyx
        exact hx (this ▸ hy)
    exact haux l1 hnd1 hinj
  have hsub_map : ∀ y ∈ l1.map f, y ∈ l2 := by
    intro y hy; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact hsub a ha
  have haux2 : ∀ (a b : List β), a.Nodup → (∀ y ∈ a, y ∈ b) → a.length ≤ b.length := by
    intro a; induction a with
    | nil => intros; exact Nat.zero_le _
    | cons x xs ih =>
      intro b hnd hs
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      have hxb := hs x (List.mem_cons_self ..)
      have hs' : ∀ z ∈ xs, z ∈ b.erase x := fun z hz =>
        E34OE.mem_erase_of_ne (hs z (List.mem_cons_of_mem _ hz)) (fun heq => hx (heq ▸ hz))
      have hle := ih (b.erase x) hxs hs'
      have hel := E34OE.length_erase_lt hxb
      simp only [List.length_cons]; omega
  rw [← List.length_map (f := f)]
  exact haux2 (l1.map f) l2 hnd_map hsub_map

/-- `K1_half q k` = count of `t < φ/2` with `i_t > (m - 1) / 2`. -/
def K1_half (q k : Nat) : Nat :=
  let m := q ^ k
  let φ := (q - 1) * q ^ (k - 1)
  ((List.range (φ / 2)).filter (fun t => decide ((m - 1) / 2 < iSeq m t))).length

/-- **Exact `N_E` bound (Lemma 2′ even collisions):**
    Every `BB` run colliding with `AA` has `t2 = (t1 + φ/2) % φ` and `eps(i_{t2}) = eps(i_{tp2})`,
    giving `N_E ≤ K0² + K1²` where `K1 = K1_half q k`, `K0 = φ / 2 - K1`! -/
private theorem coll_BB_bound {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    let K1 := K1_half q k
    let K0 := φ / 2 - K1
    ((runsBB q φ).filter (fun p => (runsAA q φ |>.map (sumAA m)).contains (sumBB m p))).length ≤
      K0 * K0 + K1 * K1 := by
  intro m φ K1 K0
  dsimp only [m, φ, K1, K0]
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm5 : 5 ≤ q ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hq_odd : q % 2 = 1 := by
    by_cases hev : q % 2 = 0
    · exfalso; exact hq.1.2 2 (by omega) (by omega) hev
    · omega
  have hm_odd : (q ^ k) % 2 = 1 := by
    have hpow_odd : ∀ e, (q ^ e) % 2 = 1 := by
      intro e; induction e with | zero => simp | succ r ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hq_odd]
    exact hpow_odd k
  have hφ_even : 2 * (((q - 1) * q ^ (k - 1)) / 2) = (q - 1) * q ^ (k - 1) := by
    have : 2 ∣ (q - 1) := by omega
    obtain ⟨u, hu⟩ := this
    have : (q - 1) * q ^ (k - 1) = 2 * (u * q ^ (k - 1)) := by rw [hu, Nat.mul_assoc]
    omega
  have hprops := iSeq_props hq hk
  have heps_ant : ∀ t, eps (q ^ k) (q ^ k - iSeq (q ^ k) t) = 1 - eps (q ^ k) (iSeq (q ^ k) t) := by
    intro t; have hu := hprops.1 t
    by_cases h1 : (q ^ k - 1) / 2 < q ^ k - iSeq (q ^ k) t <;>
    by_cases h2 : (q ^ k - 1) / 2 < iSeq (q ^ k) t <;>
      simp only [eps, h1, h2, ↓reduceIte] <;> omega
  let half0 := (List.range (((q - 1) * q ^ (k - 1)) / 2)).filter (fun t => !decide ((q ^ k - 1) / 2 < iSeq (q ^ k) t))
  let half1 := (List.range (((q - 1) * q ^ (k - 1)) / 2)).filter (fun t => decide ((q ^ k - 1) / 2 < iSeq (q ^ k) t))
  have hlen_half1 : half1.length = K1_half q k := rfl
  have hlen_half0 : half0.length = ((q - 1) * q ^ (k - 1)) / 2 - K1_half q k := by
    have hpart : ∀ l : List Nat, (l.filter (fun t => !decide ((q ^ k - 1) / 2 < iSeq (q ^ k) t))).length +
        (l.filter (fun t => decide ((q ^ k - 1) / 2 < iSeq (q ^ k) t))).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a r ih =>
        simp only [List.filter_cons, List.length_cons]
        cases decide ((q ^ k - 1) / 2 < iSeq (q ^ k) a) <;> simp <;> omega
    have := hpart (List.range (((q - 1) * q ^ (k - 1)) / 2))
    rw [List.length_range] at this
    change half0.length + K1_half q k = ((q - 1) * q ^ (k - 1)) / 2 at this
    omega
  let sq0 := half0.flatMap (fun a => half0.map (fun b => (a, b)))
  let sq1 := half1.flatMap (fun a => half1.map (fun b => (a, b)))
  let tgt := sq0 ++ sq1
  have htgt_len : tgt.length =
      (((q - 1) * q ^ (k - 1)) / 2 - K1_half q k) * (((q - 1) * q ^ (k - 1)) / 2 - K1_half q k) +
      K1_half q k * K1_half q k := by
    have hfl_len : ∀ (l : List Nat), (l.flatMap (fun a => l.map (fun b => (a, b)))).length = l.length * l.length := by
      intro l
      have haux : ∀ l1 : List Nat, (l1.flatMap (fun a => l.map (fun b => (a, b)))).length = l1.length * l.length := by
        intro l1; induction l1 with
        | nil => simp
        | cons _ t ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact haux l
    simp only [tgt, sq0, sq1, List.length_append, hfl_len, hlen_half0, hlen_half1]
  let enc : Nat × Nat → Nat × Nat := fun p =>
    if p.2 < ((q - 1) * q ^ (k - 1)) / 2 then (p.1, p.2)
    else (p.2 - ((q - 1) * q ^ (k - 1)) / 2, p.1 - ((q - 1) * q ^ (k - 1)) / 2)
  -- Shared collision deduction helper:
  have hcoll_info : ∀ p,
      p ∈ (runsBB q ((q - 1) * q ^ (k - 1))).filter
        (fun p => (runsAA q ((q - 1) * q ^ (k - 1)) |>.map (sumAA (q ^ k))).contains (sumBB (q ^ k) p)) →
      ((p.2 < ((q - 1) * q ^ (k - 1)) / 2) ∨ (((q - 1) * q ^ (k - 1)) / 2 ≤ p.1)) ∧
      eps (q ^ k) (iSeq (q ^ k) p.2) = eps (q ^ k) (iSeq (q ^ k) p.1) := by
    intro p hp
    have hp_bb := runs_mem_BB (List.mem_filter.mp hp).1
    have hcont := List.elem_iff.mp (List.mem_filter.mp hp).2
    obtain ⟨p1, hp1_aa, hsum_eq⟩ := List.mem_map.mp hcont
    have hp1 := runs_mem_AA hp1_aa
    have hs1 := (sumAA_int hq hk hp1.1).1
    have hs2 := (sumBB_int hq hk hp_bb.1).1
    have hu := hprops.1
    have heps_b : ∀ x, 1 ≤ x → x < q ^ k →
        -((q ^ k : Nat) : Int) < 2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) x : Int) - 2 * (x : Int) ∧
        2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) x : Int) - 2 * (x : Int) < ((q ^ k : Nat) : Int) := by
      intro x hx1 hxm
      by_cases h : (q ^ k - 1) / 2 < x <;>
        simp only [eps, h, ↓reduceIte, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.mul_zero] <;> omega
    have hb1 := heps_b _ (hu p.1).1 (hu p.1).2.1
    have hb2 := heps_b _ (hu p.2).1 (hu p.2).2.1
    have hint : (sumAA (q ^ k) p1 : Int) = (sumBB (q ^ k) p : Int) := congrArg (fun x : Nat => (x : Int)) hsum_eq
    rw [hs1, hs2] at hint
    have hd_eq : p1.2 - p1.1 = p.2 - p.1 := by
      apply eq_of_mul_C_lt (m := q ^ k)
      · rw [Int.sub_mul]; have := hu p1.1; have := hu p1.2; omega
      · rw [Int.sub_mul]; have := hu p1.1; have := hu p1.2; omega
    let d := p1.2 - p1.1
    have htp1 : p1.2 = p1.1 + d := by omega
    have htp2 : p.2 = p.1 + d := by omega
    rw [hd_eq] at hint
    have hid_mod : (((q ^ k : Nat) : Int)) ∣ (((iSeq (q ^ k) (p1.1 + d) : Int) - (iSeq (q ^ k) p1.1 : Int)) +
        ((iSeq (q ^ k) (p.1 + d) : Int) - (iSeq (q ^ k) p.1 : Int))) := by
      refine ⟨(eps (q ^ k) (iSeq (q ^ k) p.2) : Int) - (eps (q ^ k) (iSeq (q ^ k) p.1) : Int), ?_⟩
      rw [← htp1, ← htp2, Int.mul_sub]
      simp only [Int.mul_assoc] at hint; omega
    obtain ⟨u1, hu1⟩ := iSeq_diff_mod_dvd (m := q ^ k) (t := p1.1) (d := d) (by omega)
    obtain ⟨u2, hu2⟩ := iSeq_diff_mod_dvd (m := q ^ k) (t := p.1) (d := d) (by omega)
    obtain ⟨u3, hu3⟩ := hid_mod
    have hdvd : ((q ^ k : Nat) : Int) ∣
        ((((q ^ k - 2) ^ d + q ^ k - 1 : Nat) : Int)) * ((iSeq (q ^ k) p1.1 : Int) + (iSeq (q ^ k) p.1 : Int)) := by
      refine ⟨u3 - u1 - u2, ?_⟩
      rw [Int.mul_add, Int.mul_sub, Int.mul_sub]; omega
    have hnd := goodSame_unit hq hk hp1.2.2
    obtain ⟨w, hw⟩ := pow_dvd_of_coprime_mul hq.1 hnd hdvd
    have hu1' := hu p1.1; have hu2' := hu p.1
    have hsum_m : iSeq (q ^ k) p1.1 + iSeq (q ^ k) p.1 = q ^ k := by
      have hlo : (0 : Int) < (iSeq (q ^ k) p1.1 : Int) + (iSeq (q ^ k) p.1 : Int) := by omega
      have hhi : (iSeq (q ^ k) p1.1 : Int) + (iSeq (q ^ k) p.1 : Int) < 2 * ((q ^ k : Nat) : Int) := by omega
      rw [hw] at hlo hhi
      have hw1 : w = 1 := by
        by_cases h0 : w ≤ 0
        · have := Int.mul_le_mul_of_nonneg_left h0 (by omega : (0 : Int) ≤ ((q ^ k : Nat) : Int)); omega
        · by_cases h2 : 2 ≤ w
          · have := Int.mul_le_mul_of_nonneg_left h2 (by omega : (0 : Int) ≤ ((q ^ k : Nat) : Int)); omega
          · omega
      rw [hw1, Int.mul_one] at hw; omega
    have hhalf_and_m2 : ((p.2 < ((q - 1) * q ^ (k - 1)) / 2) ∨ (((q - 1) * q ^ (k - 1)) / 2 ≤ p.1)) ∧
        iSeq (q ^ k) p1.2 + iSeq (q ^ k) p.2 = q ^ k := by
      by_cases hp1_lo : p.1 < ((q - 1) * q ^ (k - 1)) / 2
      · have hp1_eq : p1.1 = p.1 + ((q - 1) * q ^ (k - 1)) / 2 :=
          hprops.2.1 p1.1 (p.1 + ((q - 1) * q ^ (k - 1)) / 2) (by omega) (by omega) (by rw [hprops.2.2.2.2.2.2]; omega)
        have hp2_eq : p1.2 = p.2 + ((q - 1) * q ^ (k - 1)) / 2 := by omega
        refine ⟨Or.inl (by omega), ?_⟩
        rw [hp2_eq, hprops.2.2.2.2.2.2]; have := hu p.2; omega
      · have hsub_eq : iSeq (q ^ k) (p.1 - ((q - 1) * q ^ (k - 1)) / 2) = iSeq (q ^ k) p1.1 := by
          have ha := hprops.2.2.2.2.2.2 (p.1 - ((q - 1) * q ^ (k - 1)) / 2)
          rw [Nat.sub_add_cancel (by omega)] at ha
          have := hu (p.1 - ((q - 1) * q ^ (k - 1)) / 2); omega
        have hp1_eq : p1.1 = p.1 - ((q - 1) * q ^ (k - 1)) / 2 :=
          (hprops.2.1 _ _ (by omega) (by omega) hsub_eq).symm
        have hp2_eq : p.2 = p1.2 + ((q - 1) * q ^ (k - 1)) / 2 := by omega
        refine ⟨Or.inr (by omega), ?_⟩
        rw [hp2_eq, hprops.2.2.2.2.2.2]; have := hu p1.2; omega
    have heps_eq : eps (q ^ k) (iSeq (q ^ k) p.2) = eps (q ^ k) (iSeq (q ^ k) p.1) := by
      have hm_eq : 2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) p.2) : Int) =
          2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) p.1) : Int) := by
        have := hhalf_and_m2.2; omega
      by_cases h1 : (q ^ k - 1) / 2 < iSeq (q ^ k) p.2 <;>
      by_cases h2 : (q ^ k - 1) / 2 < iSeq (q ^ k) p.1 <;>
        simp only [eps, h1, h2, ↓reduceIte, Int.natCast_one, Int.natCast_zero, Int.mul_one, Int.mul_zero] at hm_eq ⊢ <;> omega
    exact ⟨hhalf_and_m2.1, heps_eq⟩
  rw [← htgt_len]
  apply nodup_len_le_of_inj enc (list_nodup_filter _ (runsBB_nodup q ((q - 1) * q ^ (k - 1))))
  · intro a ha b hb heq
    have ha_bb := runs_mem_BB (List.mem_filter.mp ha).1
    have hb_bb := runs_mem_BB (List.mem_filter.mp hb).1
    rcases (hcoll_info a ha).1 with ha1 | ha2
    · rcases (hcoll_info b hb).1 with hb1 | hb2
      · simp only [enc, ha1, hb1, ↓reduceIte] at heq; exact heq
      · have hnb : ¬(b.2 < ((q - 1) * q ^ (k - 1)) / 2) := by omega
        simp only [enc, ha1, hnb, ↓reduceIte] at heq
        injection heq with h1 h2; omega
    · have hna : ¬(a.2 < ((q - 1) * q ^ (k - 1)) / 2) := by omega
      rcases (hcoll_info b hb).1 with hb1 | hb2
      · simp only [enc, hna, hb1, ↓reduceIte] at heq
        injection heq with h1 h2; omega
      · have hnb : ¬(b.2 < ((q - 1) * q ^ (k - 1)) / 2) := by omega
        simp only [enc, hna, hnb, ↓reduceIte] at heq
        injection heq with h1 h2; exact Prod.ext (by omega) (by omega)
  · intro p hp
    have hp_bb := runs_mem_BB (List.mem_filter.mp hp).1
    obtain ⟨hhalf, heps_eq⟩ := hcoll_info p hp
    rcases hhalf with hp2_lo | hp1_hi
    · simp only [enc, hp2_lo, ↓reduceIte]
      by_cases hbig : (q ^ k - 1) / 2 < iSeq (q ^ k) p.1
      · have hbig2 : (q ^ k - 1) / 2 < iSeq (q ^ k) p.2 := by
          by_cases h2 : (q ^ k - 1) / 2 < iSeq (q ^ k) p.2
          · exact h2
          · simp only [eps, hbig, h2, ↓reduceIte] at heps_eq; omega
        rw [List.mem_append]; right
        simp only [sq1, half1, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
        exact ⟨p.1, ⟨by omega, by simp [hbig]⟩, p.2, ⟨hp2_lo, by simp [hbig2]⟩, rfl⟩
      · have hbig2 : ¬((q ^ k - 1) / 2 < iSeq (q ^ k) p.2) := by
          by_cases h2 : (q ^ k - 1) / 2 < iSeq (q ^ k) p.2
          · simp only [eps, hbig, h2, ↓reduceIte] at heps_eq; omega
          · exact h2
        rw [List.mem_append]; left
        simp only [sq0, half0, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
        exact ⟨p.1, ⟨by omega, by simp [hbig]⟩, p.2, ⟨hp2_lo, by simp [hbig2]⟩, rfl⟩
    · have hnp2 : ¬(p.2 < ((q - 1) * q ^ (k - 1)) / 2) := by omega
      simp only [enc, hnp2, ↓reduceIte]
      have ha_ant : iSeq (q ^ k) p.1 = q ^ k - iSeq (q ^ k) (p.1 - ((q - 1) * q ^ (k - 1)) / 2) := by
        have := hprops.2.2.2.2.2.2 (p.1 - ((q - 1) * q ^ (k - 1)) / 2); rwa [Nat.sub_add_cancel (by omega)] at this
      have hb_ant : iSeq (q ^ k) p.2 = q ^ k - iSeq (q ^ k) (p.2 - ((q - 1) * q ^ (k - 1)) / 2) := by
        have := hprops.2.2.2.2.2.2 (p.2 - ((q - 1) * q ^ (k - 1)) / 2); rwa [Nat.sub_add_cancel (by omega)] at this
      have heps_sub : eps (q ^ k) (iSeq (q ^ k) (p.2 - ((q - 1) * q ^ (k - 1)) / 2)) =
          eps (q ^ k) (iSeq (q ^ k) (p.1 - ((q - 1) * q ^ (k - 1)) / 2)) := by
        have e1 := heps_ant (p.1 - ((q - 1) * q ^ (k - 1)) / 2); rw [← ha_ant] at e1
        have e2 := heps_ant (p.2 - ((q - 1) * q ^ (k - 1)) / 2); rw [← hb_ant] at e2
        have hb1 : eps (q ^ k) (iSeq (q ^ k) (p.1 - ((q - 1) * q ^ (k - 1)) / 2)) ≤ 1 := by
          by_cases h : (q ^ k - 1) / 2 < iSeq (q ^ k) (p.1 - ((q - 1) * q ^ (k - 1)) / 2) <;> simp [eps, h]
        have hb2 : eps (q ^ k) (iSeq (q ^ k) (p.2 - ((q - 1) * q ^ (k - 1)) / 2)) ≤ 1 := by
          by_cases h : (q ^ k - 1) / 2 < iSeq (q ^ k) (p.2 - ((q - 1) * q ^ (k - 1)) / 2) <;> simp [eps, h]
        omega
      by_cases hbig : (q ^ k - 1) / 2 < iSeq (q ^ k) (p.2 - ((q - 1) * q ^ (k - 1)) / 2)
      · have hbig2 : (q ^ k - 1) / 2 < iSeq (q ^ k) (p.1 - ((q - 1) * q ^ (k - 1)) / 2) := by
          by_cases h2 : (q ^ k - 1) / 2 < iSeq (q ^ k) (p.1 - ((q - 1) * q ^ (k - 1)) / 2)
          · exact h2
          · simp only [eps, hbig, h2, ↓reduceIte] at heps_sub; omega
        rw [List.mem_append]; right
        simp only [sq1, half1, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
        exact ⟨p.2 - ((q - 1) * q ^ (k - 1)) / 2, ⟨by omega, by simp [hbig]⟩,
               p.1 - ((q - 1) * q ^ (k - 1)) / 2, ⟨by omega, by simp [hbig2]⟩, rfl⟩
      · have hbig2 : ¬((q ^ k - 1) / 2 < iSeq (q ^ k) (p.1 - ((q - 1) * q ^ (k - 1)) / 2)) := by
          by_cases h2 : (q ^ k - 1) / 2 < iSeq (q ^ k) (p.1 - ((q - 1) * q ^ (k - 1)) / 2)
          · simp only [eps, hbig, h2, ↓reduceIte] at heps_sub; omega
          · exact h2
        rw [List.mem_append]; left
        simp only [sq0, half0, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
        exact ⟨p.2 - ((q - 1) * q ^ (k - 1)) / 2, ⟨by omega, by simp [hbig]⟩,
               p.1 - ((q - 1) * q ^ (k - 1)) / 2, ⟨by omega, by simp [hbig2]⟩, rfl⟩

/-- **Exact `(t, d)` coordinates for odd collisions `N_O1` (`e = 1`) and `N_O2` (`e = 2`).** -/
def lamVal (m d : Nat) : Nat := ((m - 2) ^ d) % m

def denomVal (m e lam : Nat) : Nat :=
  if e == 1 then (1 + 2 * (m - lam)) % m else (1 + 4 * lam) % m

def jVal (m φ e t d : Nat) : Nat :=
  let i := iSeq m t
  let lam := lamVal m d
  let ip := (i * lam) % m
  let rhs := if e == 1 then (1 + 2 * m - i - ip) % m else (3 * m - 1 - i - ip) % m
  (rhs * invUnit m φ (denomVal m e lam)) % m

def lambdaSet (q φ e : Nat) : List Nat :=
  (List.range φ).filter (fun d => goodCross q d && goodCross q (d + e))

def validPairs (q k e : Nat) : List (Nat × Nat) :=
  let m := q ^ k
  let φ := (q - 1) * q ^ (k - 1)
  ((List.range φ).flatMap (fun t => (lambdaSet q φ e).map (fun d => (t, d)))).filter
    (fun p => jVal m φ e p.1 p.2 % q != 0)

noncomputable def isCollO {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) (e : Nat)
    (p : Nat × Nat) : Bool :=
  let m := q ^ k
  let φ := (q - 1) * q ^ (k - 1)
  let t := p.1
  let d := p.2
  let tp := t + d
  let i := iSeq m t
  let ip := iSeq m tp
  let j := jVal m φ e t d
  let tj := dlog hq hk j
  let jp := iSeq m (tj + d + e)
  decide (t < φ - 1 ∧ tp < φ - 1 ∧ tj < φ - 1 ∧ tj + d + e < φ ∧
    if e = 1 then i + ip + j + jp = 2 * m + 1 + m * (eps m ip + eps m j)
    else i + ip + j + jp + 1 = m * (eps m ip + eps m j))

noncomputable def NO_count {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) (e : Nat) : Nat :=
  ((validPairs q k e).filter (isCollO hq hk e)).length

theorem denomVal_coprime {q k e d : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k)
    (he : e = 1 ∨ e = 2) (hg : goodCross q (d + e) = true) :
    denomVal (q ^ k) e (lamVal (q ^ k) d) % q ≠ 0 := by
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm5 : 5 ≤ q ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hq_dvd_m : q ∣ q ^ k := by
    have : q ^ 1 ∣ q ^ k := ⟨q ^ (k - 1), by rw [← Nat.pow_add, Nat.add_sub_of_le hk]⟩
    rwa [Nat.pow_one] at this
  have hnd := goodCross_unit hq hk hg
  intro h0
  apply hnd
  apply Nat.dvd_of_mod_eq_zero
  unfold denomVal lamVal at h0
  have hm0 : (q ^ k) % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd_m
  have hlam_lt : ((q ^ k - 2) ^ d) % q ^ k < q ^ k := Nat.mod_lt _ (by omega)
  rcases he with rfl | rfl
  · simp only [beq_self_eq_true, ↓reduceIte] at h0
    rw [Nat.mod_mod_of_dvd _ hq_dvd_m] at h0
    have hmod_eq : ((q ^ k - 2) ^ (d + 1) + 1) % q = (1 + 2 * (q ^ k - ((q ^ k - 2) ^ d) % q ^ k)) % q := by
      have h1 : (q ^ k - 2) ^ (d + 1) % q = (((q ^ k - 2) ^ d % q ^ k) * (q ^ k - 2)) % q := by
        rw [Nat.pow_succ, Nat.mul_mod, Nat.mul_mod ((q ^ k - 2) ^ d % q ^ k), Nat.mod_mod_of_dvd _ hq_dvd_m]
      have h2 : (((q ^ k - 2) ^ d % q ^ k) * (q ^ k - 2) + 2 * (((q ^ k - 2) ^ d) % q ^ k)) % q = 0 := by
        have heq : (((q ^ k - 2) ^ d % q ^ k) * (q ^ k - 2) + 2 * (((q ^ k - 2) ^ d) % q ^ k)) =
            (((q ^ k - 2) ^ d) % q ^ k) * q ^ k := by
          rw [Nat.mul_sub]; have : 2 * (((q ^ k - 2) ^ d) % q ^ k) ≤ (((q ^ k - 2) ^ d) % q ^ k) * q ^ k := by
            rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_comm 2]; omega
        rw [heq, Nat.mul_mod, hm0, Nat.mul_zero, Nat.zero_mod]
      have h3 : (2 * (q ^ k - ((q ^ k - 2) ^ d) % q ^ k) + 2 * (((q ^ k - 2) ^ d) % q ^ k)) % q = 0 := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hlam_lt), Nat.mul_mod, hm0, Nat.mul_zero, Nat.zero_mod]
      have hsub_add : (((q ^ k - 2) ^ (d + 1) + 1) + 2 * (((q ^ k - 2) ^ d) % q ^ k)) % q =
          ((1 + 2 * (q ^ k - ((q ^ k - 2) ^ d) % q ^ k)) + 2 * (((q ^ k - 2) ^ d) % q ^ k)) % q := by
        have hL : (((q ^ k - 2) ^ (d + 1) + 1) + 2 * (((q ^ k - 2) ^ d) % q ^ k)) % q = 1 % q := by
          rw [show (q ^ k - 2) ^ (d + 1) + 1 + 2 * (((q ^ k - 2) ^ d) % q ^ k) =
            ((q ^ k - 2) ^ (d + 1) + 2 * (((q ^ k - 2) ^ d) % q ^ k)) + 1 by omega, Nat.add_mod]
          have : ((q ^ k - 2) ^ (d + 1) + 2 * (((q ^ k - 2) ^ d) % q ^ k)) % q = 0 := by
            rw [Nat.add_mod, h1, ← Nat.add_mod]; exact h2
          rw [this, Nat.zero_add, Nat.mod_mod]
        have hR : ((1 + 2 * (q ^ k - ((q ^ k - 2) ^ d) % q ^ k)) + 2 * (((q ^ k - 2) ^ d) % q ^ k)) % q = 1 % q := by
          rw [show 1 + 2 * (q ^ k - ((q ^ k - 2) ^ d) % q ^ k) + 2 * (((q ^ k - 2) ^ d) % q ^ k) =
            1 + (2 * (q ^ k - ((q ^ k - 2) ^ d) % q ^ k) + 2 * (((q ^ k - 2) ^ d) % q ^ k)) by omega,
            Nat.add_mod, h3, Nat.add_zero, Nat.mod_mod]
        rw [hL, hR]
      exact mod_add_cancel_right (by omega) hsub_add
    rw [hmod_eq]; exact h0
  · simp only [show (2 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte] at h0
    rw [Nat.mod_mod_of_dvd _ hq_dvd_m] at h0
    have hm2_sq : ((q ^ k - 2) * (q ^ k - 2)) % q = 4 % q := by
      have heq : (q ^ k - 2) * (q ^ k - 2) = (q ^ k - 4) * q ^ k + 4 := by
        have hm4 : q ^ k = (q ^ k - 4) + 4 := by omega
        have hm2' : q ^ k - 2 = (q ^ k - 4) + 2 := by omega
        calc (q ^ k - 2) * (q ^ k - 2) = ((q ^ k - 4) + 2) * ((q ^ k - 4) + 2) := by rw [hm2']
          _ = (q ^ k - 4) * ((q ^ k - 4) + 4) + 4 := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
          _ = (q ^ k - 4) * q ^ k + 4 := by rw [← hm4]
      rw [heq, Nat.add_mod, Nat.mul_mod, hm0, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
    have hmod_eq : ((q ^ k - 2) ^ (d + 2) + 1) % q = (1 + 4 * (((q ^ k - 2) ^ d) % q ^ k)) % q := by
      rw [Nat.pow_add, Nat.add_mod, Nat.mul_mod, show (q ^ k - 2) ^ 2 = (q ^ k - 2) * (q ^ k - 2) by rw [Nat.pow_succ, Nat.pow_one]]
      rw [hm2_sq, Nat.add_comm]
      rw [Nat.add_mod 1, Nat.mul_mod 4, Nat.mod_mod_of_dvd _ hq_dvd_m, Nat.mul_comm (4 % q)]
    rw [hmod_eq]; exact h0

/-- **Lemma 2′–3′ (Odd collision classification):**
    Every `AB` run colliding with `BA` lands injectively in either `NO_count 1` or `NO_count 2`! -/
private theorem coll_AB_bound {q k : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    ((runsAB q φ).filter (fun p => (runsBA q φ |>.map (sumBA m)).contains (sumAB m p))).length ≤
      NO_count hq hk 1 + NO_count hq hk 2 := by
  intro m φ
  dsimp only [m, φ]
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm5 : 5 ≤ q ^ k := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hk; rw [Nat.pow_one] at this; omega
  have hm_odd := pow_odd_of_prime hq k
  have hprops := iSeq_props hq hk
  have hdlog := dlog_props hq hk
  let collAB := (runsAB q ((q - 1) * q ^ (k - 1))).filter
    (fun p => (runsBA q ((q - 1) * q ^ (k - 1)) |>.map (sumBA (q ^ k))).contains (sumAB (q ^ k) p))
  let S1 := (validPairs q k 1).filter (isCollO hq hk 1)
  let S2 := (validPairs q k 2).filter (isCollO hq hk 2)
  let tgt := S1.map (fun p => (1, p)) ++ S2.map (fun p => (2, p))
  have htgt_len : tgt.length = NO_count hq hk 1 + NO_count hq hk 2 := by
    simp [tgt, S1, S2, NO_count]
  have hclassify : ∀ p ∈ collAB,
      (p.1, p.2 - p.1) ∈ S1 ∨ (p.1, p.2 - p.1) ∈ S2 := by
    intro p hp
    have hp_ab := runs_mem_AB (List.mem_filter.mp hp).1
    have hcont := List.elem_iff.mp (List.mem_filter.mp hp).2
    obtain ⟨p2, hp2_ba, hsum_eq⟩ := List.mem_map.mp hcont
    have hp2 := runs_mem_BA hp2_ba
    have hs1 := (sumAB_int hq hk hp_ab.1).1
    have hs2 := (sumBA_int hq hk hp2.1).1
    have hu := hprops.1
    have gb1 := gAB_bounds hm5 hm_odd (hu p.1).1 (hu p.1).2.1 (hu p.2).1 (hu p.2).2.1
    have gb2 := gAB_bounds hm5 hm_odd (hu p2.2).1 (hu p2.2).2.1 (hu p2.1).1 (hu p2.1).2.1
    have hint : (sumBA (q ^ k) p2 : Int) = (sumAB (q ^ k) p : Int) := congrArg (fun x : Nat => (x : Int)) hsum_eq
    rw [hs1, hs2] at hint
    let d1 := p.2 - p.1; let d2 := p2.2 - p2.1
    have hdiff_C : ((d2 : Int) - (d1 : Int)) * (4 * ((q ^ k : Nat) : Int) + 4) =
        (4 * ((q ^ k : Nat) : Int) + 3 - 2 * (iSeq (q ^ k) p.1 : Int) - 2 * (iSeq (q ^ k) p.2 : Int) +
         2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) p.2) : Int)) +
        (4 * ((q ^ k : Nat) : Int) + 3 - 2 * (iSeq (q ^ k) p2.2 : Int) - 2 * (iSeq (q ^ k) p2.1 : Int) +
         2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) p2.1) : Int)) := by
      dsimp only [d1, d2]; rw [Int.sub_mul]; omega
    have he12 : d2 = d1 + 1 ∨ d2 = d1 + 2 := by
      have hlo : 2 * ((q ^ k : Nat) : Int) + 12 ≤ ((d2 : Int) - (d1 : Int)) * (4 * ((q ^ k : Nat) : Int) + 4) := by omega
      have hhi : ((d2 : Int) - (d1 : Int)) * (4 * ((q ^ k : Nat) : Int) + 4) ≤ 10 * ((q ^ k : Nat) : Int) := by omega
      have hge1 : (1 : Int) ≤ (d2 : Int) - (d1 : Int) := by
        apply Classical.byContradiction; intro hle0
        have := Int.mul_le_mul_of_nonneg_right (show (d2 : Int) - (d1 : Int) ≤ 0 by omega)
          (by omega : (0 : Int) ≤ 4 * ((q ^ k : Nat) : Int) + 4)
        omega
      have hle2 : (d2 : Int) - (d1 : Int) ≤ 2 := by
        apply Classical.byContradiction; intro hge3
        have := Int.mul_le_mul_of_nonneg_right (show (3 : Int) ≤ (d2 : Int) - (d1 : Int) by omega)
          (by omega : (0 : Int) ≤ 4 * ((q ^ k : Nat) : Int) + 4)
        omega
      omega
    have htp1 : p.2 = p.1 + d1 := by omega
    have hlam_eq : iSeq (q ^ k) p.2 = (iSeq (q ^ k) p.1 * lamVal (q ^ k) d1) % q ^ k := by
      rw [htp1]; unfold lamVal
      have := iSeq_add_mod (m := q ^ k) (t := p.1) (d := d1)
      rw [Nat.mod_eq_of_lt (hu (p.1 + d1)).2.1] at this
      rw [this, Nat.mul_mod, Nat.mul_mod (iSeq (q ^ k) p.1), Nat.mod_mod]
    rcases he12 with hd2 | hd2
    · left
      have htp2 : p2.2 = p2.1 + d1 + 1 := by omega
      have heq_int : iSeq (q ^ k) p.1 + iSeq (q ^ k) p.2 + iSeq (q ^ k) p2.1 + iSeq (q ^ k) p2.2 =
          2 * q ^ k + 1 + q ^ k * (eps (q ^ k) (iSeq (q ^ k) p.2) + eps (q ^ k) (iSeq (q ^ k) p2.1)) := by
        have h1 : ((d2 : Int) - (d1 : Int)) = 1 := by omega
        rw [h1, Int.one_mul] at hdiff_C
        have h2 : ((q ^ k : Nat) : Int) * ((eps (q ^ k) (iSeq (q ^ k) p.2) : Int) + (eps (q ^ k) (iSeq (q ^ k) p2.1) : Int)) =
            ((q ^ k * (eps (q ^ k) (iSeq (q ^ k) p.2) + eps (q ^ k) (iSeq (q ^ k) p2.1)) : Nat) : Int) := by
          rw [Int.natCast_mul, Int.natCast_add]
        rw [Int.mul_add] at h2
        have h3 : 2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) p.2) : Int) =
            2 * (((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) p.2) : Int)) := by rw [Int.mul_assoc]
        have h4 : 2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) p2.1) : Int) =
            2 * (((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) p2.1) : Int)) := by rw [Int.mul_assoc]
        omega
      have hden_cop := denomVal_coprime hq hk (Or.inl rfl) (by rw [← hd2]; exact hp2.2.2.2)
      have hinv := invUnit_props hq hk hden_cop
      have hj_eq : jVal (q ^ k) ((q - 1) * q ^ (k - 1)) 1 p.1 d1 = iSeq (q ^ k) p2.1 := by
        have hjp_mod : (iSeq (q ^ k) p2.2 + 2 * (iSeq (q ^ k) p2.1 * lamVal (q ^ k) d1)) % q ^ k = 0 := by
          have h1 : iSeq (q ^ k) p2.2 % q ^ k = (iSeq (q ^ k) p2.1 * (q ^ k - 2) ^ (d1 + 1)) % q ^ k := by
            rw [htp2, Nat.add_assoc]; exact iSeq_add_mod
          have h2 : (iSeq (q ^ k) p2.1 * (q ^ k - 2) ^ (d1 + 1)) % q ^ k =
              (iSeq (q ^ k) p2.1 * lamVal (q ^ k) d1 * (q ^ k - 2)) % q ^ k := by
            unfold lamVal
            rw [Nat.pow_succ, ← Nat.mul_assoc,
                Nat.mul_mod (iSeq (q ^ k) p2.1 * (q ^ k - 2) ^ d1),
                Nat.mul_mod (iSeq (q ^ k) p2.1 * ((q ^ k - 2) ^ d1 % q ^ k)),
                Nat.mul_mod (iSeq (q ^ k) p2.1) ((q ^ k - 2) ^ d1),
                Nat.mul_mod (iSeq (q ^ k) p2.1) ((q ^ k - 2) ^ d1 % q ^ k), Nat.mod_mod]
          have h3 : (iSeq (q ^ k) p2.1 * lamVal (q ^ k) d1 * (q ^ k - 2) + 2 * (iSeq (q ^ k) p2.1 * lamVal (q ^ k) d1)) =
              (iSeq (q ^ k) p2.1 * lamVal (q ^ k) d1) * q ^ k := by
            rw [Nat.mul_sub]
            have : 2 * (iSeq (q ^ k) p2.1 * lamVal (q ^ k) d1) ≤ (iSeq (q ^ k) p2.1 * lamVal (q ^ k) d1) * q ^ k := by
              rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
            rw [Nat.mul_comm 2]; omega
          rw [Nat.add_mod, h1, h2, ← Nat.add_mod, h3, Nat.mul_mod_left]
        have hmul_eq : (iSeq (q ^ k) p2.1 * denomVal (q ^ k) 1 (lamVal (q ^ k) d1)) % q ^ k =
            (1 + 2 * q ^ k - iSeq (q ^ k) p.1 - iSeq (q ^ k) p.2) % q ^ k := by
          unfold denomVal; simp only [beq_self_eq_true, ↓reduceIte]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have hL : (iSeq (q ^ k) p2.1 * (1 + 2 * (q ^ k - lamVal (q ^ k) d1))) % q ^ k =
              (iSeq (q ^ k) p2.1 + iSeq (q ^ k) p2.2) % q ^ k := by
            have hstep1 : iSeq (q ^ k) p2.1 * (1 + 2 * (q ^ k - lamVal (q ^ k) d1)) + 2 * (iSeq (q ^ k) p2.1 * lamVal (q ^ k) d1) =
                iSeq (q ^ k) p2.1 + (2 * iSeq (q ^ k) p2.1) * q ^ k := by
              have hlam_lt : lamVal (q ^ k) d1 < q ^ k := Nat.mod_lt _ (by omega)
              have e1 : iSeq (q ^ k) p2.1 * (1 + 2 * (q ^ k - lamVal (q ^ k) d1)) =
                  iSeq (q ^ k) p2.1 + (2 * iSeq (q ^ k) p2.1) * (q ^ k - lamVal (q ^ k) d1) := by
                rw [Nat.mul_add, Nat.mul_one]; congr 1; ac_rfl
              have e2 : 2 * (iSeq (q ^ k) p2.1 * lamVal (q ^ k) d1) =
                  (2 * iSeq (q ^ k) p2.1) * lamVal (q ^ k) d1 := by ac_rfl
              rw [e1, e2, Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hlam_lt)]
            have hadd_mod : (iSeq (q ^ k) p2.1 * (1 + 2 * (q ^ k - lamVal (q ^ k) d1)) + 2 * (iSeq (q ^ k) p2.1 * lamVal (q ^ k) d1)) % q ^ k =
                ((iSeq (q ^ k) p2.1 + iSeq (q ^ k) p2.2) + 2 * (iSeq (q ^ k) p2.1 * lamVal (q ^ k) d1)) % q ^ k := by
              rw [hstep1, Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
              rw [show iSeq (q ^ k) p2.1 + iSeq (q ^ k) p2.2 + 2 * (iSeq (q ^ k) p2.1 * lamVal (q ^ k) d1) =
                iSeq (q ^ k) p2.1 + (iSeq (q ^ k) p2.2 + 2 * (iSeq (q ^ k) p2.1 * lamVal (q ^ k) d1)) by omega,
                Nat.add_mod, hjp_mod, Nat.add_zero, Nat.mod_mod]
            exact mod_add_cancel_right (by omega) hadd_mod
          rw [hL]
          have hu1 := hu p.1; have hu2 := hu p.2
          have hrel : iSeq (q ^ k) p2.1 + iSeq (q ^ k) p2.2 =
              (1 + 2 * q ^ k - iSeq (q ^ k) p.1 - iSeq (q ^ k) p.2) +
              q ^ k * (eps (q ^ k) (iSeq (q ^ k) p.2) + eps (q ^ k) (iSeq (q ^ k) p2.1)) := by omega
          rw [hrel, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
        unfold jVal; simp only [beq_self_eq_true, ↓reduceIte]
        rw [← hlam_eq, ← hmul_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
            Nat.mul_mod (iSeq (q ^ k) p2.1), hinv.1, Nat.mul_one, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (hu p2.1).2.1
      simp only [S1, List.mem_filter]
      refine ⟨?_, ?_⟩
      · unfold validPairs; rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨p.1, List.mem_range.mpr (by omega), ?_⟩
          rw [List.mem_map]
          refine ⟨d1, ?_, rfl⟩
          unfold lambdaSet; rw [List.mem_filter]
          refine ⟨List.mem_range.mpr (by omega), ?_⟩
          have hp_d1 : goodCross q d1 = true := hp_ab.2.2
          have hd1_gc : goodCross q (d1 + 1) = true := by rw [← hd2]; exact hp2.2.2.2
          simp only [hp_d1, hd1_gc, Bool.and_self]
        · dsimp only; rw [hj_eq]; cases hc : (iSeq (q ^ k) p2.1 % q != 0)
          · exfalso; exact (hu p2.1).2.2 (by simpa using hc)
          · rfl
      · unfold isCollO
        dsimp only
        have hdlog_p2 : dlog hq hk (iSeq (q ^ k) p2.1) = p2.1 := hdlog.2.1 p2.1 (by omega)
        rw [hj_eq, hdlog_p2, ← htp1, ← htp2]
        simp only [decide_eq_true_eq, ↓reduceIte]
        exact ⟨by omega, by omega, by omega, by omega, heq_int⟩
    · right
      have htp2 : p2.2 = p2.1 + d1 + 2 := by omega
      have heq_int : iSeq (q ^ k) p.1 + iSeq (q ^ k) p.2 + iSeq (q ^ k) p2.1 + iSeq (q ^ k) p2.2 + 1 =
          q ^ k * (eps (q ^ k) (iSeq (q ^ k) p.2) + eps (q ^ k) (iSeq (q ^ k) p2.1)) := by
        have h1 : ((d2 : Int) - (d1 : Int)) = 2 := by omega
        rw [h1] at hdiff_C
        have h2 : ((q ^ k : Nat) : Int) * ((eps (q ^ k) (iSeq (q ^ k) p.2) : Int) + (eps (q ^ k) (iSeq (q ^ k) p2.1) : Int)) =
            ((q ^ k * (eps (q ^ k) (iSeq (q ^ k) p.2) + eps (q ^ k) (iSeq (q ^ k) p2.1)) : Nat) : Int) := by
          rw [Int.natCast_mul, Int.natCast_add]
        rw [Int.mul_add] at h2
        have h3 : 2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) p.2) : Int) =
            2 * (((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) p.2) : Int)) := by rw [Int.mul_assoc]
        have h4 : 2 * ((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) p2.1) : Int) =
            2 * (((q ^ k : Nat) : Int) * (eps (q ^ k) (iSeq (q ^ k) p2.1) : Int)) := by rw [Int.mul_assoc]
        omega
      have hden_cop := denomVal_coprime hq hk (Or.inr rfl) (by rw [← hd2]; exact hp2.2.2.2)
      have hinv := invUnit_props hq hk hden_cop
      have hj_eq : jVal (q ^ k) ((q - 1) * q ^ (k - 1)) 2 p.1 d1 = iSeq (q ^ k) p2.1 := by
        have hjp_mod : iSeq (q ^ k) p2.2 % q ^ k = (4 * (iSeq (q ^ k) p2.1 * lamVal (q ^ k) d1)) % q ^ k := by
          have h1 : iSeq (q ^ k) p2.2 % q ^ k = (iSeq (q ^ k) p2.1 * (q ^ k - 2) ^ (d1 + 2)) % q ^ k := by
            rw [htp2, Nat.add_assoc]; exact iSeq_add_mod
          have hm2sq : ((q ^ k - 2) ^ 2) % q ^ k = 4 % q ^ k := by
            have heq : (q ^ k - 2) ^ 2 = (q ^ k - 4) * q ^ k + 4 := by
              have hm4 : q ^ k = (q ^ k - 4) + 4 := by omega
              have hm2' : q ^ k - 2 = (q ^ k - 4) + 2 := by omega
              calc (q ^ k - 2) ^ 2 = ((q ^ k - 4) + 2) * ((q ^ k - 4) + 2) := by rw [Nat.pow_succ, Nat.pow_one, hm2']
                _ = (q ^ k - 4) * ((q ^ k - 4) + 4) + 4 := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
                _ = (q ^ k - 4) * q ^ k + 4 := by rw [← hm4]
            rw [heq, Nat.mul_comm (q ^ k - 4) (q ^ k), Nat.mul_add_mod]
          rw [h1, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_mod, hm2sq, Nat.mul_comm _ (4 % q ^ k)]
          unfold lamVal
          rw [Nat.mul_mod 4, Nat.mul_mod (iSeq (q ^ k) p2.1) ((q ^ k - 2) ^ d1),
              Nat.mul_mod (iSeq (q ^ k) p2.1) ((q ^ k - 2) ^ d1 % q ^ k), Nat.mod_mod]
        have hmul_eq : (iSeq (q ^ k) p2.1 * denomVal (q ^ k) 2 (lamVal (q ^ k) d1)) % q ^ k =
            (3 * q ^ k - 1 - iSeq (q ^ k) p.1 - iSeq (q ^ k) p.2) % q ^ k := by
          unfold denomVal; simp only [show (2 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.mul_one,
              Nat.mul_left_comm _ 4, Nat.add_mod, ← hjp_mod, ← Nat.add_mod]
          have hu1 := hu p.1; have hu2 := hu p.2
          have hrel : (iSeq (q ^ k) p2.1 + iSeq (q ^ k) p2.2) + (3 * q ^ k) =
              (3 * q ^ k - 1 - iSeq (q ^ k) p.1 - iSeq (q ^ k) p.2) +
              q ^ k * (eps (q ^ k) (iSeq (q ^ k) p.2) + eps (q ^ k) (iSeq (q ^ k) p2.1)) := by omega
          have h3m : ((iSeq (q ^ k) p2.1 + iSeq (q ^ k) p2.2) + 3 * q ^ k) % q ^ k =
              (iSeq (q ^ k) p2.1 + iSeq (q ^ k) p2.2) % q ^ k := by
            rw [Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
          rw [← h3m, hrel, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
        unfold jVal; simp only [show (2 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
        rw [← hlam_eq, ← hmul_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
            Nat.mul_mod (iSeq (q ^ k) p2.1), hinv.1, Nat.mul_one, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (hu p2.1).2.1
      simp only [S2, List.mem_filter]
      refine ⟨?_, ?_⟩
      · unfold validPairs; rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨p.1, List.mem_range.mpr (by omega), ?_⟩
          rw [List.mem_map]
          refine ⟨d1, ?_, rfl⟩
          unfold lambdaSet; rw [List.mem_filter]
          refine ⟨List.mem_range.mpr (by omega), ?_⟩
          have hp_d1 : goodCross q d1 = true := hp_ab.2.2
          have hd2_gc : goodCross q (d1 + 2) = true := by rw [← hd2]; exact hp2.2.2.2
          simp only [hp_d1, hd2_gc, Bool.and_self]
        · dsimp only; rw [hj_eq]; cases hc : (iSeq (q ^ k) p2.1 % q != 0)
          · exfalso; exact (hu p2.1).2.2 (by simpa using hc)
          · rfl
      · unfold isCollO
        dsimp only
        have hdlog_p2 : dlog hq hk (iSeq (q ^ k) p2.1) = p2.1 := hdlog.2.1 p2.1 (by omega)
        rw [hj_eq, hdlog_p2, ← htp1, ← htp2]
        simp only [decide_eq_true_eq, show ¬(2 = 1) by omega, ↓reduceIte]
        exact ⟨by omega, by omega, by omega, by omega, heq_int⟩
  let tag : Nat × Nat → Nat × (Nat × Nat) := fun p =>
    if (p.1, p.2 - p.1) ∈ S1 then (1, (p.1, p.2 - p.1)) else (2, (p.1, p.2 - p.1))
  rw [← htgt_len]
  apply nodup_len_le_of_inj tag (list_nodup_filter _ (runsAB_nodup q ((q - 1) * q ^ (k - 1))))
  · intro a ha b hb heq
    have ha_ab := runs_mem_AB (List.mem_filter.mp ha).1
    have hb_ab := runs_mem_AB (List.mem_filter.mp hb).1
    simp only [tag] at heq
    split at heq <;> split at heq
    · injection heq with _ hp'; injection hp' with h1 h2; exact Prod.ext h1 (by omega)
    · injection heq with h1 _; omega
    · injection heq with h1 _; omega
    · injection heq with _ hp'; injection hp' with h1 h2; exact Prod.ext h1 (by omega)
  · intro a ha
    rcases hclassify a ha with h1 | h2
    · simp only [tag, h1, ↓reduceIte, tgt, List.mem_append, List.mem_map]
      left; exact ⟨_, h1, rfl⟩
    · by_cases h1 : (a.1, a.2 - a.1) ∈ S1
      · simp only [tag, h1, ↓reduceIte, tgt, List.mem_append, List.mem_map]
        left; exact ⟨_, h1, rfl⟩
      · simp only [tag, h1, ↓reduceIte, tgt, List.mem_append, List.mem_map]
        right; exact ⟨_, h2, rfl⟩

/-- **Exact lower bound on total run count `|𝓡| = |AA| + |BB| + |AB| + |BA|`:**
    `(q - 1) * |𝓡| + 2 * φ² + 8 * (q - 1) * φ ≥ 2 * (q - 1) * φ²`. -/
private theorem runs_total_card_lower {q k : Nat} (hq : IsQualifyingPrime q) (_hk : 1 ≤ k) :
    let φ := (q - 1) * q ^ (k - 1)
    2 * (q - 1) * (φ * φ) ≤
      (q - 1) * ((runsAA q φ).length + (runsBB q φ).length + (runsAB q φ).length + (runsBA q φ).length) +
      2 * (φ * φ) + 8 * (q - 1) * φ := by
  intro φ
  have hq5 := IsQualifyingPrime_ge5 hq
  have hqk_pos : 1 ≤ q ^ (k - 1) := Nat.pow_pos (by omega)
  have hφ2 : 4 ≤ φ := by
    have := Nat.mul_le_mul (show 4 ≤ q - 1 by omega) hqk_pos
    simp only [φ]; omega
  -- Helper: count pairs `(t, s)` with `t + 1 + s < N` and `(s + 1) % (q - 1) ≠ r`:
  -- Total unfiltered pairs for `t ∈ [0, N)`, `s ∈ [0, N - (t + 1))` is `N*(N - 1)/2`.
  -- Bad pairs have `d = s + 1 ∈ [1, N)` with `d % (q - 1) = r`; each `d` appears `N - d` times!
  have hsum_tri : ∀ N : Nat, 2 * ((List.range N).map (fun t => N - (t + 1))).sum + N = N * N := by
    intro N; induction N with
    | zero => simp
    | succ r ih =>
      have hsplit : List.range (r + 1) = 0 :: (List.range r).map (· + 1) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; cases i with | zero => simp | succ j => simp
      rw [hsplit, List.map_cons, List.map_map, List.sum_cons]
      have hmap : (List.range r).map ((fun t => r + 1 - (t + 1)) ∘ (· + 1)) =
          (List.range r).map (fun t => r - (t + 1)) := by
        apply List.map_congr_left; intro t _; simp only [Function.comp]; omega
      rw [hmap, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have : r + 1 - (0 + 1) = r := by omega
      rw [this]; omega
  -- For any `r < q - 1` and any `N ≤ φ`:
  -- `((List.range N).map (fun t => ((List.range (N - (t + 1))).filter (fun s => (s + 1) % (q - 1) == r)).length)).sum`
  -- is at most `∑_{j=0}^{q^{k-1}-1} (φ - j*(q - 1))`! Even simpler: in any range of length `L`,
  -- `# {s < L : (s + 1) % (q - 1) = r} ≤ L / (q - 1) + 1`, so `(q - 1) * count ≤ L + (q - 1)`!!
  have hmod_count : ∀ (L r : Nat), (q - 1) * ((List.range L).filter (fun s => (s + 1) % (q - 1) == r)).length ≤
      L + (q - 1) := by
    intro L r
    have hstep : ∀ (a : Nat), ((List.range (q - 1)).filter (fun j => (a + j) % (q - 1) == r)).length ≤ 1 := by
      intro a
      have hnd : ((List.range (q - 1)).filter (fun j => (a + j) % (q - 1) == r)).Nodup :=
        list_nodup_filter _ List.nodup_range
      -- Any two elements in the filtered list are equal!
      have heq_all : ∀ x ∈ (List.range (q - 1)).filter (fun j => (a + j) % (q - 1) == r),
          ∀ y ∈ (List.range (q - 1)).filter (fun j => (a + j) % (q - 1) == r), x = y := by
        intro x hx y hy
        rw [List.mem_filter, List.mem_range] at hx hy
        have hxm : (a + x) % (q - 1) = r := by simpa using hx.2
        have hym : (a + y) % (q - 1) = r := by simpa using hy.2
        have hdm1 := Nat.div_add_mod (a + x) (q - 1)
        have hdm2 := Nat.div_add_mod (a + y) (q - 1)
        rw [hxm] at hdm1; rw [hym] at hdm2
        by_cases hle : (a + x) / (q - 1) ≤ (a + y) / (q - 1)
        · have hsub : (q - 1) * ((a + y) / (q - 1) - (a + x) / (q - 1)) = y - x := by
            rw [Nat.mul_sub]; omega
          cases hdiff : (a + y) / (q - 1) - (a + x) / (q - 1) with
          | zero =>
            have hdiv_eq : (a + y) / (q - 1) = (a + x) / (q - 1) := by omega
            rw [hdiv_eq] at hdm2; omega
          | succ u =>
            rw [hdiff] at hsub
            have : q - 1 ≤ (q - 1) * (u + 1) := Nat.le_mul_of_pos_right _ (by omega)
            omega
        · have hsub : (q - 1) * ((a + x) / (q - 1) - (a + y) / (q - 1)) = x - y := by
            rw [Nat.mul_sub]; omega
          cases hdiff : (a + x) / (q - 1) - (a + y) / (q - 1) with
          | zero =>
            have hdiv_eq : (a + x) / (q - 1) = (a + y) / (q - 1) := by omega
            rw [hdiv_eq] at hdm1; omega
          | succ u =>
            rw [hdiff] at hsub
            have : q - 1 ≤ (q - 1) * (u + 1) := Nat.le_mul_of_pos_right _ (by omega)
            omega
      cases hfl : ((List.range (q - 1)).filter (fun j => (a + j) % (q - 1) == r)) with
      | nil => simp
      | cons x xs =>
        cases xs with
        | nil => simp
        | cons y ys =>
          rw [hfl] at hnd heq_all
          have ⟨hx_not, _⟩ := List.nodup_cons.mp hnd
          have hxy := heq_all x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          exact absurd (hxy ▸ List.mem_cons_self ..) hx_not
    induction L using Nat.strongRecOn with
    | ind n ih =>
      by_cases hlt : n < q - 1
      · have hsub : ∀ x ∈ (List.range n).filter (fun s => (s + 1) % (q - 1) == r),
            x ∈ (List.range (q - 1)).filter (fun j => (1 + j) % (q - 1) == r) := by
          intro x hx; rw [List.mem_filter, List.mem_range] at hx ⊢
          refine ⟨by omega, ?_⟩; rw [Nat.add_comm 1 x]; exact hx.2
        have hle1 : ((List.range n).filter (fun s => (s + 1) % (q - 1) == r)).length ≤ 1 := by
          have := nodup_len_le_of_inj id (list_nodup_filter _ List.nodup_range) (fun _ _ _ _ h => h) hsub
          exact Nat.le_trans this (hstep 1)
        have := Nat.mul_le_mul_left (q - 1) hle1; rw [Nat.mul_one] at this; omega
      · have hsplit : List.range n = List.range (n - (q - 1)) ++ (List.range (q - 1)).map (fun j => (n - (q - 1)) + j) := by
          apply List.ext_getElem
          · simp; omega
          · intro i h1 h2
            rw [List.getElem_range, List.getElem_append]
            simp only [List.length_range] at *
            split
            · simp
            · simp; omega
        rw [hsplit, List.filter_append, List.length_append, Nat.mul_add]
        have hih := ih (n - (q - 1)) (by omega)
        have hblk : (((List.range (q - 1)).map (fun j => (n - (q - 1)) + j)).filter (fun s => (s + 1) % (q - 1) == r)).length ≤ 1 := by
          have hmap : (((List.range (q - 1)).map (fun j => (n - (q - 1)) + j)).filter (fun s => (s + 1) % (q - 1) == r)) =
              ((List.range (q - 1)).filter (fun j => ((n - (q - 1) + 1) + j) % (q - 1) == r)).map (fun j => (n - (q - 1)) + j) := by
            have hgen : ∀ l : List Nat,
                (l.map (fun j => (n - (q - 1)) + j)).filter (fun s => (s + 1) % (q - 1) == r) =
                (l.filter (fun j => ((n - (q - 1) + 1) + j) % (q - 1) == r)).map (fun j => (n - (q - 1)) + j) := by
              intro l; induction l with
              | nil => rfl
              | cons a t iht =>
                simp only [List.map_cons, List.filter_cons, show n - (q - 1) + a + 1 = n - (q - 1) + 1 + a by omega]
                cases ((n - (q - 1) + 1 + a) % (q - 1) == r) <;> simp [iht]
            exact hgen (List.range (q - 1))
          rw [hmap, List.length_map]; exact hstep (n - (q - 1) + 1)
        have hmul1 := Nat.mul_le_mul_left (q - 1) hblk; rw [Nat.mul_one] at hmul1
        omega
  have hflat_len : ∀ (l : List Nat) (f : Nat → List (Nat × Nat)),
      (l.flatMap f).length = (l.map (fun t => (f t).length)).sum := by
    intro l f; induction l with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, ih]
  have hrow_lower : ∀ (L : Nat) (r : Nat),
      (q - 1) * L ≤ (q - 1) * ((List.range L).filter (fun s => (s + 1) % (q - 1) != r)).length + L + (q - 1) := by
    intro L r
    have hpart : ∀ l : List Nat, (l.filter (fun s => (s + 1) % (q - 1) != r)).length +
        (l.filter (fun s => (s + 1) % (q - 1) == r)).length = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases h : (a + 1) % (q - 1) = r <;> simp [h] <;> omega
    have hp := hpart (List.range L); rw [List.length_range] at hp
    have hmc := hmod_count L r
    have hmul := congrArg ((q - 1) * ·) hp; rw [Nat.mul_add] at hmul; omega
  have hrow_lower0 : ∀ (L : Nat) (r : Nat),
      (q - 1) * L ≤ (q - 1) * ((List.range L).filter (fun s => s % (q - 1) != r)).length + L + 2 * (q - 1) := by
    intro L r
    cases L with
    | zero => simp
    | succ L' =>
      have hr : List.range (L' + 1) = 0 :: (List.range L').map (· + 1) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; cases i with | zero => simp | succ j => simp
      rw [hr, List.filter_cons]
      have hmap : (((List.range L').map (· + 1)).filter (fun s => s % (q - 1) != r)).length =
          ((List.range L').filter (fun s => (s + 1) % (q - 1) != r)).length := by
        have hgen : ∀ l : List Nat,
            (l.map (· + 1)).filter (fun s => s % (q - 1) != r) =
            (l.filter (fun s => (s + 1) % (q - 1) != r)).map (· + 1) := by
          intro l; induction l with
          | nil => rfl
          | cons a t ih => simp only [List.map_cons, List.filter_cons]; cases ((a + 1) % (q - 1) != r) <;> simp [ih]
        rw [hgen, List.length_map]
      have hrl := hrow_lower L' r
      rw [Nat.mul_add, Nat.mul_one]
      cases (0 % (q - 1) != r)
      · simp only [Bool.false_eq_true, ↓reduceIte, hmap]; omega
      · simp only [↓reduceIte, List.length_cons, hmap, Nat.mul_add, Nat.mul_one]; omega
  have hsum_le_sum : ∀ (l : List Nat) (f g : Nat → Nat), (∀ t ∈ l, f t ≤ g t) →
      (l.map f).sum ≤ (l.map g).sum := by
    intro l f g h; induction l with
    | nil => exact Nat.le_refl 0
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
  have hsum_add : ∀ (l : List Nat) (f g : Nat → Nat),
      (l.map (fun t => f t + g t)).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have hsum_mul : ∀ (l : List Nat) (c : Nat) (f : Nat → Nat),
      (l.map (fun t => c * f t)).sum = c * (l.map f).sum := by
    intro l c f; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  have hsum_const : ∀ (l : List Nat) (c : Nat), (l.map (fun _ => c)).sum = l.length * c := by
    intro l c; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega
  have hmf_1 : ∀ (L t r : Nat),
      (((List.range L).map (fun s => (t, t + 1 + s))).filter (fun p => (p.2 - p.1) % (q - 1) != r)).length =
      ((List.range L).filter (fun s => (s + 1) % (q - 1) != r)).length := by
    intro L t r
    have hgen : ∀ l : List Nat,
        (l.map (fun s => (t, t + 1 + s))).filter (fun p => (p.2 - p.1) % (q - 1) != r) =
        (l.filter (fun s => (s + 1) % (q - 1) != r)).map (fun s => (t, t + 1 + s)) := by
      intro l; induction l with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.map_cons, List.filter_cons, show t + 1 + a - t = a + 1 by omega]
        cases ((a + 1) % (q - 1) != r) <;> simp [ih]
    rw [hgen, List.length_map]
  have hmf_0 : ∀ (L t r : Nat),
      (((List.range L).map (fun s => (t, t + s))).filter (fun p => (p.2 - p.1) % (q - 1) != r)).length =
      ((List.range L).filter (fun s => s % (q - 1) != r)).length := by
    intro L t r
    have hgen : ∀ l : List Nat,
        (l.map (fun s => (t, t + s))).filter (fun p => (p.2 - p.1) % (q - 1) != r) =
        (l.filter (fun s => s % (q - 1) != r)).map (fun s => (t, t + s)) := by
      intro l; induction l with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.map_cons, List.filter_cons, show t + a - t = a by omega]
        cases (a % (q - 1) != r) <;> simp [ih]
    rw [hgen, List.length_map]
  let S_phi := ((List.range φ).map (fun t => φ - (t + 1))).sum
  let S_phim1 := ((List.range (φ - 1)).map (fun t => φ - 1 - (t + 1))).sum
  have htri_phi := hsum_tri φ
  have htri_phim1 := hsum_tri (φ - 1)
  have hAA : (q - 1) * S_phi ≤ (q - 1) * (runsAA q φ).length + S_phi + φ * (q - 1) := by
    unfold runsAA goodSame; rw [hflat_len]
    have h1 := hsum_le_sum (List.range φ) (fun t => (q - 1) * (φ - (t + 1)))
      (fun t => (q - 1) * ((List.range (φ - (t + 1))).filter (fun s => (s + 1) % (q - 1) != 0)).length +
        (φ - (t + 1)) + (q - 1))
      (fun t _ => hrow_lower (φ - (t + 1)) 0)
    rw [hsum_mul, hsum_add, hsum_add, hsum_mul, hsum_const, List.length_range] at h1
    have hmap_eq : (List.range φ).map (fun t => (((List.range (φ - (t + 1))).map (fun s => (t, t + 1 + s))).filter
        (fun p => (p.2 - p.1) % (q - 1) != 0)).length) =
        (List.range φ).map (fun t => ((List.range (φ - (t + 1))).filter (fun s => (s + 1) % (q - 1) != 0)).length) :=
      List.map_congr_left (fun t _ => hmf_1 (φ - (t + 1)) t 0)
    rw [hmap_eq]; exact h1
  have hBB : (q - 1) * S_phim1 ≤ (q - 1) * (runsBB q φ).length + S_phim1 + (φ - 1) * (q - 1) := by
    unfold runsBB goodSame; rw [hflat_len]
    have h1 := hsum_le_sum (List.range (φ - 1)) (fun t => (q - 1) * (φ - 1 - (t + 1)))
      (fun t => (q - 1) * ((List.range (φ - 1 - (t + 1))).filter (fun s => (s + 1) % (q - 1) != 0)).length +
        (φ - 1 - (t + 1)) + (q - 1))
      (fun t _ => hrow_lower (φ - 1 - (t + 1)) 0)
    rw [hsum_mul, hsum_add, hsum_add, hsum_mul, hsum_const, List.length_range] at h1
    have hmap_eq : (List.range (φ - 1)).map (fun t => (((List.range (φ - 1 - (t + 1))).map (fun s => (t, t + 1 + s))).filter
        (fun p => (p.2 - p.1) % (q - 1) != 0)).length) =
        (List.range (φ - 1)).map (fun t => ((List.range (φ - 1 - (t + 1))).filter (fun s => (s + 1) % (q - 1) != 0)).length) :=
      List.map_congr_left (fun t _ => hmf_1 (φ - 1 - (t + 1)) t 0)
    rw [hmap_eq]; exact h1
  have hAB_S : ((List.range (φ - 1)).map (fun t => φ - 1 - t)).sum = S_phi := by
    have hsp : List.range φ = List.range (φ - 1) ++ [φ - 1] := by
      have : φ = (φ - 1) + 1 := by omega
      calc List.range φ = List.range ((φ - 1) + 1) := congrArg List.range this
        _ = List.range (φ - 1) ++ [φ - 1] := List.range_succ
    simp only [S_phi]; rw [hsp, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have h0 : φ - (φ - 1 + 1) = 0 := by omega
    rw [h0, Nat.add_zero]
    congr 1; apply List.map_congr_left; intro t _; omega
  have hAB : (q - 1) * S_phi ≤ (q - 1) * (runsAB q φ).length + S_phi + (φ - 1) * (2 * (q - 1)) := by
    unfold runsAB goodCross; rw [hflat_len]
    have h1 := hsum_le_sum (List.range (φ - 1)) (fun t => (q - 1) * (φ - 1 - t))
      (fun t => (q - 1) * ((List.range (φ - 1 - t)).filter (fun s => s % (q - 1) != (q - 1) / 2)).length +
        (φ - 1 - t) + 2 * (q - 1))
      (fun t _ => hrow_lower0 (φ - 1 - t) ((q - 1) / 2))
    rw [hsum_mul, hsum_add, hsum_add, hsum_mul, hsum_const, List.length_range, hAB_S] at h1
    have hmap_eq : (List.range (φ - 1)).map (fun t => (((List.range (φ - 1 - t)).map (fun s => (t, t + s))).filter
        (fun p => (p.2 - p.1) % (q - 1) != (q - 1) / 2)).length) =
        (List.range (φ - 1)).map (fun t => ((List.range (φ - 1 - t)).filter (fun s => s % (q - 1) != (q - 1) / 2)).length) :=
      List.map_congr_left (fun t _ => hmf_0 (φ - 1 - t) t ((q - 1) / 2))
    rw [hmap_eq]; exact h1
  have hBA_S : ((List.range (φ - 1)).map (fun t => φ - (t + 1))).sum = S_phi := by
    have hsp : List.range φ = List.range (φ - 1) ++ [φ - 1] := by
      have : φ = (φ - 1) + 1 := by omega
      calc List.range φ = List.range ((φ - 1) + 1) := congrArg List.range this
        _ = List.range (φ - 1) ++ [φ - 1] := List.range_succ
    simp only [S_phi]; rw [hsp, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have h0 : φ - (φ - 1 + 1) = 0 := by omega
    rw [h0, Nat.add_zero]
  have hBA : (q - 1) * S_phi ≤ (q - 1) * (runsBA q φ).length + S_phi + (φ - 1) * (q - 1) := by
    unfold runsBA goodCross; rw [hflat_len]
    have h1 := hsum_le_sum (List.range (φ - 1)) (fun t => (q - 1) * (φ - (t + 1)))
      (fun t => (q - 1) * ((List.range (φ - (t + 1))).filter (fun s => (s + 1) % (q - 1) != (q - 1) / 2)).length +
        (φ - (t + 1)) + (q - 1))
      (fun t _ => hrow_lower (φ - (t + 1)) ((q - 1) / 2))
    rw [hsum_mul, hsum_add, hsum_add, hsum_mul, hsum_const, List.length_range, hBA_S] at h1
    have hmap_eq : (List.range (φ - 1)).map (fun t => (((List.range (φ - (t + 1))).map (fun s => (t, t + 1 + s))).filter
        (fun p => (p.2 - p.1) % (q - 1) != (q - 1) / 2)).length) =
        (List.range (φ - 1)).map (fun t => ((List.range (φ - (t + 1))).filter (fun s => (s + 1) % (q - 1) != (q - 1) / 2)).length) :=
      List.map_congr_left (fun t _ => hmf_1 (φ - (t + 1)) t ((q - 1) / 2))
    rw [hmap_eq]; exact h1
  have hS_sum : 2 * (3 * S_phi + S_phim1) + 6 * φ = 4 * (φ * φ) + 2 := by
    have hsq : (φ - 1) * (φ - 1) + 2 * φ = φ * φ + 1 := by
      have h1 : φ = (φ - 1) + 1 := by omega
      calc (φ - 1) * (φ - 1) + 2 * φ
          = (φ - 1) * (φ - 1) + 2 * ((φ - 1) + 1) := by rw [← h1]
        _ = ((φ - 1) + 1) * ((φ - 1) + 1) + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        _ = φ * φ + 1 := by rw [← h1]
    simp only [S_phi, S_phim1] at *
    omega
  have h4_le : 2 * (3 * S_phi + S_phim1) ≤ 4 * (φ * φ) := by omega
  have hsum_comb : (q - 1) * (3 * S_phi + S_phim1) ≤
      (q - 1) * ((runsAA q φ).length + (runsBB q φ).length + (runsAB q φ).length + (runsBA q φ).length) +
      (3 * S_phi + S_phim1) + 5 * (q - 1) * φ := by
    have hadd := Nat.add_le_add (Nat.add_le_add hAA hBB) (Nat.add_le_add hAB hBA)
    have h5 : φ * (q - 1) + (φ - 1) * (q - 1) + ((φ - 1) * (2 * (q - 1)) + (φ - 1) * (q - 1)) ≤
        5 * (q - 1) * φ := by
      have h1 : (φ - 1) * (q - 1) ≤ φ * (q - 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (φ - 1) * (2 * (q - 1)) = 2 * ((φ - 1) * (q - 1)) := by ac_rfl
      have h3 : 5 * (q - 1) * φ = 5 * (φ * (q - 1)) := by ac_rfl
      omega
    have hLHS : (q - 1) * (3 * S_phi + S_phim1) =
        (q - 1) * S_phi + (q - 1) * S_phim1 + ((q - 1) * S_phi + (q - 1) * S_phi) := by
      rw [Nat.mul_add, show 3 * S_phi = S_phi + (S_phi + S_phi) by omega, Nat.mul_add, Nat.mul_add]; omega
    have hRHS : (q - 1) * ((runsAA q φ).length + (runsBB q φ).length + (runsAB q φ).length + (runsBA q φ).length) =
        (q - 1) * (runsAA q φ).length + (q - 1) * (runsBB q φ).length +
        ((q - 1) * (runsAB q φ).length + (q - 1) * (runsBA q φ).length) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
    rw [hLHS, hRHS]; omega
  have hmul2 := Nat.mul_le_mul_left 2 hsum_comb
  have hL : 2 * ((q - 1) * (3 * S_phi + S_phim1)) + 6 * (q - 1) * φ = 4 * (q - 1) * (φ * φ) + 2 * (q - 1) := by
    have eA : 2 * ((q - 1) * (3 * S_phi + S_phim1)) + 6 * (q - 1) * φ =
        (q - 1) * (2 * (3 * S_phi + S_phim1) + 6 * φ) := by
      symm
      rw [Nat.mul_add (q - 1)]
      have ea1 : (q - 1) * (2 * (3 * S_phi + S_phim1)) = 2 * ((q - 1) * (3 * S_phi + S_phim1)) := by ac_rfl
      have ea2 : (q - 1) * (6 * φ) = 6 * (q - 1) * φ := by ac_rfl
      rw [ea1, ea2]
    have eB : (q - 1) * (4 * (φ * φ) + 2) = 4 * (q - 1) * (φ * φ) + 2 * (q - 1) := by
      rw [Nat.mul_add (q - 1)]
      have eb1 : (q - 1) * (4 * (φ * φ)) = 4 * (q - 1) * (φ * φ) := by ac_rfl
      have eb2 : (q - 1) * 2 = 2 * (q - 1) := by ac_rfl
      rw [eb1, eb2]
    rw [eA, hS_sum, eB]
  have hfinal2 : 2 * (2 * (q - 1) * (φ * φ)) ≤
      2 * ((q - 1) * ((runsAA q φ).length + (runsBB q φ).length + (runsAB q φ).length + (runsBA q φ).length) +
      2 * (φ * φ) + 8 * (q - 1) * φ) := by
    rw [Nat.mul_add 2, Nat.mul_add 2] at hmul2 ⊢
    have e1 : 2 * (2 * (q - 1) * (φ * φ)) = 4 * (q - 1) * (φ * φ) := by
      rw [← Nat.mul_assoc 2 (2 * (q - 1)), ← Nat.mul_assoc 2 2]
    have e2 : 2 * (2 * (φ * φ)) = 4 * (φ * φ) := by
      rw [← Nat.mul_assoc 2 2]
    have e3 : 2 * (8 * (q - 1) * φ) = 16 * (q - 1) * φ := by
      rw [← Nat.mul_assoc 2 (8 * (q - 1)), ← Nat.mul_assoc 2 8]
    have e4 : 2 * (5 * (q - 1) * φ) = 10 * (q - 1) * φ := by
      rw [← Nat.mul_assoc 2 (5 * (q - 1)), ← Nat.mul_assoc 2 5]
    have h16 : 16 * (q - 1) * φ = 10 * (q - 1) * φ + 6 * (q - 1) * φ := by
      rw [show (16 : Nat) = 10 + 6 from rfl, Nat.add_mul, Nat.add_mul]
    rw [e1, e2, e3, h16]
    rw [e4] at hmul2
    omega
  omega

/-- **PROPOSITION′ (`open_chain_proposition`):**
    For EVERY qualifying prime `q`, EVERY `k ≥ 1`, and EVERY `n ≥ 2 * q^k`, the open-chain
    permutation `π := openChainPerm (q^k) ((q-1)*q^(k-1)) n` is a valid permutation (`IsPerm n π`)
    whose odd-problem consecutive-sum count satisfies:
      `2*(q - 1)*φ² ≤ (q - 1) * (S_odd(π) + K0² + K1² + N_O1 + N_O2) + 2*φ² + 8*(q - 1)*φ`! -/
theorem open_chain_proposition {q k n : Nat} (hq : IsQualifyingPrime q) (hk : 1 ≤ k) (hn : 2 * q ^ k ≤ n) :
    let m := q ^ k
    let φ := (q - 1) * q ^ (k - 1)
    let π := openChainPerm m φ n
    let K1 := K1_half q k
    let K0 := φ / 2 - K1
    IsPerm n π ∧
    2 * (q - 1) * (φ * φ) ≤
      (q - 1) * (distinctSumCount n (fun i => 2 * π i + 1) + (K0 * K0 + K1 * K1) +
        NO_count hq hk 1 + NO_count hq hk 2) +
      2 * (φ * φ) + 8 * (q - 1) * φ := by
  intro m φ π K1 K0
  dsimp only [m, φ, π, K1, K0]
  have hperm := (openChainPerm_isPerm hq hk hn).1
  refine ⟨hperm, ?_⟩
  have hAB_pre := openChain_prefix_AB hq hk hn
  have hq5 := IsQualifyingPrime_ge5 hq
  have hm_le_n : 2 * ((q - 1) * q ^ (k - 1)) - 1 ≤ n := by
    have : (q - 1) * q ^ (k - 1) ≤ q ^ k := by
      have hqk : q ^ k = q * q ^ (k - 1) := by
        have hk1 : k = (k - 1) + 1 := by omega
        calc q ^ k = q ^ ((k - 1) + 1) := congrArg (q ^ ·) hk1
          _ = q ^ (k - 1) * q := Nat.pow_succ q (k - 1)
          _ = q * q ^ (k - 1) := Nat.mul_comm _ _
      rw [hqk]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  let π_odd := fun i => 2 * openChainPerm (q ^ k) ((q - 1) * q ^ (k - 1)) n i + 1
  let L_AA := (runsAA q ((q - 1) * q ^ (k - 1))).map (sumAA (q ^ k))
  let L_BB_keep := ((runsBB q ((q - 1) * q ^ (k - 1))).filter (fun p => !L_AA.contains (sumBB (q ^ k) p))).map (sumBB (q ^ k))
  let L_BA := (runsBA q ((q - 1) * q ^ (k - 1))).map (sumBA (q ^ k))
  let L_AB_keep := ((runsAB q ((q - 1) * q ^ (k - 1))).filter (fun p => !L_BA.contains (sumAB (q ^ k) p))).map (sumAB (q ^ k))
  let L_all := L_AA ++ L_BB_keep ++ L_BA ++ L_AB_keep
  have hnd_map : ∀ {l : List (Nat × Nat)} {f : Nat × Nat → Nat}, l.Nodup →
      (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup := by
    intro l f hnd hi; induction l with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, ih hxs (fun a ha b hb => hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
      intro hm; obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
      exact hx ((hi y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hyx) ▸ hy)
  have hnd_AA : L_AA.Nodup := hnd_map (runsAA_nodup q _) (fun a ha b hb => sumAA_inj hq hk ha hb)
  have hnd_BB : L_BB_keep.Nodup := hnd_map (list_nodup_filter _ (runsBB_nodup q _))
    (fun a ha b hb => sumBB_inj hq hk (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1)
  have hnd_BA : L_BA.Nodup := hnd_map (runsBA_nodup q _) (fun a ha b hb => sumBA_inj hq hk ha hb)
  have hnd_AB : L_AB_keep.Nodup := hnd_map (list_nodup_filter _ (runsAB_nodup q _))
    (fun a ha b hb => sumAB_inj hq hk (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1)
  have hnd_even : (L_AA ++ L_BB_keep).Nodup := by
    apply list_nodup_append hnd_AA hnd_BB
    intro x hx hm
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
    have hnc := (List.mem_filter.mp hp).2
    have hnot : sumBB (q ^ k) p ∉ L_AA := by simpa using hnc
    exact hnot (hpeq.symm ▸ hx)
  have hnd_odd : (L_BA ++ L_AB_keep).Nodup := by
    apply list_nodup_append hnd_BA hnd_AB
    intro x hx hm
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
    have hnc := (List.mem_filter.mp hp).2
    have hnot : sumAB (q ^ k) p ∉ L_BA := by simpa using hnc
    exact hnot (hpeq.symm ▸ hx)
  have heven_all : ∀ x ∈ L_AA ++ L_BB_keep, x % 2 = 0 := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
      exact (sumAA_int hq hk (runs_mem_AA hp).1).2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
      exact (sumBB_int hq hk (runs_mem_BB (List.mem_filter.mp hp).1).1).2
  have hodd_all : ∀ x ∈ L_BA ++ L_AB_keep, x % 2 = 1 := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
      exact (sumBA_int hq hk (runs_mem_BA hp).1).2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
      exact (sumAB_int hq hk (runs_mem_AB (List.mem_filter.mp hp).1).1).2
  have hnd_all : L_all.Nodup := by
    have heq_app : L_all = (L_AA ++ L_BB_keep) ++ (L_BA ++ L_AB_keep) := by simp [L_all, List.append_assoc]
    rw [heq_app]
    apply list_nodup_append hnd_even hnd_odd
    intro x hx1 hx2; have := heven_all x hx1; have := hodd_all x hx2; omega
  have hmem_seg : ∀ u v, u ≤ v → v < n →
      rangeSum π_odd 0 (v + 1) - rangeSum π_odd 0 u ∈ (allConsecSums n π_odd).eraseDups := by
    intro u v huv hvn
    rw [List.mem_eraseDups]
    unfold allConsecSums
    rw [List.mem_flatMap]
    refine ⟨u, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨v - u, List.mem_range.mpr (by omega), ?_⟩
    have hseg := E34OE.seg_eq π_odd u (v - u)
    have h1 : u + (v - u + 1) = v + 1 := by omega
    rw [h1] at hseg; omega
  have hsub_all : ∀ x ∈ L_all, x ∈ (allConsecSums n π_odd).eraseDups := by
    intro x hx
    have heq_app : L_all = (L_AA ++ L_BB_keep) ++ (L_BA ++ L_AB_keep) := by simp [L_all, List.append_assoc]
    rw [heq_app] at hx
    rcases List.mem_append.mp hx with hev | hod
    · rcases List.mem_append.mp hev with h1 | h2
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
        have hp' := runs_mem_AA hp
        unfold sumAA
        rw [← hAB_pre.1 p.2 hp'.2.1, ← hAB_pre.1 p.1 (by omega)]
        exact hmem_seg (2 * p.1 + 1) (2 * p.2) (by omega) (by omega)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
        have hp' := runs_mem_BB (List.mem_filter.mp hp).1
        unfold sumBB
        rw [← hAB_pre.2 p.2 hp'.2.1, ← hAB_pre.2 p.1 (by omega)]
        exact hmem_seg (2 * p.1 + 2) (2 * p.2 + 1) (by omega) (by omega)
    · rcases List.mem_append.mp hod with h1 | h2
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
        have hp' := runs_mem_BA hp
        unfold sumBA
        rw [← hAB_pre.1 p.2 hp'.2.2.1, ← hAB_pre.2 p.1 hp'.2.1]
        exact hmem_seg (2 * p.1 + 2) (2 * p.2) (by omega) (by omega)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
        have hp' := runs_mem_AB (List.mem_filter.mp hp).1
        unfold sumAB
        rw [← hAB_pre.2 p.2 hp'.2.1, ← hAB_pre.1 p.1 (by omega)]
        exact hmem_seg (2 * p.1 + 1) (2 * p.2 + 1) (by omega) (by omega)
  have hle_S : L_all.length ≤ distinctSumCount n π_odd :=
    nodup_len_le_of_inj id hnd_all (fun _ _ _ _ h => h) hsub_all
  have hpart_len : ∀ {α : Type} (l : List α) (f : α → Bool),
      (l.filter (fun x => !f x)).length + (l.filter f).length = l.length := by
    intro α l f; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.filter_cons, List.length_cons]; cases f a <;> simp <;> omega
  have hBB_part := hpart_len (runsBB q ((q - 1) * q ^ (k - 1))) (fun p => L_AA.contains (sumBB (q ^ k) p))
  have hAB_part := hpart_len (runsAB q ((q - 1) * q ^ (k - 1))) (fun p => L_BA.contains (sumAB (q ^ k) p))
  have hNE := coll_BB_bound hq hk
  have hNO := coll_AB_bound hq hk
  have hR_le : (runsAA q ((q - 1) * q ^ (k - 1))).length + (runsBB q ((q - 1) * q ^ (k - 1))).length +
      (runsAB q ((q - 1) * q ^ (k - 1))).length + (runsBA q ((q - 1) * q ^ (k - 1))).length ≤
      distinctSumCount n π_odd +
      ((((q - 1) * q ^ (k - 1)) / 2 - K1_half q k) * (((q - 1) * q ^ (k - 1)) / 2 - K1_half q k) +
       K1_half q k * K1_half q k) + NO_count hq hk 1 + NO_count hq hk 2 := by
    simp only [L_all, L_AA, L_BB_keep, L_BA, L_AB_keep, List.length_append, List.length_map] at hle_S hBB_part hAB_part
    dsimp only at hNE hNO
    omega
  have hcard := runs_total_card_lower hq hk
  dsimp only at hcard
  have hmul := Nat.mul_le_mul_left (q - 1) hR_le
  change 2 * (q - 1) * (((q - 1) * q ^ (k - 1)) * ((q - 1) * q ^ (k - 1))) ≤
      (q - 1) * (distinctSumCount n π_odd +
        ((((q - 1) * q ^ (k - 1)) / 2 - K1_half q k) * (((q - 1) * q ^ (k - 1)) / 2 - K1_half q k) +
         K1_half q k * K1_half q k) + NO_count hq hk 1 + NO_count hq hk 2) +
      2 * (((q - 1) * q ^ (k - 1)) * ((q - 1) * q ^ (k - 1))) + 8 * (q - 1) * ((q - 1) * q ^ (k - 1))
  omega

end E34UncondSep


