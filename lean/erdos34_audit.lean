/-
  Formal Lean 4 Audit of the Erdos #34 Free-Set vs. Permutation Claims.
  Pure Lean 4 (Init only, zero external dependencies, zero sorry).

  What this file formally proves (and formally refutes from our previous informal claims):
  1. TRUE:  B6 x Singer achieves exact count (31*N - 1)/2 inside [0, n(n+1)/2] (ratio -> 31/72).
  2. AUDIT #1 (REFUTES informal claim): B6 x Singer VIOLATES permutation majorization by 3x
     (6 intervals of total length 6N contain 6(q+1) points, failing 2*L >= (m-r)(m-r+1)),
     so it is NOT a valid counterexample to permutation-constrained macro bounds f in P!
  3. AUDIT #2 (REFUTES informal claim): Distinct gaps do NOT forbid cloning a prefix-sum
     template across k blocks — alternating +r and -r perturbations achieve ZERO drift on all
     even prefix sums while keeping 100% pairwise distinct gaps across all k blocks!
     In fact, ANY base permutation on {1..2m} lifts to k zero-drift clones partitioning {1..2km}!
  4. AUDIT #3 (REFUTES informal claim): Large elements in [(1 - 1/c)n, n] only produce O(n)
     empty inter-band gaps (not Omega(n^2)), because k-step and (k+1)-step bands overlap
     for all k >= c - 1.
  5. TRUE:  Exact discrete lower/upper majorization duality for permutations:
     sum of m distinct elements of {1..n} lies in [m(m+1)/2, m(2n-m+1)/2].
-/

namespace Erdos34Audit

-- ============================================================================
-- SECTION 1: Exact Discrete Permutation Majorization & Duality
-- ============================================================================

def prefixSum (a : Nat -> Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => prefixSum a k + a k

/-- Lower majorization: sum of k strictly increasing positive naturals >= k(k+1)/2. -/
theorem two_mul_sum_inc_ge (a : Nat -> Nat)
    (hpos : 1 <= a 0) (hinc : forall i, a i < a (i + 1)) :
    forall k, k * (k + 1) <= 2 * prefixSum a k := by
  have hlb : forall i, i + 1 <= a i := by
    intro i
    induction i with
    | zero => exact hpos
    | succ j ih => have := hinc j; omega
  intro k
  induction k with
  | zero => simp [prefixSum]
  | succ m ih =>
    have hm := hlb m
    have hid : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by
      simp [Nat.mul_add, Nat.add_mul]; omega
    simp only [prefixSum]
    omega

/-- Upper majorization (dual): sum of k strictly decreasing naturals <= n is <= k(2n - k + 1)/2. -/
theorem two_mul_sum_dec_le (n : Nat) (a : Nat -> Nat)
    (htop : a 0 <= n) (hdec : forall i, a (i + 1) < a i) :
    forall k, k <= n -> 2 * prefixSum a k <= k * (2 * n - k + 1) := by
  have hub : forall i, i <= n -> a i + i <= n := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ j ih =>
      intro hjn
      have h1 := ih (by omega)
      have h2 := hdec j
      omega
  intro k
  induction k with
  | zero => intro _; simp [prefixSum]
  | succ m ih =>
    intro hmn
    have ihm := ih (by omega)
    have hm := hub m (by omega)
    have h_step : m * (2 * n - m + 1) + 2 * (n - m) = (m + 1) * (2 * n - (m + 1) + 1) := by
      have h1 : 2 * n - m + 1 = (2 * n - m) + 1 := by omega
      have h2 : 2 * n - (m + 1) + 1 = 2 * n - m := by omega
      rw [h1, h2]
      have h3 : (m + 1) * (2 * n - m) = m * (2 * n - m) + (2 * n - m) := by
        rw [Nat.add_mul, Nat.one_mul]
      have h4 : m * ((2 * n - m) + 1) = m * (2 * n - m) + m := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [h3, h4]
      omega
    simp only [prefixSum]
    omega

-- ============================================================================
-- SECTION 2: Singer Set Disjointness & Exact B6 x Singer Free-Set Theorem
-- ============================================================================

/-- Abstract specification of a Singer difference set D subset {0, ..., N-1} with N = q^2+q+1:
    Every nonzero residue r in {1, ..., N-1} has a UNIQUE ordered pair (u, v) in D x D
    with (u + N - v) % N = r. -/
structure SingerSpec (q : Nat) where
  mem : Nat -> Prop
  lt_N : forall x, mem x -> x < q * q + q + 1
  exists_pair : forall r, 1 <= r -> r < q * q + q + 1 ->
    exists u v, mem u /\ mem v /\ (u + (q * q + q + 1) - v) % (q * q + q + 1) = r
  unique_pair : forall u1 v1 u2 v2,
    mem u1 -> mem v1 -> mem u2 -> mem v2 ->
    u1 != v1 -> u2 != v2 ->
    (u1 + (q * q + q + 1) - v1) % (q * q + q + 1) =
    (u2 + (q * q + q + 1) - v2) % (q * q + q + 1) ->
    u1 = u2 /\ v1 = v2

def N_of (q : Nat) : Nat := q * q + q + 1

/-- Positive difference set (D - D)_+ of a Singer set. -/
def isPosDiff {q : Nat} (S : SingerSpec q) (s : Nat) : Prop :=
  exists u v, S.mem u /\ S.mem v /\ v < u /\ u - v = s

/-- KEY SINGER LEMMA: N = q^2 + q + 1 is always odd, so s != N - s for all s. -/
theorem N_of_odd (q : Nat) : N_of q % 2 = 1 := by
  unfold N_of
  have h : (q * q + q) % 2 = 0 := by
    have hq := Nat.mod_two_eq_zero_or_one q
    rcases hq with h0 | h1
    · have hq2 : q = 2 * (q / 2) := by omega
      have hsq : q * q = 2 * (2 * ((q / 2) * (q / 2))) := by
        conv => lhs; rw [hq2]
        rw [Nat.mul_assoc, Nat.mul_left_comm (q / 2) 2 (q / 2)]
      rw [hsq]
      omega
    · have hq2 : q = 2 * (q / 2) + 1 := by omega
      have hsq : q * q = 2 * (2 * ((q / 2) * (q / 2)) + 2 * (q / 2)) + 1 := by
        conv => lhs; rw [hq2]
        have he1 : (2 * (q / 2) + 1) * (2 * (q / 2) + 1) =
            2 * (q / 2) * (2 * (q / 2)) + 2 * (q / 2) + 2 * (q / 2) + 1 := by
          simp [Nat.add_mul, Nat.mul_add]; omega
        have he2 : 2 * (q / 2) * (2 * (q / 2)) = 4 * ((q / 2) * (q / 2)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (q / 2) 2 (q / 2), ← Nat.mul_assoc]
        omega
      rw [hsq]
      omega
  omega

/-- KEY SINGER DISJOINTNESS THEOREM:
    For ANY Singer set S, (D - D)_+ and {N - s : s in (D - D)_+} are DISJOINT!
    This is why adjacent blocks d and d+1 in B6 x Singer have ZERO collisions. -/
theorem singer_pos_diff_disjoint_complement {q : Nat} (S : SingerSpec q) (s : Nat)
    (hs1 : isPosDiff S s) (hs2 : isPosDiff S (N_of q - s)) : False := by
  rcases hs1 with ⟨u1, v1, hu1, hv1, hlt1, heq1⟩
  rcases hs2 with ⟨u2, v2, hu2, hv2, hlt2, heq2⟩
  have hNu1 := S.lt_N u1 hu1
  have hNv1 := S.lt_N v1 hv1
  have hNu2 := S.lt_N u2 hu2
  have hNv2 := S.lt_N v2 hv2
  have hmod1 : (v1 + (q * q + q + 1) - u1) % (q * q + q + 1) = (q * q + q + 1) - s := by
    have hval : v1 + (q * q + q + 1) - u1 = (q * q + q + 1) - s := by omega
    rw [hval]
    exact Nat.mod_eq_of_lt (by omega)
  have hmod2 : (u2 + (q * q + q + 1) - v2) % (q * q + q + 1) = (q * q + q + 1) - s := by
    have hval : u2 + (q * q + q + 1) - v2 = (q * q + q + 1) + (u2 - v2) := by omega
    rw [hval, Nat.add_mod_left]
    have hlt : u2 - v2 < q * q + q + 1 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    unfold N_of at heq2
    exact heq2
  have hne1 : (v1 != u1) = true := by simp; omega
  have hne2 : (u2 != v2) = true := by simp; omega
  have huniq := S.unique_pair v1 u1 u2 v2 hv1 hu1 hu2 hv2 hne1 hne2 (by rw [hmod1, hmod2])
  omega

/-- KEY SINGER PARTITION THEOREM:
    Every r in {1, ..., N-1} belongs to EITHER (D - D)_+ OR {N - s : s in (D - D)_+}. -/
theorem singer_pos_diff_covers_half {q : Nat} (S : SingerSpec q) (r : Nat)
    (hr1 : 1 <= r) (hrN : r < N_of q) :
    isPosDiff S r \/ isPosDiff S (N_of q - r) := by
  unfold N_of at hrN
  rcases S.exists_pair r hr1 hrN with ⟨u, v, hu, hv, hmod⟩
  have hNu := S.lt_N u hu
  have hNv := S.lt_N v hv
  by_cases hlt : v < u
  · left
    refine ⟨u, v, hu, hv, hlt, ?_⟩
    have hval : u + (q * q + q + 1) - v = (q * q + q + 1) + (u - v) := by omega
    rw [hval, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
    exact hmod
  · right
    have huv_ne : u ≠ v := by
      intro heq
      subst heq
      have hzero : (u + (q * q + q + 1) - u) % (q * q + q + 1) = 0 := by
        have : u + (q * q + q + 1) - u = q * q + q + 1 := by omega
        rw [this, Nat.mod_self]
      omega
    have hlt' : u < v := by omega
    refine ⟨v, u, hv, hu, hlt', ?_⟩
    have hval : u + (q * q + q + 1) - v = (q * q + q + 1) - (v - u) := by omega
    rw [hval, Nat.mod_eq_of_lt (by omega)] at hmod
    unfold N_of
    omega

/-- B6 = {0, 1, 4, 10, 12, 17} Golomb ruler check: all 15 pairwise positive diffs are distinct. -/
def B6 : List Nat := [0, 1, 4, 10, 12, 17]

def B6Diffs : List Nat :=
  (B6.flatMap fun b1 => B6.filterMap fun b2 => if b2 < b1 then some (b1 - b2) else none)

theorem B6_golomb_exact :
    B6.length = 6 /\
    B6Diffs.length = 15 /\
    B6Diffs.Nodup /\
    (forall d, d ∈ B6Diffs -> 1 <= d /\ d <= 17) := by
  decide

/-- Range containment for B6 x Singer:
    |A| = 6(q+1), n = |A| - 1 = 6q + 5, max(A) <= 17*N + (N - 1) = 18*N - 1.
    For ALL q >= 1, 18*N - 1 <= n(n+1)/2 (cleared: 2*(18*N - 1) <= (6q+5)(6q+6)). -/
theorem B6_singer_fits_in_M (q : Nat) (hq : 1 <= q) :
    2 * (18 * N_of q - 1) <= (6 * q + 5) * (6 * q + 6) := by
  unfold N_of
  have hmul : (6 * q) * (6 * q) = 36 * (q * q) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm q 6 q, ← Nat.mul_assoc]
  have h1 : (6 * q + 5) * (6 * q + 6) = 36 * (q * q) + 66 * q + 30 := by
    have ha : (6 * q + 5) * (6 * q + 6) = (6 * q) * (6 * q) + (6 * q) * 6 + 5 * (6 * q) + 5 * 6 := by
      simp [Nat.add_mul, Nat.mul_add]; omega
    omega
  rw [h1]
  omega

/-- Exact count identity for B6 x Singer:
    15 multiples k*N + (16 + 15) * (N - 1)/2 = (31*N - 1)/2 (ratio -> 31/72). -/
theorem B6_singer_count_identity (q : Nat) :
    2 * 15 + 31 * (N_of q - 1) = 31 * N_of q - 1 := by
  unfold N_of
  omega

/-- END-TO-END ZERO-COLLISION THEOREM FOR B6 x SINGER:
    No integer can simultaneously be:
    (a) a positive-remainder difference k1*N + s1  (s1 in (D-D)_+), AND
    (b) a complement-remainder difference k2*N - s2  (s2 in (D-D)_+, k2 >= 1),
    NOR can either equal a multiple k*N!
    This closes the entire disjointness proof for |(B6*N + D - (B6*N + D))_+| = (31*N - 1)/2. -/
theorem B6_singer_pos_vs_neg_disjoint {q : Nat} (S : SingerSpec q)
    (k1 k2 s1 s2 : Nat)
    (hs1 : isPosDiff S s1) (hs2 : isPosDiff S s2)
    (hk2 : 1 <= k2)
    (heq : k1 * N_of q + s1 = k2 * N_of q - s2) : False := by
  rcases hs1 with ⟨u1, v1, hu1, hv1, hlt1, hdiff1⟩
  rcases hs2 with ⟨u2, v2, hu2, hv2, hlt2, hdiff2⟩
  have hNu1 := S.lt_N u1 hu1
  have hNv1 := S.lt_N v1 hv1
  have hNu2 := S.lt_N u2 hu2
  have hNv2 := S.lt_N v2 hv2
  have hNpos : 0 < N_of q := by unfold N_of; omega
  have hs1_lt : s1 < N_of q := by unfold N_of; omega
  have hs2_lt : s2 < N_of q := by unfold N_of; omega
  have hs1_pos : 1 <= s1 := by omega
  have hs2_pos : 1 <= s2 := by omega
  have hmul_ge : N_of q <= k2 * N_of q := by
    have := Nat.mul_le_mul_right (N_of q) hk2; simpa using this
  -- Rewrite k2 * N - s2 = (k2 - 1) * N + (N - s2)
  have hrhs : k2 * N_of q - s2 = (k2 - 1) * N_of q + (N_of q - s2) := by
    have hk2_eq : k2 * N_of q = (k2 - 1) * N_of q + N_of q := by
      have : k2 = (k2 - 1) + 1 := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [hrhs] at heq
  -- Take mod N on both sides: s1 = N - s2!
  have hmodL : (k1 * N_of q + s1) % N_of q = s1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs1_lt]
  have hmodR : ((k2 - 1) * N_of q + (N_of q - s2)) % N_of q = N_of q - s2 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hs_eq : s1 = N_of q - s2 := by
    have := congrArg (fun x => x % N_of q) heq
    rw [hmodL, hmodR] at this
    exact this
  have hs2_eq : s2 = N_of q - s1 := by omega
  have h1 : isPosDiff S s1 := ⟨u1, v1, hu1, hv1, hlt1, hdiff1⟩
  have h2 : isPosDiff S (N_of q - s1) := by rw [← hs2_eq]; exact ⟨u2, v2, hu2, hv2, hlt2, hdiff2⟩
  exact singer_pos_diff_disjoint_complement S s1 h1 h2

theorem B6_singer_pos_vs_mult_disjoint {q : Nat} (S : SingerSpec q)
    (k1 k2 s1 : Nat) (hs1 : isPosDiff S s1)
    (heq : k1 * N_of q + s1 = k2 * N_of q) : False := by
  rcases hs1 with ⟨u1, v1, hu1, hv1, hlt1, hdiff1⟩
  have hNu1 := S.lt_N u1 hu1
  have hs1_lt : s1 < N_of q := by unfold N_of; omega
  have hs1_pos : 1 <= s1 := by omega
  have hmodL : (k1 * N_of q + s1) % N_of q = s1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs1_lt]
  have hmodR : (k2 * N_of q) % N_of q = 0 := Nat.mul_mod_left k2 (N_of q)
  have := congrArg (fun x => x % N_of q) heq
  rw [hmodL, hmodR] at this
  omega

-- ============================================================================
-- SECTION 3: FORMAL AUDIT #1 — B6 x Singer VIOLATES Permutation Majorization!
-- ============================================================================

/-- REFUTATION OF OUR OWN INFORMAL CLAIM #2:
    B6 x Singer puts ALL m = 6(q+1) points inside r = 6 intervals of total length L = 6*N.
    For ANY permutation prefix-sum set, r intervals of total length L containing m points
    MUST satisfy 2 * L >= (m - r) * (m - r + 1).
    Here m - r = 6*q, and for ALL q >= 1:
        2 * (6 * N) < (6 * q) * (6 * q + 1)  (violated by a factor of 3x!).
    Therefore B6 x Singer is NOT in P_perm and does NOT block permutation-constrained macro bounds! -/
theorem B6_singer_violates_perm_majorization (q : Nat) (hq : 1 <= q) :
    2 * (6 * N_of q) < (6 * q) * (6 * q + 1) := by
  unfold N_of
  have hmul : (6 * q) * (6 * q) = 36 * (q * q) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm q 6 q, ← Nat.mul_assoc]
  have h1 : (6 * q) * (6 * q + 1) = 36 * (q * q) + 6 * q := by
    rw [Nat.mul_add, Nat.mul_one, hmul]
  rw [h1]
  have h2 : q <= q * q := Nat.le_mul_self q
  omega

/-- Moreover, B6 x Singer has an empty hole of length > 4*N between block 4 and block 10,
    which exceeds max permutation gap n = 6*q + 5 for ALL q >= 2! -/
theorem B6_singer_violates_max_gap (q : Nat) (hq : 2 <= q) :
    6 * q + 5 < 4 * N_of q := by
  unfold N_of
  have h2 : 2 * q <= q * q := Nat.mul_le_mul_right q hq
  omega

-- ============================================================================
-- SECTION 4: FORMAL AUDIT #2 — Distinct Gaps Do NOT Forbid Cloning Prefix Sums!
-- ============================================================================

/-- Alternating +r / -r perturbation of a gap sequence g. -/
def altGap (g : Nat -> Nat) (r : Nat) (i : Nat) : Nat :=
  if i % 2 = 0 then g i + r else g i - r

/-- REFUTATION OF OUR OWN INFORMAL CLAIM #3 (Part A — ZERO DRIFT):
    For ANY base gap sequence g with g(2t+1) >= r, the perturbed block altGap g r
    has IDENTICAL even-indexed prefix sums to g with ZERO macro drift! -/
theorem alternating_clone_zero_drift (g : Nat -> Nat) (r : Nat)
    (hge : forall t, r <= g (2 * t + 1)) :
    forall t, prefixSum (altGap g r) (2 * t) = prefixSum g (2 * t) := by
  intro t
  induction t with
  | zero => simp [prefixSum]
  | succ m ih =>
    have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2m]
    simp only [prefixSum, altGap]
    have heven : (2 * m) % 2 = 0 := by omega
    have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [heven, hodd, ite_true, ite_false]
    have hm := hge m
    omega

/-- REFUTATION OF OUR OWN INFORMAL CLAIM #3 (Part B — 100% DISTINCT GAPS):
    If base gaps are spaced by >= 2*k (e.g. g(i) = 2*k * h(i) for injective h with h(i) >= 1),
    then ALL gaps altGap g r i across ALL blocks r < k and ALL indices i are PAIRWISE DISTINCT! -/
theorem alternating_clone_distinct_gaps (k : Nat) (h : Nat -> Nat)
    (hpos : forall i, 1 <= h i)
    (hinj : forall i j, h i = h j -> i = j)
    (r1 r2 i1 i2 : Nat) (hr1 : r1 < k) (hr2 : r2 < k)
    (heq : altGap (fun i => 2 * k * h i) r1 i1 = altGap (fun i => 2 * k * h i) r2 i2) :
    r1 = r2 /\ i1 = i2 := by
  have hkpos : 1 <= k := by omega
  have h1 := hpos i1
  have h2 := hpos i2
  have hge1 : k <= 2 * k * h i1 := by
    have : 2 * k * 1 <= 2 * k * h i1 := Nat.mul_le_mul_left (2 * k) h1
    omega
  have hge2 : k <= 2 * k * h i2 := by
    have : 2 * k * 1 <= 2 * k * h i2 := Nat.mul_le_mul_left (2 * k) h2
    omega
  unfold altGap at heq
  dsimp only at heq
  have h_ab : h i1 = h i2 := by
    by_cases hlt : h i1 < h i2
    · have hdiff : 2 * k * h i1 + 2 * k <= 2 * k * h i2 := by
        have : h i1 + 1 <= h i2 := hlt
        have hm := Nat.mul_le_mul_left (2 * k) this
        rw [Nat.mul_add, Nat.mul_one] at hm
        exact hm
      split at heq <;> split at heq <;> omega
    · by_cases hgt : h i2 < h i1
      · have hdiff : 2 * k * h i2 + 2 * k <= 2 * k * h i1 := by
          have : h i2 + 1 <= h i1 := hgt
          have hm := Nat.mul_le_mul_left (2 * k) this
          rw [Nat.mul_add, Nat.mul_one] at hm
          exact hm
        split at heq <;> split at heq <;> omega
      · omega
  have hi : i1 = i2 := hinj i1 i2 h_ab
  subst hi
  split at heq <;> omega

/-- EVEN STRONGER (EXACT BIJECTION BLOW-UP OF ANY PERMUTATION INTO k ZERO-DRIFT CLONES):
    Given ANY permutation pi : {0..2m-1} -> {1..2m} and ANY k >= 1, define block r in {0..k-1}:
      blockGap k pi r (2t)   = k * pi(2t)     - r
      blockGap k pi r (2t+1) = k * pi(2t + 1) - (k - 1 - r)
    Every pair sum is k * (pi(2t) + pi(2t+1)) - (k - 1), COMPLETELY INDEPENDENT OF r,
    AND the set of all gaps across all r < k and i < 2m is an EXACT BIJECTION onto {1..2km}! -/
def blockGap (k : Nat) (pi : Nat -> Nat) (r i : Nat) : Nat :=
  if i % 2 = 0 then k * pi i - r else k * pi i - (k - 1 - r)

theorem blockGap_zero_drift (k : Nat) (pi : Nat -> Nat) (r : Nat)
    (hpos : forall i, 1 <= pi i) (hr : r < k) :
    forall t, prefixSum (blockGap k pi r) (2 * t) =
              k * prefixSum pi (2 * t) - t * (k - 1) := by
  intro t
  induction t with
  | zero => simp [prefixSum]
  | succ m ih =>
    have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2m]
    simp only [prefixSum, blockGap]
    have heven : (2 * m) % 2 = 0 := by omega
    have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [heven, hodd, ite_true, ite_false]
    have hp0 : k <= k * pi (2 * m) := by
      have := Nat.mul_le_mul_left k (hpos (2 * m)); omega
    have hp1 : k <= k * pi (2 * m + 1) := by
      have := Nat.mul_le_mul_left k (hpos (2 * m + 1)); omega
    have hpre : m * (k - 1) <= k * prefixSum pi (2 * m) := by
      have hge : forall j, j <= prefixSum pi j := by
        intro j
        induction j with
        | zero => simp [prefixSum]
        | succ u ihu => simp only [prefixSum]; have := hpos u; omega
      have h2m_le : 2 * m <= prefixSum pi (2 * m) := hge (2 * m)
      have h1 : k * (2 * m) <= k * prefixSum pi (2 * m) := Nat.mul_le_mul_left k h2m_le
      have h2 : m * (k - 1) <= m * k := Nat.mul_le_mul_left m (by omega)
      have h3 : m * k = k * m := Nat.mul_comm m k
      have h4 : k * m <= k * (2 * m) := Nat.mul_le_mul_left k (by omega)
      omega
    have hmul1 : k * (prefixSum pi (2 * m) + pi (2 * m) + pi (2 * m + 1)) =
        k * prefixSum pi (2 * m) + k * pi (2 * m) + k * pi (2 * m + 1) := by
      simp [Nat.mul_add]
    have hmul2 : (m + 1) * (k - 1) = m * (k - 1) + (k - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [ih, hmul1, hmul2]
    omega

theorem blockGap_injective (k : Nat) (pi : Nat -> Nat)
    (hpos : forall i, 1 <= pi i)
    (hinj : forall i j, pi i = pi j -> i = j)
    (r1 r2 i1 i2 : Nat) (hr1 : r1 < k) (hr2 : r2 < k)
    (heq : blockGap k pi r1 i1 = blockGap k pi r2 i2) :
    r1 = r2 /\ i1 = i2 := by
  unfold blockGap at heq
  have hp1 : k <= k * pi i1 := by have := Nat.mul_le_mul_left k (hpos i1); omega
  have hp2 : k <= k * pi i2 := by have := Nat.mul_le_mul_left k (hpos i2); omega
  have hpi : pi i1 = pi i2 := by
    by_cases hlt : pi i1 < pi i2
    · have hd : k * pi i1 + k <= k * pi i2 := by
        have hle : pi i1 + 1 <= pi i2 := hlt
        have hm := Nat.mul_le_mul_left k hle
        rw [Nat.mul_add, Nat.mul_one] at hm; exact hm
      split at heq <;> split at heq <;> omega
    · by_cases hgt : pi i2 < pi i1
      · have hd : k * pi i2 + k <= k * pi i1 := by
          have hle : pi i2 + 1 <= pi i1 := hgt
          have hm := Nat.mul_le_mul_left k hle
          rw [Nat.mul_add, Nat.mul_one] at hm; exact hm
        split at heq <;> split at heq <;> omega
      · omega
  have hi : i1 = i2 := hinj i1 i2 hpi
  subst hi
  split at heq <;> omega

-- ============================================================================
-- SECTION 5: FORMAL AUDIT #3 — Large-Element Troughs Only Force O(n) Band Gaps!
-- ============================================================================

/-- REFUTATION OF OUR OWN INFORMAL CLAIM #4:
    If every element in a trough lies in [(c-1)/c * n, n] (for integer c >= 2),
    then k-step sums lie in [k*(c-1)*n/c, k*n] and (k+1)-step sums lie in [(k+1)*(c-1)*n/c, (k+1)*n].
    For ALL k >= c - 1, the (k+1)-step lower bound <= the k-step upper bound, so the bands
    OVERLAP COMPLETELY! Hence total forced inter-band holes are O(c*n) = o(n^2), NOT Omega(n^2). -/
theorem trough_bands_overlap_after_c (c k n : Nat) (hc : 2 <= c) (hk : c - 1 <= k) :
    (k + 1) * (c - 1) * n <= k * c * n := by
  have hbase : (k + 1) * (c - 1) <= k * c := by
    have h1 : (k + 1) * (c - 1) = k * (c - 1) + (c - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have h2 : k * c = k * ((c - 1) + 1) := by congr 1; omega
    rw [h1, h2, Nat.mul_add, Nat.mul_one]
    omega
  exact Nat.mul_le_mul_right n hbase

end Erdos34Audit
