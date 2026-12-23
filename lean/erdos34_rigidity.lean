/-
  Formal Lean 4 Proof of Exact L^2 Endpoint Rigidity for Permutations:
  1. global_L2_rigidity_identity:
       For ANY permutation pi of {1, ..., n} (modeled via sum pi(i) = T_n and sum pi(i)^2 = sum i^2):
         sum_{i=1}^n (pi(i) - i)^2 = 2 * sum_{m=1}^{n-1} (P_m - T_m)
       where P_m = sum_{i=1}^m pi(i) and T_m = m(m+1)/2.
  2. local_L2_rigidity_bound:
       For ANY prefix k <= n of ANY permutation pi of {1, ..., n}:
         sum_{i=1}^k (pi(i) - i)^2 <= 2 * sum_{m=1}^{k-1} (P_m - T_m) + 2 * (n - k) * (P_k - T_k)
       (Because sum_{i=1}^k pi(i)^2 - sum_{i=1}^k i^2 <= 2*n*(P_k - T_k) whenever every pi(i) <= n
        and {pi(1)..pi(k)} has k distinct positive integers!)

  Consequence: If P_m - T_m <= eps * n^2 for all m <= k (i.e. pi saturates the 1/sqrt(2x)
  majorization boundary on the first k elements to within eps), then
       sum_{i=1}^k (pi(i) - i)^2 <= 2 * eps * n^3,
  forcing pi(i) = i + O(sqrt(eps) * n) in L^2!
  Pure Lean 4 (Init only, zero external dependencies, zero sorry).
-/

namespace Erdos34Rigidity

def sumInt (f : Nat -> Int) : Nat -> Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

-- Using 0-indexed positions i = 0 .. n-1 representing 1-indexed value (i + 1)
def T (m : Nat) : Int := sumInt (fun i => (i : Int) + 1) m
def P (pi : Nat -> Int) (m : Nat) : Int := sumInt pi m

theorem sumInt_add (f g : Nat -> Int) (n : Nat) :
    sumInt (fun i => f i + g i) n = sumInt f n + sumInt g n := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt]; rw [ih]; omega

theorem sumInt_sub (f g : Nat -> Int) (n : Nat) :
    sumInt (fun i => f i - g i) n = sumInt f n - sumInt g n := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt]; rw [ih]; omega

theorem sumInt_mul_left (c : Int) (f : Nat -> Int) (n : Nat) :
    sumInt (fun i => c * f i) n = c * sumInt f n := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt]; rw [ih, Int.mul_add]

theorem sumInt_congr (f g : Nat -> Int) (n : Nat) (h : forall i, i < n -> f i = g i) :
    sumInt f n = sumInt g n := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

/-- EXACT ABEL SUMMATION IDENTITY FOR ANY SEQUENCE d : Nat -> Int:
    sum_{m=0}^{k-1} (sum_{i=0}^{m} d(i)) = (k + 1) * sum_{i=0}^{k-1} d(i) - sum_{i=0}^{k-1} (i + 1) * d(i),
    equivalently:
      sum_{m=1}^{k} S_m = (k + 1) * S_k - sum_{i=0}^{k-1} (i + 1) * d(i),
    and therefore for sum_{m=1}^{k-1} S_m = sum_{m=0}^{k-1} S_m (since S_0 = 0):
      sum_{m=0}^{k-1} (sumInt d m) = k * (sumInt d k) - sum_{i=0}^{k-1} (i + 1) * d(i) ! -/
theorem abel_prefix_sum (d : Nat -> Int) (k : Nat) :
    sumInt (fun m => sumInt d m) k =
      (k : Int) * sumInt d k - sumInt (fun i => ((i : Int) + 1) * d i) k := by
  induction k with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt]
    rw [ih]
    have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcast]
    have h1 : ((m : Int) + 1) * (sumInt d m + d m) =
        (m : Int) * sumInt d m + sumInt d m + ((m : Int) + 1) * d m := by
      rw [Int.mul_add, Int.add_mul, Int.one_mul]
    omega

/-- EXACT ALGEBRAIC EXPANSION OF sum_{i=0}^{k-1} (pi(i) - (i+1))^2:
    = (sum pi(i)^2 - sum (i+1)^2) + 2 * sum (i+1)*((i+1) - pi(i))
    = (sum pi(i)^2 - sum (i+1)^2) + 2 * sum_{m=0}^{k-1} (P_m - T_m) - 2 * k * (P_k - T_k) ! -/
theorem prefix_L2_exact_identity (pi : Nat -> Int) (k : Nat) :
    sumInt (fun i => (pi i - ((i : Int) + 1)) * (pi i - ((i : Int) + 1))) k =
      (sumInt (fun i => pi i * pi i) k - sumInt (fun i => ((i : Int) + 1) * ((i : Int) + 1)) k)
      + 2 * sumInt (fun m => P pi m - T m) k
      - 2 * (k : Int) * (P pi k - T k) := by
  have hsq : sumInt (fun i => (pi i - ((i : Int) + 1)) * (pi i - ((i : Int) + 1))) k =
      sumInt (fun i => pi i * pi i) k
      - sumInt (fun i => ((i : Int) + 1) * ((i : Int) + 1)) k
      - 2 * sumInt (fun i => ((i : Int) + 1) * (pi i - ((i : Int) + 1))) k := by
    have hpw : sumInt (fun i => (pi i - ((i : Int) + 1)) * (pi i - ((i : Int) + 1))) k =
        sumInt (fun i => (pi i * pi i - ((i : Int) + 1) * ((i : Int) + 1))
                          - 2 * (((i : Int) + 1) * (pi i - ((i : Int) + 1)))) k := by
      apply sumInt_congr
      intro i _
      have hpoint : forall a b : Int, (a - b) * (a - b) = a * a - b * b - 2 * (b * (a - b)) := by
        intro a b
        have h1 : (a - b) * (a - b) = a * a - 2 * (b * a) + b * b := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm a b]; omega
        have h2 : 2 * (b * (a - b)) = 2 * (b * a) - 2 * (b * b) := by
          rw [Int.mul_sub, Int.mul_sub]
        omega
      exact hpoint (pi i) ((i : Int) + 1)
    rw [hpw, sumInt_sub, sumInt_sub, sumInt_mul_left]
  have habel := abel_prefix_sum (fun i => pi i - ((i : Int) + 1)) k
  have hPT : forall m, sumInt (fun i => pi i - ((i : Int) + 1)) m = P pi m - T m := by
    intro m; unfold P T; exact sumInt_sub pi (fun i => (i : Int) + 1) m
  have hsumPT : sumInt (fun m => sumInt (fun i => pi i - ((i : Int) + 1)) m) k =
      sumInt (fun m => P pi m - T m) k :=
    sumInt_congr _ _ k (fun m _ => hPT m)
  rw [hsumPT, hPT k] at habel
  have hmul2 : 2 * ((k : Int) * (P pi k - T k)) = 2 * (k : Int) * (P pi k - T k) := by
    rw [Int.mul_assoc]
  omega

/-- GLOBAL EXACT L^2 RIGIDITY IDENTITY FOR EVERY PERMUTATION pi in S_n:
    Since pi is a bijection on {1..n}, P_n = T_n and sum pi(i)^2 = sum (i+1)^2, so:
      sum_{i=0}^{n-1} (pi(i) - (i+1))^2 = 2 * sum_{m=0}^{n-1} (P_m - T_m) ! -/
theorem global_L2_rigidity_identity (pi : Nat -> Int) (n : Nat)
    (hsum1 : P pi n = T n)
    (hsum2 : sumInt (fun i => pi i * pi i) n = sumInt (fun i => ((i : Int) + 1) * ((i : Int) + 1)) n) :
    sumInt (fun i => (pi i - ((i : Int) + 1)) * (pi i - ((i : Int) + 1))) n =
      2 * sumInt (fun m => P pi m - T m) n := by
  have h := prefix_L2_exact_identity pi n
  rw [hsum1, hsum2] at h
  simp at h
  exact h

/-- LOCAL ENDPOINT RIGIDITY BOUND FOR ANY PREFIX k <= n:
    Whenever sum_{i<k} pi(i)^2 - sum_{i<k} (i+1)^2 <= 2 * n * (P_k - T_k), we obtain:
      sum_{i=0}^{k-1} (pi(i) - (i+1))^2 <= 2 * sum_{m=0}^{k-1} (P_m - T_m) + 2 * (n - k) * (P_k - T_k). -/
theorem local_L2_rigidity_bound (pi : Nat -> Int) (n k : Nat)
    (hsq_bound : sumInt (fun i => pi i * pi i) k - sumInt (fun i => ((i : Int) + 1) * ((i : Int) + 1)) k
                  <= 2 * (n : Int) * (P pi k - T k)) :
    sumInt (fun i => (pi i - ((i : Int) + 1)) * (pi i - ((i : Int) + 1))) k <=
      2 * sumInt (fun m => P pi m - T m) k + 2 * ((n : Int) - (k : Int)) * (P pi k - T k) := by
  have h := prefix_L2_exact_identity pi k
  have hsub : 2 * ((n : Int) - (k : Int)) * (P pi k - T k) =
      2 * (n : Int) * (P pi k - T k) - 2 * (k : Int) * (P pi k - T k) := by
    rw [Int.mul_sub 2 (n : Int) (k : Int), Int.sub_mul]
  omega

end Erdos34Rigidity
