/-
  Erdős Problem #34: the closed form of the two-sided ceiling for K equal steps
  (claim CNT-76; Theorem 2 of the Book Proof, `synthesis/two_sided_kstep_book_proof.md`).
  Core Lean 4 only: no imports, no Mathlib, no `sorry`, no `native_decide`, no custom `axiom`.

  Layout.  The even values are cut into K levels 0, …, K-1 (level l is level l + 1 of the Book Proof); in the
  coordinate u = 4K²·(sum distance from the odd part) level l is a slice of width `wd l = 2l + 1`, and a
  finished slice adds K to `2K²·Λ`.  `bh l = true` puts level l behind the odd part; on each side the slices
  fall in level away from the odd part.  With `H(u) = 2K²·Λ(u) - u` the ceiling is
      C = 5/16 + D + m_L·m_R - ∫ (Λ - 2s)⁺ ds,   N = 96K³·(13/32 - C),
  and `K·N = K·Nsmooth + 6·(2·∫ H⁺ du)`.

  The pieces, each defined from the layout:
  * `D16side`: 16K³·D of one side, the sum over its slices of (2·start + width); `Nsmooth` is
    `96K³·(13/32 - 5/16 - D - m_L·m_R)`.
  * `head2`: 2·∫ H over [0, U m], where `U q` is the end of the q-th front slice counted from the odd part
    when the top levels are in front, by slices: a finished slice with start c and width w contributes
    `K·(2(U - c) - w)`.
  * `Hb q = K(q + m) - U q`: H at the front boundary `U q` once the back has ended.
    `tail2`: 2·∫ H from `U m` to `U (m + d)` by trapezoids; the crossing triangle on the next slice has twice
    the area `a²·w/τ`, a = `Hb (m + d)`, τ = `tau`, the drop of H across that slice.
  * `hfar l`: H at the front boundary that leaves exactly the front levels below l outside.
    `far2`: 2·∫ H over the front slices of the levels below L by trapezoids; beyond the front H falls from S
    to 0, twice the area `S²`; the crossing triangle on the slice of level L has twice the area `a'²·w/σ`.

  Main result `kstep_closed_form`: for every layout, every m with `cnt bh K = m`, every d and L,
      τ·σ·K·N  =  τ·σ·K·[(K-2m)²(K-8m) + 2(K+4m) + 3∑(x-3y)² + 6·FAR + 6·NEAR],
  written without division (`KNnum = KNformula`).  When the levels K-1-(m+d), …, K-1 are in front, the front
  level L lies below them, and `Hb (m+d) > 0 ≥ Hb (m+d+1)`, `hfar L > 0 ≥ hfar (L+1)`, the left side is
  τ·σ·K·N for the ceiling C of the layout: that is the hypothesis of the Book Proof.  The identity itself
  needs none of these conditions.

  Instances `value_K4` … `value_K12`: the level terms N = 24, 15/2, 4/5, 15/2, 1152/35, -27, -408/5, -119,
  -10452/77 of `OWNER_GUESS.md` §3, by evaluation of `KNnum`.

  Not proved here: that the pieces are the integral of the positive part for a given layout (the sign
  pattern of H between the two crossings), and nothing about permutations (that is CNT-77).
-/
set_option autoImplicit false

namespace E34KStep

/-! ## 1. Sums over levels -/

def sumZ (f : Nat → Int) : Nat → Int
  | 0 => 0
  | N + 1 => sumZ f N + f N

/-- `x` if the level is in the set, else 0. -/
def ind (b : Bool) (x : Int) : Int := if b then x else 0

/-- The width of level l. -/
def wd (l : Nat) : Int := 2 * l + 1

/-- The number of levels of s below l. -/
def cnt (s : Nat → Bool) (l : Nat) : Int := sumZ (fun x => ind (s x) 1) l

/-- The total width of the levels of s below l. -/
def wsum (s : Nat → Bool) (l : Nat) : Int := sumZ (fun x => ind (s x) (wd x)) l

/-- The total width of the levels of s above l: the start of the slice of level l on its side. -/
def above (s : Nat → Bool) (K l : Nat) : Int := wsum s K - wsum s (l + 1)

/-- 16K³·D of one side: the sum over its slices of (2·start + width). -/
def D16side (s : Nat → Bool) (K : Nat) : Int :=
  sumZ (fun l => ind (s l) (2 * above s K l + wd l)) K

/-- The same in rank form: (2·rank - 1)·width, the rank counted from the far end. -/
def rankSum (s : Nat → Bool) (K : Nat) : Int :=
  sumZ (fun l => ind (s l) ((2 * cnt s l + 1) * wd l)) K

theorem side_aux (s : Nat → Bool) (T : Int) : ∀ N,
    sumZ (fun l => ind (s l) (2 * (T - wsum s (l + 1)) + wd l)) N =
      rankSum s N + 2 * (T - wsum s N) * cnt s N := by
  intro N
  induction N with
  | zero => simp [sumZ, rankSum, cnt]
  | succ N ih =>
    simp only [sumZ, rankSum, cnt, wsum] at ih ⊢
    cases s N <;> simp only [ind] at ih ⊢ <;> grind

/-- Reversing the double sum: the two forms of 16K³·D agree. -/
theorem D16side_eq_rankSum (s : Nat → Bool) (K : Nat) : D16side s K = rankSum s K := by
  have h := side_aux s (wsum s K) K
  unfold D16side above
  rw [h]; grind

/-! ## 2. Prefix identities -/

def front (bh : Nat → Bool) : Nat → Bool := fun x => !bh x

theorem sum_wd_sq : ∀ N : Nat, 3 * sumZ (fun l => wd l * wd l) N = (N : Int) * (4 * N * N - 1) := by
  intro N
  induction N with
  | zero => simp [sumZ]
  | succ N ih =>
    have hc : ((N + 1 : Nat) : Int) = (N : Int) + 1 := by omega
    have hw : wd N = 2 * (N : Int) + 1 := rfl
    simp only [sumZ]
    rw [hc, hw]
    grind

theorem cnt_front (bh : Nat → Bool) : ∀ N : Nat, cnt (front bh) N = (N : Int) - cnt bh N := by
  intro N
  induction N with
  | zero => simp [cnt, sumZ]
  | succ N ih =>
    simp only [cnt, sumZ, front] at ih ⊢
    cases bh N <;> simp only [ind] at ih ⊢ <;> grind

/-- The sum of the squares of the widths of the levels behind. -/
def X2 (bh : Nat → Bool) (N : Nat) : Int := sumZ (fun l => ind (bh l) (wd l * wd l)) N

/-- Step 1 of the Book Proof, for every prefix of the levels. -/
theorem smooth_prefix (bh : Nat → Bool) : ∀ N : Nat,
    2 * (rankSum (front bh) N + rankSum bh N) =
      2 * sumZ (fun l => wd l * wd l) N - 4 * cnt bh N * ((N : Int) * N) - X2 bh N +
        4 * rankSum bh N + cnt bh N := by
  intro N
  induction N with
  | zero => simp [rankSum, sumZ, cnt, X2]
  | succ N ih =>
    have hc := cnt_front bh N
    simp only [rankSum, sumZ, cnt, X2, front, wd] at ih hc ⊢
    cases bh N <;> simp only [ind] at ih hc ⊢ <;> grind

/-- The sum over the levels behind of (2·rank - 1)². -/
def Zsum (bh : Nat → Bool) (N : Nat) : Int :=
  sumZ (fun l => ind (bh l) ((2 * cnt bh l + 1) * (2 * cnt bh l + 1))) N

theorem zsum_closed (bh : Nat → Bool) : ∀ N : Nat,
    3 * Zsum bh N = 4 * (cnt bh N * cnt bh N * cnt bh N) - cnt bh N := by
  intro N
  induction N with
  | zero => simp [Zsum, sumZ, cnt]
  | succ N ih =>
    simp only [Zsum, sumZ, cnt] at ih ⊢
    cases bh N <;> simp only [ind] at ih ⊢ <;> grind

/-- ∑ (x - 3y)² over the levels behind, x the width and y = 2·rank - 1. -/
def sqSum (bh : Nat → Bool) (N : Nat) : Int :=
  sumZ (fun l => ind (bh l) ((wd l - 3 * (2 * cnt bh l + 1)) * (wd l - 3 * (2 * cnt bh l + 1)))) N

theorem sqSum_expand (bh : Nat → Bool) : ∀ N : Nat,
    sqSum bh N = X2 bh N - 6 * rankSum bh N + 9 * Zsum bh N := by
  intro N
  induction N with
  | zero => simp [sqSum, X2, rankSum, Zsum, sumZ]
  | succ N ih =>
    simp only [sqSum, X2, rankSum, Zsum, sumZ, cnt] at ih ⊢
    cases bh N <;> simp only [ind] at ih ⊢ <;> grind

theorem ind_lin (s : Nat → Bool) (c u : Int) (f : Nat → Int) : ∀ N,
    sumZ (fun l => ind (s l) (c * (2 * (u - f l) - wd l))) N =
      2 * c * u * cnt s N - c * sumZ (fun l => ind (s l) (2 * f l + wd l)) N := by
  intro N
  induction N with
  | zero => simp [sumZ, cnt]
  | succ N ih =>
    simp only [sumZ, cnt] at ih ⊢
    cases s N <;> simp only [ind] at ih ⊢ <;> grind

/-! ## 3. The near side: the top levels in front -/

/-- The width of the t-th front slice counted from the odd part, when the top levels are in front. -/
def wtop (K t : Nat) : Int := 2 * K - 2 * t - 1

/-- The end of the first q of these slices. -/
def U (K q : Nat) : Int := sumZ (wtop K) q

theorem U_closed (K : Nat) : ∀ q : Nat, U K q = 2 * q * K - (q : Int) * q := by
  intro q
  induction q with
  | zero => simp [U, sumZ]
  | succ q ih => simp only [U, sumZ, wtop] at ih ⊢; grind

/-- H at the front boundary `U q` once the back has ended: K per finished slice, less u. -/
def Hb (K m q : Nat) : Int := K * (q + m) - U K q

theorem Hb_closed (K m q : Nat) : Hb K m q = (m : Int) * K - q * K + (q : Int) * q := by
  unfold Hb; rw [U_closed]; grind

theorem Hb_step (K m q : Nat) : Hb K m (q + 1) = Hb K m q + K - wtop K q := by
  simp only [Hb, U, sumZ]; grind

def tail2 (K m d : Nat) : Int :=
  sumZ (fun i => (Hb K m (m + i) + Hb K m (m + i + 1)) * wtop K (m + i)) d

/-- The trapezoid part of NEAR: ∑ (g_q + g_{q+1}), q from m to m + d - 1. -/
def nearSum (K m d : Nat) : Int := sumZ (fun i => Hb K m (m + i) + Hb K m (m + i + 1)) d

/-- Telescoping at the near crossing. -/
theorem tail_telescope (K m : Nat) : ∀ d : Nat,
    tail2 K m d = K * nearSum K m d + Hb K m m * Hb K m m - Hb K m (m + d) * Hb K m (m + d) := by
  intro d
  induction d with
  | zero => simp [tail2, nearSum, sumZ]
  | succ d ih =>
    have hs := Hb_step K m (m + d)
    simp only [tail2, nearSum, sumZ] at ih ⊢
    have e : m + (d + 1) = m + d + 1 := by omega
    rw [e]
    grind

theorem sum_lin_quad (c0 c1 c2 : Int) : ∀ n : Nat,
    6 * sumZ (fun t => c0 + c1 * t + c2 * (t * t)) n =
      6 * c0 * n + 3 * c1 * ((n : Int) * n - n) + c2 * (2 * ((n : Int) * n * n) - 3 * ((n : Int) * n) + n) := by
  intro n
  induction n with
  | zero => simp [sumZ]
  | succ n ih => simp only [sumZ]; grind

/-- 2·∫ of the front's part of H over [0, U m], by slices. -/
def headFront2 (K m : Nat) : Int := sumZ (fun t => K * (2 * (U K m - U K t) - wtop K t)) m

theorem headFront_closed (K m : Nat) :
    3 * headFront2 K m = (K : Int) * (6 * m * m * K - 4 * ((m : Int) * m * m) + m) := by
  have hU := U_closed K m
  have hext : ∀ n : Nat, sumZ (fun t => (K : Int) * (2 * (U K m - U K t) - wtop K t)) n =
      sumZ (fun t => ((K : Int) * (2 * U K m - 2 * K + 1)) + ((K : Int) * (2 - 4 * K)) * t +
        (2 * (K : Int)) * ((t : Int) * t)) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn := U_closed K n
      simp only [sumZ, wtop] at ih ⊢
      rw [ih]; grind
  have hq := sum_lin_quad ((K : Int) * (2 * U K m - 2 * K + 1)) ((K : Int) * (2 - 4 * K)) (2 * (K : Int)) m
  unfold headFront2
  rw [hext m]
  grind

/-- 2·∫ of the back's part of H over [0, U m], by slices: all of the back lies within U m. -/
def headBehind2 (bh : Nat → Bool) (K m : Nat) : Int :=
  sumZ (fun l => ind (bh l) (K * (2 * (U K m - above bh K l) - wd l))) K

theorem headBehind_closed (bh : Nat → Bool) (K m : Nat) :
    headBehind2 bh K m = 2 * K * U K m * cnt bh K - K * rankSum bh K := by
  unfold headBehind2
  rw [ind_lin bh K (U K m) (above bh K) K, ← D16side_eq_rankSum]
  rfl

/-- 2·∫ H over [0, U m]. -/
def head2 (bh : Nat → Bool) (K m : Nat) : Int :=
  headFront2 K m + headBehind2 bh K m - U K m * U K m

/-! ## 4. The far side -/

/-- The total width of the back: S. -/
def Stot (bh : Nat → Bool) (K : Nat) : Int := wsum bh K

/-- H at the front boundary that leaves exactly the front levels below l outside. -/
def hfar (bh : Nat → Bool) (K l : Nat) : Int :=
  Stot bh K + wsum (front bh) l - K * cnt (front bh) l

theorem hfar_zero (bh : Nat → Bool) (K : Nat) : hfar bh K 0 = Stot bh K := by
  simp [hfar, wsum, cnt, sumZ]

theorem hfar_step (bh : Nat → Bool) (K l : Nat) :
    hfar bh K (l + 1) = hfar bh K l - ind (front bh l) (K - wd l) := by
  simp only [hfar, wsum, cnt, sumZ]
  cases front bh l <;> simp only [ind] <;> grind

def far2 (bh : Nat → Bool) (K L : Nat) : Int :=
  sumZ (fun l => ind (front bh l) ((hfar bh K l + hfar bh K (l + 1)) * wd l)) L

/-- The trapezoid part of FAR: ∑ (h_{i-1} + h_i) over the front levels below L. -/
def farSum (bh : Nat → Bool) (K L : Nat) : Int :=
  sumZ (fun l => ind (front bh l) (hfar bh K l + hfar bh K (l + 1))) L

/-- Telescoping at the far crossing. -/
theorem far_telescope (bh : Nat → Bool) (K : Nat) : ∀ L : Nat,
    far2 bh K L = K * farSum bh K L - Stot bh K * Stot bh K + hfar bh K L * hfar bh K L := by
  intro L
  induction L with
  | zero => simp only [far2, farSum, sumZ, hfar_zero]; grind
  | succ L ih =>
    have hs := hfar_step bh K L
    simp only [far2, farSum, sumZ] at ih ⊢
    cases h : front bh L <;> simp only [ind, h] at ih hs ⊢ <;> grind

/-! ## 5. The closed form -/

/-- `96K³·(13/32 - 5/16 - D - m_L·m_R)`. -/
def Nsmooth (bh : Nat → Bool) (K m : Nat) : Int :=
  9 * ((K : Int) * K * K) - 6 * (D16side (front bh) K + D16side bh K) - 24 * (K : Int) * m * (K - m)

def poly (K m : Nat) : Int := ((K : Int) - 2 * m) * (K - 2 * m) * (K - 8 * m) + 2 * (K + 4 * m)

/-- τ: the drop of H across the near crossing slice, K - 2p - 1. -/
def tau (K p : Nat) : Int := K - 2 * p - 1

/-- σ: the drop of H across the far crossing slice of level L, K - (2L + 1). -/
def sig (K L : Nat) : Int := K - wd L

/-- `τ·σ·K·N`: K times the smooth part, plus six times twice the clipped integral, cleared of the two
    denominators. -/
def KNnum (bh : Nat → Bool) (K m d L : Nat) : Int :=
  tau K (m + d) * sig K L *
      (K * Nsmooth bh K m + 6 * (head2 bh K m + tail2 K m d + far2 bh K L + Stot bh K * Stot bh K)) +
    6 * sig K L * (Hb K m (m + d) * Hb K m (m + d) * wtop K (m + d)) +
    6 * tau K (m + d) * (hfar bh K L * hfar bh K L * wd L)

/-- `τ·σ·K` times `(K-2m)²(K-8m) + 2(K+4m) + 3∑(x-3y)² + 6·FAR + 6·NEAR`, with
    `FAR = farSum + hfar L²/σ` and `NEAR = nearSum + Hb (m+d)²/τ`. -/
def KNformula (bh : Nat → Bool) (K m d L : Nat) : Int :=
  K * (tau K (m + d) * sig K L *
        (poly K m + 3 * sqSum bh K + 6 * farSum bh K L + 6 * nearSum K m d) +
      6 * tau K (m + d) * (hfar bh K L * hfar bh K L) +
      6 * sig K L * (Hb K m (m + d) * Hb K m (m + d)))

/-- **Theorem 2 of the Book Proof (CNT-76)**, cleared of denominators. -/
theorem kstep_closed_form (bh : Nat → Bool) (K m d L : Nat) (hm : cnt bh K = (m : Int)) :
    KNnum bh K m d L = KNformula bh K m d L := by
  have h1 := smooth_prefix bh K
  have h2 := sum_wd_sq K
  have h3 := zsum_closed bh K
  have h4 := sqSum_expand bh K
  have h5 := tail_telescope K m d
  have h6 := far_telescope bh K L
  have h7 := headFront_closed K m
  have h8 := headBehind_closed bh K m
  have h9 := U_closed K m
  have h10 := Hb_closed K m m
  have h11 : wtop K (m + d) = (K : Int) + tau K (m + d) := by simp only [wtop, tau]; grind
  have h12 : wd L = (K : Int) - sig K L := by simp only [sig]; grind
  have hDf := D16side_eq_rankSum (front bh) K
  have hDb := D16side_eq_rankSum bh K
  unfold KNnum KNformula Nsmooth head2 poly
  rw [hDf, hDb, h11, h12]
  rw [hm] at h1 h3 h8
  generalize tau K (m + d) = τ
  generalize sig K L = σ
  generalize Hb K m (m + d) = a at h5 ⊢
  generalize hfar bh K L = a' at h6 ⊢
  generalize tail2 K m d = TL at h5 ⊢
  generalize nearSum K m d = NS at h5 ⊢
  generalize far2 bh K L = FR at h6 ⊢
  generalize farSum bh K L = FS at h6 ⊢
  generalize Stot bh K = S at h6 ⊢
  generalize headFront2 K m = HF at h7 ⊢
  generalize headBehind2 bh K m = HBh at h8 ⊢
  generalize U K m = Um at h8 h9 ⊢
  generalize Hb K m m = gm at h5 h10
  generalize sqSum bh K = SQ at h4 ⊢
  generalize Zsum bh K = Z at h3 h4
  generalize X2 bh K = X at h1 h4
  generalize rankSum bh K = Y at h1 h4 h8 ⊢
  generalize rankSum (front bh) K = RF at h1 ⊢
  generalize sumZ (fun l => wd l * wd l) K = SK at h1 h2
  generalize (K : Int) = k at *
  generalize (m : Int) = μ at *
  have hgm : gm = μ * μ := by rw [h10]; grind
  subst h4 h5 h6 h8 h9 hgm
  have e1 : 6 * (RF + Y) = 6 * SK - 3 * (4 * μ * (k * k)) - 3 * X + 12 * Y + 3 * μ := by omega
  have e2 : 6 * SK = 2 * (k * (4 * k * k - 1)) := by omega
  have e3 : 27 * Z = 9 * (4 * (μ * μ * μ) - μ) := by omega
  have e4 : 6 * HF = 2 * (k * (6 * μ * μ * k - 4 * (μ * μ * μ) + μ)) := by omega
  clear h1 h2 h3 h7 h10
  -- the part without the two crossings
  have core : k * (9 * (k * k * k) - 6 * (RF + Y) - 24 * k * μ * (k - μ)) +
      (6 * HF + 6 * ((2 * k * (2 * μ * k - μ * μ) * μ - k * Y) -
        (2 * μ * k - μ * μ) * (2 * μ * k - μ * μ) + μ * μ * (μ * μ))) =
      k * ((k - 2 * μ) * (k - 2 * μ) * (k - 8 * μ) + 2 * (k + 4 * μ) + 3 * X - 18 * Y + 27 * Z) := by
    rw [e1, e2, e3, e4]
    clear e1 e2 e3 e4
    grind
  have hmul : ∀ z1 z2 : Int, z1 = z2 → τ * σ * z1 = τ * σ * z2 := fun _ _ hz => by rw [hz]
  have core2 := hmul _ _ core
  clear core e1 e2 e3 e4 hmul
  grind

/-! ## 6. Two facts that tie the pieces to the layout -/

/-- The t-th slice of `wtop` is the slice of level K - 1 - t. -/
theorem wtop_eq_wd (K t : Nat) (ht : t < K) : wtop K t = wd (K - 1 - t) := by
  simp only [wtop, wd]; omega

/-- If the levels K - 1 - (m + d), …, K - 1 are in front, all of the back lies within `U m`: the head
    integral may be taken slice by slice. -/
theorem behind_within (bh : Nat → Bool) (K m d : Nat) (hm : cnt bh K = (m : Int))
    (htop : ∀ l, l < K → K ≤ l + (m + d + 1) → bh l = false) : Stot bh K ≤ U K m := by
  have hpre : ∀ N : Nat, N ≤ K →
      wsum bh N ≤ cnt bh N * (2 * (K : Int) - 2 * (m + d) - 3) ∧ 0 ≤ cnt bh N := by
    intro N
    induction N with
    | zero => intro _; simp [wsum, cnt, sumZ]
    | succ N ih =>
      intro hN
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have ht := htop N (by omega)
      have hw : wsum bh (N + 1) = wsum bh N + ind (bh N) (wd N) := rfl
      have hc : cnt bh (N + 1) = cnt bh N + ind (bh N) 1 := rfl
      rw [hw, hc]
      cases h : bh N
      · have e0 : ∀ x : Int, ind false x = 0 := fun _ => rfl
        rw [e0, e0, Int.add_zero, Int.add_zero]
        exact ⟨ih1, ih2⟩
      · have hlt : N + (m + d + 1) < K := by
          by_cases hcK : K ≤ N + (m + d + 1)
          · have hf := ht hcK
            rw [h] at hf
            exact absurd hf (by decide)
          · omega
        have e1 : ∀ x : Int, ind true x = x := fun _ => rfl
        rw [e1, e1]
        have e : (cnt bh N + 1) * (2 * (K : Int) - 2 * (m + d) - 3) =
            cnt bh N * (2 * (K : Int) - 2 * (m + d) - 3) + (2 * (K : Int) - 2 * (m + d) - 3) := by grind
        have hwd : wd N = 2 * (N : Int) + 1 := rfl
        constructor
        · omega
        · omega
  have h1 := (hpre K (Nat.le_refl K)).1
  rw [hm] at h1
  have h2 := U_closed K m
  have hmm : (0 : Int) ≤ (m : Int) * m := Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg m)
  have hmd : (0 : Int) ≤ (m : Int) * d := Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg d)
  have e : (m : Int) * (2 * (K : Int) - 2 * (m + d) - 3) =
      2 * m * K - 2 * ((m : Int) * m) - 2 * ((m : Int) * d) - 3 * m := by grind
  unfold Stot
  omega

/-! ## 7. No level behind, and the level terms of four to twelve steps -/

/-- With every level in front the smooth part is the whole of N: `K³ + 2K`. -/
theorem smooth_none (K : Nat) : Nsmooth (fun _ => false) K 0 = (K : Int) * K * K + 2 * K := by
  have h1 := smooth_prefix (fun _ => false) K
  have h2 := sum_wd_sq K
  have hz : ∀ (f : Nat → Int), (∀ l, f l = 0) → ∀ N : Nat, sumZ f N = 0 := by
    intro f hf N
    induction N with
    | zero => rfl
    | succ N ih => simp only [sumZ, ih, hf N]; rfl
  have hc : ∀ N : Nat, cnt (fun _ => false) N = 0 := fun N => hz _ (fun _ => rfl) N
  have hr : ∀ N : Nat, rankSum (fun _ => false) N = 0 := fun N => hz _ (fun _ => rfl) N
  have hx : ∀ N : Nat, X2 (fun _ => false) N = 0 := fun N => hz _ (fun _ => rfl) N
  unfold Nsmooth
  rw [D16side_eq_rankSum, D16side_eq_rankSum, hr K]
  rw [hc K, hr K, hx K] at h1
  generalize rankSum (front fun _ => false) K = RF at h1 ⊢
  generalize sumZ (fun l => wd l * wd l) K = SK at h1 h2
  grind

/-- Level 1 of the Book Proof (level 2 there) behind. -/
def behind1 : Nat → Bool := fun l => l == 1

/-- Levels 1 and 3 (levels 2 and 4 there) behind. -/
def behind13 : Nat → Bool := fun l => l == 1 || l == 3

/-- K = 4: τ = 1, σ = 3, `τ·σ·K·N = 288`, so N = 24 and C = 103/256. -/
theorem value_K4 : KNnum behind1 4 1 0 0 = 288 ∧ tau 4 1 * sig 4 0 * 4 * 24 = 288 := by decide

/-- K = 5: N = 15/2, C = 649/1600. -/
theorem value_K5 : 2 * KNnum behind1 5 1 0 0 = tau 5 1 * sig 5 0 * 5 * 15 := by decide

/-- K = 6: N = 4/5, C = 10529/25920. -/
theorem value_K6 : 5 * KNnum behind1 6 1 0 0 = tau 6 1 * sig 6 0 * 6 * 4 := by decide

/-- K = 7: N = 15/2, C = 8913/21952. -/
theorem value_K7 : 2 * KNnum behind1 7 1 0 0 = tau 7 1 * sig 7 0 * 7 * 15 := by decide

/-- K = 8: N = 1152/35, C = 1817/4480. -/
theorem value_K8 : 35 * KNnum behind1 8 1 0 0 = tau 8 1 * sig 8 0 * 8 * 1152 := by decide

/-- K = 9: N = -27, C = 527/1296, above 13/32. -/
theorem value_K9 : KNnum behind13 9 2 0 2 = tau 9 2 * sig 9 2 * 9 * (-27) := by decide

/-- K = 10: N = -408/5. -/
theorem value_K10 : 5 * KNnum behind13 10 2 0 2 = tau 10 2 * sig 10 2 * 10 * (-408) := by decide

/-- K = 11: N = -119. -/
theorem value_K11 : KNnum behind13 11 2 0 0 = tau 11 2 * sig 11 0 * 11 * (-119) := by decide

/-- K = 12: N = -10452/77. -/
theorem value_K12 : 77 * KNnum behind13 12 2 0 0 = tau 12 2 * sig 12 0 * 12 * (-10452) := by decide

end E34KStep
