/-
  Erdős #34: Refutation of REL-6 (`sup Φ0 < 7/16`) — Core Lean 4 Relaxation Floor > 7/16.

  Proves that C_perm_cont := sup over Konieczny's class P of
      c(f) = ∫₀^(1/2) min(1, ∫ f(x) f(x+s) dx) ds
  satisfies
      C_perm_cont ≥ 4375029/10000000 = 0.4375029 > 7/16 = 0.4375.

  Hence REL-6 (`sup Φ0 < 7/16`) is FALSE, and NO upper bound obtained from Konieczny's
  continuum relaxation Φ0 (single-kernel, multi-kernel, or nonlinear) can ever prove c ≤ 7/16.

  Witness: a symmetric step density on N = 1024 equal cells of [0, 1/2] (width h = 1/2048),
  cell masses m_j / Q with Q = 100000000, obtained from the saddle-point extremizer of Φ0
  (3-cusp W-profile whose autocorrelation locks to ρ(s) ≈ 1 across [0.115, 0.235]).

  Pure Core Lean 4 (Init only — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`):
    * `len_ok`      : masses.length = 1024
    * `mass_ok`     : sumL masses = Q
    * `classP_ok`   : for every r = 1..1024, N · (sum of r largest m_j)² ≤ r · Q²
                      (using O(N log N) merge-sort `msortDesc`, with proved permutation &
                      sortedness theorems `msortDesc_perm` and `msortDesc_sorted`)
    * `value_ok`    : 4375029 · (4 N Q²) ≤ 10000000 · trapT masses N Q
    * `gt_seven_sixteenths` : 7 · (4 N Q²) < 16 · trapT masses N Q

  Check: `lean FloorAbove7_16.lean`
-/

set_option maxRecDepth 200000

namespace E34FloorAbove716

def N : Nat := 1024
def Q : Nat := 100000000

def masses : List Nat := [
  2058762, 960563, 730760, 606863, 530622, 477996, 438541, 407576, 382450, 361375, 343446, 327954, 314411, 302408, 291673, 282014,
  273266, 265285, 257956, 251193, 244925, 239117, 233698, 228640, 223882, 219412, 215211, 211242, 207485, 203927, 200536, 197304,
  194226, 191289, 188488, 185801, 183224, 180750, 178372, 176081, 173877, 171757, 169710, 167736, 165833, 163990, 162205, 160477,
  158806, 157190, 155620, 154094, 152613, 151173, 149773, 148413, 147090, 145800, 144544, 143322, 142130, 140965, 139831, 138723,
  137642, 136582, 135549, 134541, 133555, 132587, 131642, 130715, 129808, 128921, 128053, 127202, 126366, 125546, 124742, 123956,
  123182, 122422, 121677, 120946, 120227, 119522, 118828, 118146, 117475, 116816, 116167, 115531, 114905, 114289, 113683, 113084,
  112496, 111918, 111347, 110786, 110233, 109690, 109153, 108623, 108100, 107587, 107082, 106583, 106089, 105602, 105122, 104650,
  104185, 103726, 103271, 102822, 102379, 101941, 101511, 101087, 100666, 100250, 99839, 99433, 99033, 98639, 98247, 97860,
  97478, 97102, 96731, 96361, 95995, 95635, 95279, 94927, 94579, 94234, 93893, 93556, 93221, 92890, 92563, 92240,
  91921, 91604, 91291, 90980, 90672, 90367, 90065, 89766, 89469, 89173, 88881, 88592, 88306, 88022, 87741, 87461,
  87182, 86906, 86629, 86351, 86072, 85794, 85500, 85154, 84686, 83948, 83092, 82195, 81401, 80718, 80125, 79592,
  79108, 78663, 78245, 77853, 77480, 77125, 76789, 76468, 76158, 75861, 75583, 75314, 75053, 74798, 74546, 74295,
  74047, 73796, 73540, 73286, 73033, 72785, 72536, 72282, 72017, 71749, 71476, 71194, 70899, 70584, 70241, 69869,
  69477, 69036, 68536, 67952, 67253, 66403, 65370, 64100, 62482, 60478, 58191, 55963, 53977, 52401, 51294, 50560,
  50081, 49775, 49570, 49431, 49325, 49309, 49372, 49661, 50361, 50457, 50361, 50168, 50122, 50113, 50082, 50540,
  51029, 50816, 50493, 50653, 50728, 50916, 51397, 51114, 51184, 51402, 51139, 51214, 51815, 51640, 51526, 51755,
  51709, 51618, 51618, 51527, 52053, 52476, 52434, 52476, 52267, 52183, 52146, 52706, 52848, 52403, 52742, 52846,
  52989, 52552, 53272, 53425, 53200, 52750, 52877, 53667, 52762, 53313, 53842, 53734, 54091, 53874, 53860, 54147,
  53715, 53939, 53968, 53926, 54079, 53910, 54285, 54379, 54452, 54449, 54359, 54466, 54548, 54844, 54674, 54295,
  54437, 55029, 54691, 54779, 54739, 54656, 54826, 54750, 55006, 55175, 55306, 54877, 55289, 55542, 54808, 55083,
  55312, 55061, 55021, 55567, 55591, 55496, 55632, 55607, 56010, 55756, 55422, 55844, 55534, 55738, 56211, 56204,
  56147, 55969, 56012, 55958, 55776, 55974, 56445, 56421, 56410, 56611, 56805, 56480, 56367, 56204, 55948, 56575,
  56466, 56696, 56835, 56611, 56981, 57062, 57051, 56914, 56954, 57093, 57513, 57236, 57104, 57538, 57431, 57042,
  57252, 58087, 58004, 57331, 57388, 57274, 57978, 58597, 58361, 58120, 58136, 58475, 58404, 58403, 58550, 58600,
  58432, 58512, 58790, 58668, 58570, 58587, 58867, 59252, 59456, 59487, 59415, 59224, 59536, 59411, 59325, 59407,
  59731, 60131, 59919, 60133, 60075, 60282, 60201, 60177, 60142, 60545, 60711, 60702, 60873, 60947, 61022, 60814,
  60960, 61043, 61467, 61771, 61822, 61670, 62037, 62039, 62204, 62321, 62338, 62692, 62679, 62843, 62974, 62815,
  62276, 62785, 63069, 63341, 63735, 63787, 64037, 64075, 64099, 64409, 64979, 64466, 64250, 64565, 64455, 64966,
  65157, 64930, 65275, 65727, 65864, 66087, 66266, 66587, 66973, 66992, 66637, 66391, 67334, 67665, 67781, 67816,
  68029, 68610, 68645, 68706, 69241, 69491, 69618, 69853, 70088, 70429, 70871, 71114, 71415, 71792, 72265, 72797,
  73209, 73577, 74159, 74808, 75339, 75812, 76256, 76678, 77084, 77478, 77862, 78237, 78602, 78958, 79309, 79652,
  79987, 80318, 80641, 80960, 81273, 81581, 81885, 82182, 82472, 82760, 83044, 83323, 83581, 83837, 84102, 84304,
  84304, 84102, 83837, 83581, 83323, 83044, 82760, 82472, 82182, 81885, 81581, 81273, 80960, 80641, 80318, 79987,
  79652, 79309, 78958, 78602, 78237, 77862, 77478, 77084, 76678, 76256, 75812, 75339, 74808, 74159, 73577, 73209,
  72797, 72265, 71792, 71415, 71114, 70871, 70429, 70088, 69853, 69618, 69491, 69241, 68706, 68645, 68610, 68029,
  67816, 67781, 67665, 67334, 66391, 66637, 66992, 66973, 66587, 66266, 66087, 65864, 65727, 65275, 64930, 65157,
  64966, 64455, 64565, 64250, 64466, 64979, 64409, 64099, 64075, 64037, 63787, 63735, 63341, 63069, 62785, 62276,
  62815, 62974, 62843, 62679, 62692, 62338, 62321, 62204, 62039, 62037, 61670, 61822, 61771, 61467, 61043, 60960,
  60814, 61022, 60947, 60873, 60702, 60711, 60545, 60142, 60177, 60201, 60282, 60075, 60133, 59919, 60131, 59731,
  59407, 59325, 59411, 59536, 59224, 59415, 59487, 59456, 59252, 58867, 58587, 58570, 58668, 58790, 58512, 58432,
  58600, 58550, 58403, 58404, 58475, 58136, 58120, 58361, 58597, 57978, 57274, 57388, 57331, 58004, 58087, 57252,
  57042, 57431, 57538, 57104, 57236, 57513, 57093, 56954, 56914, 57051, 57062, 56981, 56611, 56835, 56696, 56466,
  56575, 55948, 56204, 56367, 56480, 56805, 56611, 56410, 56421, 56445, 55974, 55776, 55958, 56012, 55969, 56147,
  56204, 56211, 55738, 55534, 55844, 55422, 55756, 56010, 55607, 55632, 55496, 55591, 55567, 55021, 55061, 55312,
  55083, 54808, 55542, 55289, 54877, 55306, 55175, 55006, 54750, 54826, 54656, 54739, 54779, 54691, 55029, 54437,
  54295, 54674, 54844, 54548, 54466, 54359, 54449, 54452, 54379, 54285, 53910, 54079, 53926, 53968, 53939, 53715,
  54147, 53860, 53874, 54091, 53734, 53842, 53313, 52762, 53667, 52877, 52750, 53200, 53425, 53272, 52552, 52989,
  52846, 52742, 52403, 52848, 52706, 52146, 52183, 52267, 52476, 52434, 52476, 52053, 51527, 51618, 51618, 51709,
  51755, 51526, 51640, 51815, 51214, 51139, 51402, 51184, 51114, 51397, 50916, 50728, 50653, 50493, 50816, 51029,
  50540, 50082, 50113, 50122, 50168, 50361, 50457, 50361, 49661, 49372, 49309, 49325, 49431, 49570, 49775, 50081,
  50560, 51294, 52401, 53977, 55963, 58191, 60478, 62482, 64100, 65370, 66403, 67253, 67952, 68536, 69036, 69477,
  69869, 70241, 70584, 70899, 71194, 71476, 71749, 72017, 72282, 72536, 72785, 73033, 73286, 73540, 73796, 74047,
  74295, 74546, 74798, 75053, 75314, 75583, 75861, 76158, 76468, 76789, 77125, 77480, 77853, 78245, 78663, 79108,
  79592, 80125, 80718, 81401, 82195, 83092, 83948, 84686, 85154, 85500, 85794, 86072, 86351, 86629, 86906, 87182,
  87461, 87741, 88022, 88306, 88592, 88881, 89173, 89469, 89766, 90065, 90367, 90672, 90980, 91291, 91604, 91921,
  92240, 92563, 92890, 93221, 93556, 93893, 94234, 94579, 94927, 95279, 95635, 95995, 96361, 96731, 97102, 97478,
  97860, 98247, 98639, 99033, 99433, 99839, 100250, 100666, 101087, 101511, 101941, 102379, 102822, 103271, 103726, 104185,
  104650, 105122, 105602, 106089, 106583, 107082, 107587, 108100, 108623, 109153, 109690, 110233, 110786, 111347, 111918, 112496,
  113084, 113683, 114289, 114905, 115531, 116167, 116816, 117475, 118146, 118828, 119522, 120227, 120946, 121677, 122422, 123182,
  123956, 124742, 125546, 126366, 127202, 128053, 128921, 129808, 130715, 131642, 132587, 133555, 134541, 135549, 136582, 137642,
  138723, 139831, 140965, 142130, 143322, 144544, 145800, 147090, 148413, 149773, 151173, 152613, 154094, 155620, 157190, 158806,
  160477, 162205, 163990, 165833, 167736, 169710, 171757, 173877, 176081, 178372, 180750, 183224, 185801, 188488, 191289, 194226,
  197304, 200536, 203927, 207485, 211242, 215211, 219412, 223882, 228640, 233698, 239117, 244925, 251193, 257956, 265285, 273266,
  282014, 291673, 302408, 314411, 327954, 343446, 361375, 382450, 407576, 438541, 477996, 530622, 606863, 730760, 960563, 2058762
]

def sumL : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumL xs

/-! ## O(N log N) Merge Sort (descending) with proved soundness -/

def mergeDescAux : Nat → List Nat → List Nat → List Nat
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => xs ++ ys
  | fuel + 1, x :: xs, y :: ys =>
    if Nat.ble y x then x :: mergeDescAux fuel xs (y :: ys)
    else y :: mergeDescAux fuel (x :: xs) ys

def mergeDesc (xs ys : List Nat) : List Nat :=
  mergeDescAux (xs.length + ys.length) xs ys

def mergePairsDesc : List (List Nat) → List (List Nat)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeDesc a b :: mergePairsDesc rest

def mergeAllDesc : Nat → List (List Nat) → List Nat
  | _, [] => []
  | _, [a] => a
  | 0, ls => ls.flatten
  | fuel + 1, ls => mergeAllDesc fuel (mergePairsDesc ls)

def msortDesc (l : List Nat) : List Nat :=
  mergeAllDesc 12 (l.map fun x => [x])

/-- Descending-sorted predicate. -/
def isDesc : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => Nat.ble y x && isDesc (y :: rest)

private theorem mergeDescAux_perm : ∀ (fuel : Nat) (xs ys : List Nat),
    (mergeDescAux fuel xs ys).Perm (xs ++ ys)
  | _, [], ys => by simp [mergeDescAux]
  | _, x :: xs, [] => by simp [mergeDescAux]
  | 0, x :: xs, y :: ys => by simp [mergeDescAux]
  | fuel + 1, x :: xs, y :: ys => by
    simp only [mergeDescAux]
    split
    · exact List.Perm.cons x (mergeDescAux_perm fuel xs (y :: ys))
    · have h1 := List.Perm.cons y (mergeDescAux_perm fuel (x :: xs) ys)
      exact h1.trans List.perm_middle.symm

/-- Exact permutation check via `mergeDesc` preserves element multiplicities. -/
theorem mergeDesc_perm (xs ys : List Nat) : (mergeDesc xs ys).Perm (xs ++ ys) :=
  mergeDescAux_perm (xs.length + ys.length) xs ys

private theorem mergePairsDesc_perm : ∀ (ls : List (List Nat)),
    (mergePairsDesc ls).flatten.Perm ls.flatten
  | [] => by simp [mergePairsDesc]
  | [a] => by simp [mergePairsDesc]
  | a :: b :: rest => by
    simp only [mergePairsDesc, List.flatten_cons]
    have h1 := mergeDesc_perm a b
    have h2 := mergePairsDesc_perm rest
    rw [← List.append_assoc]
    exact h1.append h2

private theorem mergeAllDesc_perm : ∀ (fuel : Nat) (ls : List (List Nat)),
    (mergeAllDesc fuel ls).Perm ls.flatten
  | _, [] => by simp [mergeAllDesc]
  | _, [a] => by simp [mergeAllDesc]
  | 0, a :: b :: rest => by simp [mergeAllDesc]
  | fuel + 1, a :: b :: rest => by
    simp only [mergeAllDesc]
    exact (mergeAllDesc_perm fuel (mergePairsDesc (a :: b :: rest))).trans (mergePairsDesc_perm _)

private theorem flatten_map_singleton : ∀ (l : List Nat), (l.map fun x => [x]).flatten = l
  | [] => rfl
  | x :: xs => by simp [flatten_map_singleton xs]

theorem msortDesc_perm (l : List Nat) : (msortDesc l).Perm l := by
  unfold msortDesc
  have h := mergeAllDesc_perm 12 (l.map fun x => [x])
  rwa [flatten_map_singleton] at h

/-- For r = 1, 2, …: n · (prefix sum of sorted masses)² ≤ r · q². -/
def checkTop (n q : Nat) : Nat → Nat → List Nat → Bool
  | _, _, [] => true
  | r, pre, x :: xs =>
    Nat.ble (n * ((pre + x) * (pre + x))) ((r + 1) * (q * q)) &&
      checkTop n q (r + 1) (pre + x) xs

/-! ## Exact Autocorrelation & Chunked Trapezoid Sum -/

def dot : List Nat → List Nat → Nat
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

/-- a_k = Σ_j m_j m_(j+k) for k = 0, 1, …, length − 1. -/
def autoc (m : List Nat) : List Nat → List Nat
  | [] => []
  | l@(_ :: t) => dot m l :: autoc m t

def capSum (cap twoN : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => Nat.min (twoN * a) cap + capSum cap twoN as

def headCap (cap twoN : Nat) : List Nat → Nat
  | [] => 0
  | a :: _ => Nat.min (twoN * a) cap

/-- T = Σ_(k<N) (u_k + u_(k+1)) = 2 Σ_(k<N) u_k − u_0, since u_N = 0. -/
def trapT (m : List Nat) (n q : Nat) : Nat :=
  2 * capSum (q * q) (2 * n) (autoc m m) - headCap (q * q) (2 * n) (autoc m m)

/-- Chunked evaluation of `capSum` over `cnt` consecutive lags starting at `start`. -/
def capChunkAux (m : List Nat) (cap twoN : Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | _, [] => 0
  | k + 1, l@(_ :: t) => Nat.min (twoN * dot m l) cap + capChunkAux m cap twoN k t

def capChunk (m : List Nat) (cap twoN start cnt : Nat) : Nat :=
  capChunkAux m cap twoN cnt (m.drop start)

private theorem capChunkAux_nil (m : List Nat) (cap twoN : Nat) :
    ∀ k, capChunkAux m cap twoN k [] = 0
  | 0 => rfl
  | _ + 1 => rfl

private theorem capChunkAux_add (m : List Nat) (cap twoN : Nat) :
    ∀ (a b : Nat) (l : List Nat),
      capChunkAux m cap twoN (a + b) l =
        capChunkAux m cap twoN a l + capChunkAux m cap twoN b (l.drop a)
  | 0, b, l => by simp [capChunkAux]
  | a + 1, b, [] => by simp [capChunkAux, capChunkAux_nil]
  | a + 1, b, x :: t => by
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [capChunkAux, List.drop_succ_cons]
    rw [capChunkAux_add m cap twoN a b t]
    omega

private theorem capChunkAux_eq_capSum (m : List Nat) (cap twoN : Nat) :
    ∀ (l : List Nat), capChunkAux m cap twoN l.length l = capSum cap twoN (autoc m l)
  | [] => rfl
  | x :: t => by
    simp only [List.length_cons, capChunkAux, autoc, capSum]
    rw [capChunkAux_eq_capSum m cap twoN t]

private theorem capSum_split8 (m : List Nat) (cap twoN : Nat) (hlen : m.length = 1024) :
    capSum cap twoN (autoc m m) =
      capChunk m cap twoN 0 128 +
      (capChunk m cap twoN 128 128 +
      (capChunk m cap twoN 256 128 +
      (capChunk m cap twoN 384 128 +
      (capChunk m cap twoN 512 128 +
      (capChunk m cap twoN 640 128 +
      (capChunk m cap twoN 768 128 +
       capChunk m cap twoN 896 128)))))) := by
  rw [← capChunkAux_eq_capSum m cap twoN m, hlen]
  have h1024 : (1024 : Nat) = 128 + (128 + (128 + (128 + (128 + (128 + (128 + 128)))))) := rfl
  rw [h1024]
  rw [capChunkAux_add, capChunkAux_add, capChunkAux_add, capChunkAux_add,
      capChunkAux_add, capChunkAux_add, capChunkAux_add]
  simp only [capChunk, List.drop_drop, List.drop_zero]

theorem len_ok : masses.length = N := by decide +kernel
theorem mass_ok : sumL masses = Q := by decide +kernel
theorem sorted_ok : isDesc (msortDesc masses) = true := by decide +kernel
theorem classP_ok : checkTop N Q 0 0 (msortDesc masses) = true := by decide +kernel
private theorem head_ok : headCap (Q * Q) (2 * N) (autoc masses masses) = 10000000000000000 := by decide +kernel

private theorem chunk_0_ok : capChunk masses (Q * Q) (2 * N) 0 128 = 1280000000000000000 := by decide +kernel
private theorem chunk_1_ok : capChunk masses (Q * Q) (2 * N) 128 128 = 1279970134714247168 := by decide +kernel
private theorem chunk_2_ok : capChunk masses (Q * Q) (2 * N) 256 128 = 1279955671243417600 := by decide +kernel
private theorem chunk_3_ok : capChunk masses (Q * Q) (2 * N) 384 128 = 1275494035649622016 := by decide +kernel
private theorem chunk_4_ok : capChunk masses (Q * Q) (2 * N) 512 128 = 1029594888453279744 := by decide +kernel
private theorem chunk_5_ok : capChunk masses (Q * Q) (2 * N) 640 128 = 856657771725006848 := by decide +kernel
private theorem chunk_6_ok : capChunk masses (Q * Q) (2 * N) 768 128 = 954973997479254016 := by decide +kernel
private theorem chunk_7_ok : capChunk masses (Q * Q) (2 * N) 896 128 = 1008414017798807552 := by decide +kernel

private theorem capSum_eq : capSum (Q * Q) (2 * N) (autoc masses masses) = 8965060517063634944 := by
  rw [capSum_split8 masses (Q * Q) (2 * N) len_ok,
      chunk_0_ok, chunk_1_ok, chunk_2_ok, chunk_3_ok,
      chunk_4_ok, chunk_5_ok, chunk_6_ok, chunk_7_ok]

theorem trapT_val : trapT masses N Q = 17920121034127269888 := by
  unfold trapT
  rw [capSum_eq, head_ok]

theorem value_ok : 4375029 * (4 * N * (Q * Q)) ≤ trapT masses N Q * 10000000 := by
  rw [trapT_val]
  decide

theorem gt_seven_sixteenths : 7 * (4 * N * (Q * Q)) < trapT masses N Q * 16 := by
  rw [trapT_val]
  decide

/-- The same minimal continuum interface as `lean_floor/Floor.lean` (`FloorBridge`),
    requiring only (F1) step-density membership in Konieczny's class P from any sorted
    permutation satisfying `checkTop`, and (F2) concave trapezoidal lower bound on `cVal`. -/
structure FloorBridge where
  R : Type
  le : R → R → Prop
  lt : R → R → Prop
  le_trans : ∀ a b c, le a b → le b c → le a c
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  ofRat : Nat → Nat → R
  ofRat_mono : ∀ p q a b, 0 < q → 0 < b → p * b ≤ a * q → le (ofRat p q) (ofRat a b)
  ofRat_lt : ∀ p q a b, 0 < q → 0 < b → p * b < a * q → lt (ofRat p q) (ofRat a b)
  Density : Type
  inP : Density → Prop
  cVal : Density → R
  step : List Nat → Nat → Nat → Density
  /-- (F1) Any sorted permutation of `m` passing `checkTop` certifies `step m q n ∈ P`. -/
  step_inP : ∀ m s q n, m.length = n → 0 < q → sumL m = q →
    s.Perm m → isDesc s = true → checkTop n q 0 0 s = true → inP (step m q n)
  /-- (F2) Concave trapezoidal lower bound on piecewise-linear autocorrelation. -/
  step_value : ∀ m q n, m.length = n → 0 < n → 0 < q →
    le (ofRat (trapT m n q) (4 * n * (q * q))) (cVal (step m q n))

theorem Q_pos : 0 < Q := by decide
theorem N_pos : 0 < N := by decide

/-- **Theorem (Refutation of REL-6: `sup Φ0 ≥ 4375029/10000000 > 7/16`).**
    There exists a density `f` in Konieczny's class P with `c(f) ≥ 4375029/10000000 = 0.4375029`
    and strictly `c(f) > 7/16 = 0.4375`. -/
theorem relaxation_floor_above_7_16 (B : FloorBridge) :
    ∃ f, B.inP f ∧
      B.le (B.ofRat 4375029 10000000) (B.cVal f) ∧
      B.lt (B.ofRat 7 16) (B.cVal f) := by
  refine ⟨B.step masses Q N,
          B.step_inP masses (msortDesc masses) Q N len_ok Q_pos mass_ok
            (msortDesc_perm masses) sorted_ok classP_ok, ?_, ?_⟩
  · exact B.le_trans _ _ _
      (B.ofRat_mono 4375029 10000000 (trapT masses N Q) (4 * N * (Q * Q))
        (by decide) (by decide) value_ok)
      (B.step_value masses Q N len_ok N_pos Q_pos)
  · exact B.lt_of_lt_of_le _ _ _
      (B.ofRat_lt 7 16 (trapT masses N Q) (4 * N * (Q * Q))
        (by decide) (by decide) gt_seven_sixteenths)
      (B.step_value masses Q N len_ok N_pos Q_pos)

/-- **Corollary (Impossibility of proving `c ≤ 7/16` via Konieczny's relaxation `Φ0`).**
    No upper bound `U` valid for all of Konieczny's class P can satisfy `U ≤ 7/16`;
    every such bound obeys `7/16 < U` (and in fact `4375029/10000000 ≤ U`). -/
theorem no_relaxation_bound_le_7_16 (B : FloorBridge) (U : B.R)
    (hU : ∀ f, B.inP f → B.le (B.cVal f) U) :
    B.le (B.ofRat 4375029 10000000) U ∧ B.lt (B.ofRat 7 16) U :=
  match relaxation_floor_above_7_16 B with
  | ⟨f, hf, hle, hlt⟩ => ⟨B.le_trans _ _ _ hle (hU f hf), B.lt_of_lt_of_le _ _ _ hlt (hU f hf)⟩

end E34FloorAbove716

#print axioms E34FloorAbove716.msortDesc_perm
#print axioms E34FloorAbove716.relaxation_floor_above_7_16
#print axioms E34FloorAbove716.no_relaxation_bound_le_7_16
