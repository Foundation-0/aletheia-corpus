import Ising.PaperII.Results.Definitions.Identification

set_option autoImplicit false

/-!
# Paper II challenge: C54, C55, C56 and C63 (appendix D: the data, the series, Rushbrooke)

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs are kernel computations on
the data (no `native_decide`).
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! ### Truncated series as coefficient lists

The kernel computations below run on lists of coefficients (`ℤ` for the thermal rows, `ℚ` for the
sums); each list operation comes with a lemma identifying its entries with the coefficients of the
corresponding operation on `ℚ⟦X⟧`, up to the length of the list. -/

/-- Multiplication by `1 - v` of a truncated series (`p` is the previous input coefficient). -/
def chND_aux_mulOneMinus : ℤ → List ℤ → List ℤ
  | _, [] => []
  | p, s :: ss => (s - p) :: chND_aux_mulOneMinus s ss

/-- Division by `1 + v` of a truncated series (`p` is the previous output coefficient). -/
def chND_aux_divOnePlus : ℤ → List ℤ → List ℤ
  | _, [] => []
  | p, s :: ss => (s - p) :: chND_aux_divOnePlus (s - p) ss

/-- Multiplication by `y = ((1 - v)/(1 + v))²`. -/
def chND_aux_mulW (s : List ℤ) : List ℤ :=
  chND_aux_divOnePlus 0
    (chND_aux_divOnePlus 0 (chND_aux_mulOneMinus 0 (chND_aux_mulOneMinus 0 s)))

/-- Addition of a constant. -/
def chND_aux_addHead (a : ℤ) : List ℤ → List ℤ
  | [] => []
  | s :: ss => (s + a) :: ss

/-- The coefficients of `v⁰, …, v^{32-n}` of `(1 + v)^{-2n} B_n(y)`, `B_n` from the table. -/
def chND_aux_rowSeries (n : ℕ) : List ℤ :=
  (chND_aux_divOnePlus 0)^[2 * n]
    ((dataTable.getD (n - 1) []).foldr
      (fun (a : ℤ) (acc : List ℤ) ↦ chND_aux_addHead a (chND_aux_mulW acc))
      (List.replicate (33 - n) 0))

/-- `acc + c vⁿ s`, truncated to the length of `acc`. -/
def chND_aux_addShift : ℕ → ℚ → List ℚ → List ℤ → List ℚ
  | _, _, [], _ => []
  | 0, c, a :: as, s :: ss => (a + c * s) :: chND_aux_addShift 0 c as ss
  | 0, _, a :: as, [] => a :: as
  | n + 1, c, a :: as, s => a :: chND_aux_addShift n c as s

/-- `init + Σ_{i < J} f(i) ξ₀^{i+1} B_{i+1}(y)`, truncated to the length of `init`. -/
def chND_aux_accumAux (f : ℕ → ℚ) (init : List ℚ) (J : ℕ) : List ℚ :=
  (List.range J).foldl
    (fun (acc : List ℚ) (i : ℕ) ↦
      chND_aux_addShift (i + 1) (f i) acc (chND_aux_rowSeries (i + 1))) init

/-- `d/dK = (1 - v²) d/dv` on a truncated series (one coefficient is lost). -/
def chND_aux_dKL (f : List ℚ) : List ℚ :=
  (List.range (f.length - 1)).map fun (i : ℕ) ↦
    f.getD (i + 1) 0 * ((i : ℚ) + 1) -
      if 2 ≤ i then f.getD (i - 2 + 1) 0 * (((i - 2 : ℕ) : ℚ) + 1) else 0

/-- Truncated product of two coefficient lists, `n` terms. -/
def chND_aux_tmul (n : ℕ) (a b : List ℚ) : List ℚ :=
  (List.range n).map fun (i : ℕ) ↦
    ((List.range (i + 1)).map fun (j : ℕ) ↦ a.getD j 0 * b.getD (i - j) 0).sum

/-- The coefficients of `v⁰, …, v³²` of `artanh v`. -/
def chND_aux_artanhL : List ℚ :=
  (List.range 33).map fun (i : ℕ) ↦ if Odd i then (i : ℚ)⁻¹ else 0

/-- `K² d²ψ/dK²` from the coefficients of `ψ`. -/
def chND_aux_heatL (p : List ℚ) : List ℚ :=
  chND_aux_tmul 33 (chND_aux_tmul 33 chND_aux_artanhL chND_aux_artanhL)
    (chND_aux_dKL (chND_aux_dKL p))

/-- The coefficients of `v⁰, …, v³²` of `χ₂`. -/
def chND_aux_chi2L : List ℚ :=
  chND_aux_accumAux (fun (_ : ℕ) ↦ 2) (1 :: List.replicate 32 0) 32

/-- The coefficients of `v⁰, …, v³²` of `χ₄`. -/
def chND_aux_chi4L : List ℚ :=
  chND_aux_accumAux (fun (i : ℕ) ↦ -4 * (3 * ((i : ℚ) + 1) + 1)) (-2 :: List.replicate 32 0) 32

/-- The coefficients of `v⁰, …, v³²` of the pressure from the table. -/
def chND_aux_pressureL : List ℚ :=
  chND_aux_accumAux (fun (i : ℕ) ↦ -(1 / ((i : ℚ) + 1)))
    ((List.range 33).map fun (i : ℕ) ↦ 3 * if Odd i then (i : ℚ)⁻¹ else 0) 32

/-- The coefficients of `v⁰, …, v³²` of the Arisue–Fujiwara pressure. -/
def chND_aux_afL : List ℚ :=
  (List.range 33).map fun (i : ℕ) ↦
    if Even i ∧ 0 < i then 3 / (i : ℚ) + afCoeffs.getD (i / 2 - 1) 0 else 0

/-- The specific-heat coefficients of `v⁰, …, v³²`. -/
def chND_aux_heatLit : List ℚ := [
  0, 0, 3, 0, 35, 0, 8813/15, 0, 983863/105, 0, 84740863/525, 0, 50234891059/17325, 0,
  84072753366317/1576575, 0, 1573308122133833/1576575, 0, 1521869655613522687/80405325, 0,
  592829811215298259/1633905, 0, 23578914985592539035251/3360942585, 0,
  73855240009896683505283/540571185, 0, 78653103572257185887749279/29383679325, 0,
  2188975596159038963644286161/41525695575, 0, 759692262655667556454684443090877/728568328863375,
  0, 467655735386064671891300581937432407/22585618194764625]

/-! ### List lemmas -/

lemma chND_aux_mulOneMinus_length (l : List ℤ) (p : ℤ) :
    (chND_aux_mulOneMinus p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons s ss ih => simp [chND_aux_mulOneMinus, ih]

lemma chND_aux_mulOneMinus_getD (l : List ℤ) (p : ℤ) (i : ℕ) (hi : i < l.length) :
    (chND_aux_mulOneMinus p l).getD i 0 =
      l.getD i 0 - if i = 0 then p else l.getD (i - 1) 0 := by
  induction l generalizing p i with
  | nil => simp at hi
  | cons s ss ih =>
    rcases i with _ | j
    · simp [chND_aux_mulOneMinus]
    · simp only [chND_aux_mulOneMinus, List.getD_cons_succ]
      rw [ih s j (by simp at hi; omega)]
      rcases j with _ | k <;> simp

lemma chND_aux_divOnePlus_length (l : List ℤ) (p : ℤ) :
    (chND_aux_divOnePlus p l).length = l.length := by
  induction l generalizing p with
  | nil => rfl
  | cons s ss ih => simp [chND_aux_divOnePlus, ih]

lemma chND_aux_divOnePlus_getD (l : List ℤ) (p : ℤ) (i : ℕ) (hi : i < l.length) :
    (chND_aux_divOnePlus p l).getD i 0 =
      l.getD i 0 - if i = 0 then p else (chND_aux_divOnePlus p l).getD (i - 1) 0 := by
  induction l generalizing p i with
  | nil => simp at hi
  | cons s ss ih =>
    rcases i with _ | j
    · simp [chND_aux_divOnePlus]
    · simp only [chND_aux_divOnePlus, List.getD_cons_succ]
      rw [ih (s - p) j (by simp at hi; omega)]
      rcases j with _ | k <;> simp

lemma chND_aux_addHead_length (l : List ℤ) (a : ℤ) :
    (chND_aux_addHead a l).length = l.length := by
  cases l <;> rfl

lemma chND_aux_addShift_length (acc : List ℚ) (n : ℕ) (c : ℚ) (s : List ℤ) :
    (chND_aux_addShift n c acc s).length = acc.length := by
  induction acc generalizing n s with
  | nil => cases n <;> rfl
  | cons a as ih =>
    rcases n with _ | n
    · rcases s with _ | ⟨s, ss⟩
      · rfl
      · simp [chND_aux_addShift, ih]
    · simp [chND_aux_addShift, ih]

lemma chND_aux_addShift_getD (acc : List ℚ) (n : ℕ) (c : ℚ) (s : List ℤ) (i : ℕ)
    (hi : i < acc.length) :
    (chND_aux_addShift n c acc s).getD i 0 =
      acc.getD i 0 + if n ≤ i then c * (s.getD (i - n) 0 : ℚ) else 0 := by
  induction acc generalizing n s i with
  | nil => simp at hi
  | cons a as ih =>
    rcases n with _ | n
    · rcases s with _ | ⟨s, ss⟩
      · simp [chND_aux_addShift]
      · rcases i with _ | j
        · simp [chND_aux_addShift]
        · simp only [chND_aux_addShift, List.getD_cons_succ]
          rw [ih 0 ss j (by simp at hi; omega)]
          simp
    · rcases i with _ | j
      · simp [chND_aux_addShift]
      · simp only [chND_aux_addShift, List.getD_cons_succ]
        rw [ih n s j (by simp at hi; omega)]
        simp

lemma chND_aux_getD_map_range {f : ℕ → ℚ} {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

lemma chND_aux_sum_map_range (g : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

lemma chND_aux_map_getD_range (L : List ℚ) (n : ℕ) (h : L.length = n) :
    (List.range n).map (fun (r : ℕ) ↦ L.getD r 0) = L := by
  subst h
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp [List.getD_eq_getElem?_getD, h₂]

/-! ### Series lemmas -/

/-- `1/(1 + v)`. -/
def chND_aux_W : ℚ⟦X⟧ :=
  (1 + PowerSeries.X) * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1

lemma chND_aux_inv_mul :
    (1 + PowerSeries.X : ℚ⟦X⟧) ^ 2 * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ _ (by simp)

lemma chND_aux_W_mul : (1 + PowerSeries.X : ℚ⟦X⟧) * chND_aux_W = 1 := by
  rw [chND_aux_W, ← mul_assoc, ← sq, chND_aux_inv_mul]

lemma chND_aux_W_sq :
    chND_aux_W ^ 2 = PowerSeries.invOfUnit ((1 + PowerSeries.X : ℚ⟦X⟧) ^ 2) 1 := by
  calc chND_aux_W ^ 2
      = chND_aux_W ^ 2 * ((1 + PowerSeries.X) ^ 2 *
          PowerSeries.invOfUnit ((1 + PowerSeries.X : ℚ⟦X⟧) ^ 2) 1) := by
        rw [chND_aux_inv_mul, mul_one]
    _ = ((1 + PowerSeries.X) * chND_aux_W) ^ 2 *
          PowerSeries.invOfUnit ((1 + PowerSeries.X : ℚ⟦X⟧) ^ 2) 1 := by ring
    _ = _ := by rw [chND_aux_W_mul, one_pow, one_mul]

/-- `y = ((1 - v)/(1 + v))²`. -/
def chND_aux_wSer : ℚ⟦X⟧ := (1 - PowerSeries.X) ^ 2 * chND_aux_W ^ 2

lemma chND_aux_coeff_oneSub_mul (S : ℚ⟦X⟧) (i : ℕ) :
    PowerSeries.coeff i ((1 - PowerSeries.X) * S) =
      PowerSeries.coeff i S - if i = 0 then 0 else PowerSeries.coeff (i - 1) S := by
  rw [sub_mul, one_mul, map_sub]
  rcases i with _ | j
  · simp
  · simp [PowerSeries.coeff_succ_X_mul]

lemma chND_aux_coeff_W_mul (S : ℚ⟦X⟧) (i : ℕ) :
    PowerSeries.coeff i (chND_aux_W * S) =
      PowerSeries.coeff i S - if i = 0 then 0 else PowerSeries.coeff (i - 1) (chND_aux_W * S) := by
  have hS : S = chND_aux_W * S + PowerSeries.X * (chND_aux_W * S) := by
    calc S = ((1 + PowerSeries.X) * chND_aux_W) * S := by rw [chND_aux_W_mul, one_mul]
      _ = _ := by ring
  have hc := congrArg (PowerSeries.coeff i) hS
  rw [map_add] at hc
  rcases i with _ | j
  · rw [PowerSeries.coeff_zero_X_mul] at hc
    simp only [↓reduceIte]
    linarith
  · rw [PowerSeries.coeff_succ_X_mul] at hc
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    linarith

/-- `l` lists the coefficients of `v⁰, …, v^{m-1}` of `S`. -/
def chND_aux_ApproxZ (m : ℕ) (l : List ℤ) (S : ℚ⟦X⟧) : Prop :=
  l.length = m ∧ ∀ i < m, ((l.getD i 0 : ℤ) : ℚ) = PowerSeries.coeff i S

/-- `l` lists the coefficients of `v⁰, …, v^{m-1}` of `S`. -/
def chND_aux_ApproxQ (m : ℕ) (l : List ℚ) (S : ℚ⟦X⟧) : Prop :=
  l.length = m ∧ ∀ i < m, l.getD i 0 = PowerSeries.coeff i S

lemma chND_aux_approx_mulOneMinus {m : ℕ} {l : List ℤ} {S : ℚ⟦X⟧}
    (h : chND_aux_ApproxZ m l S) :
    chND_aux_ApproxZ m (chND_aux_mulOneMinus 0 l) ((1 - PowerSeries.X) * S) := by
  refine ⟨by rw [chND_aux_mulOneMinus_length, h.1], fun i hi ↦ ?_⟩
  rw [chND_aux_mulOneMinus_getD _ _ _ (by rw [h.1]; exact hi), chND_aux_coeff_oneSub_mul]
  rcases i with _ | j
  · simp only [↓reduceIte, sub_zero]
    rw [h.2 0 hi]
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Int.cast_sub, h.2 (j + 1) hi, h.2 j (by omega)]

lemma chND_aux_approx_divOnePlus {m : ℕ} {l : List ℤ} {S : ℚ⟦X⟧}
    (h : chND_aux_ApproxZ m l S) :
    chND_aux_ApproxZ m (chND_aux_divOnePlus 0 l) (chND_aux_W * S) := by
  refine ⟨by rw [chND_aux_divOnePlus_length, h.1], fun i hi ↦ ?_⟩
  induction i with
  | zero =>
    rw [chND_aux_divOnePlus_getD _ _ _ (by rw [h.1]; exact hi), chND_aux_coeff_W_mul]
    simp only [↓reduceIte, sub_zero]
    rw [h.2 0 hi]
  | succ j ih =>
    rw [chND_aux_divOnePlus_getD _ _ _ (by rw [h.1]; exact hi), chND_aux_coeff_W_mul]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Int.cast_sub, h.2 (j + 1) hi, ih (by omega)]

lemma chND_aux_approx_mulW {m : ℕ} {l : List ℤ} {S : ℚ⟦X⟧}
    (h : chND_aux_ApproxZ m l S) :
    chND_aux_ApproxZ m (chND_aux_mulW l) (chND_aux_wSer * S) := by
  have := chND_aux_approx_divOnePlus (chND_aux_approx_divOnePlus
    (chND_aux_approx_mulOneMinus (chND_aux_approx_mulOneMinus h)))
  have e : chND_aux_W * (chND_aux_W * ((1 - PowerSeries.X) * ((1 - PowerSeries.X) * S))) =
      chND_aux_wSer * S := by
    rw [chND_aux_wSer]; ring
  rw [e] at this
  exact this

lemma chND_aux_approx_addHead {m : ℕ} {l : List ℤ} {S : ℚ⟦X⟧} (a : ℤ)
    (h : chND_aux_ApproxZ m l S) :
    chND_aux_ApproxZ m (chND_aux_addHead a l) (PowerSeries.C (a : ℚ) + S) := by
  refine ⟨by rw [chND_aux_addHead_length, h.1], fun i hi ↦ ?_⟩
  rcases l with _ | ⟨s, ss⟩
  · simp [← h.1] at hi
  · have := h.2 i hi
    rcases i with _ | j
    · simp only [chND_aux_addHead, List.getD_cons_zero] at this ⊢
      rw [map_add, PowerSeries.coeff_C, ← this]
      simp only [↓reduceIte, Int.cast_add]
      ring
    · simp only [chND_aux_addHead, List.getD_cons_succ] at this ⊢
      rw [map_add, PowerSeries.coeff_C, ← this]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add]

/-- Horner evaluation of `Σ_k a_k yᵏ`. -/
def chND_aux_hornerSer (r : List ℤ) : ℚ⟦X⟧ :=
  r.foldr (fun (a : ℤ) (acc : ℚ⟦X⟧) ↦ PowerSeries.C (a : ℚ) + chND_aux_wSer * acc) 0

lemma chND_aux_approx_horner (m : ℕ) (r : List ℤ) :
    chND_aux_ApproxZ m
      (r.foldr (fun (a : ℤ) (acc : List ℤ) ↦ chND_aux_addHead a (chND_aux_mulW acc))
        (List.replicate m 0)) (chND_aux_hornerSer r) := by
  induction r with
  | nil =>
    refine ⟨by simp, fun i hi ↦ ?_⟩
    simp [chND_aux_hornerSer, List.getD_eq_getElem?_getD, hi]
  | cons a r ih =>
    exact chND_aux_approx_addHead a (chND_aux_approx_mulW ih)

lemma chND_aux_hornerSer_eq (r : List ℤ) :
    chND_aux_hornerSer r =
      ∑ k ∈ Finset.range r.length, PowerSeries.C ((r.getD k 0 : ℤ) : ℚ) * chND_aux_wSer ^ k := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [chND_aux_hornerSer, List.foldr_cons, ← chND_aux_hornerSer, ih, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

lemma chND_aux_approx_iter (m k : ℕ) {l : List ℤ} {S : ℚ⟦X⟧}
    (h : chND_aux_ApproxZ m l S) :
    chND_aux_ApproxZ m ((chND_aux_divOnePlus 0)^[k] l) (chND_aux_W ^ k * S) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact chND_aux_approx_divOnePlus ih

lemma chND_aux_approx_row (n : ℕ) :
    chND_aux_ApproxZ (33 - n) (chND_aux_rowSeries n)
      (chND_aux_W ^ (2 * n) * chND_aux_hornerSer (dataTable.getD (n - 1) [])) :=
  chND_aux_approx_iter _ _ (chND_aux_approx_horner _ _)

lemma chND_aux_row_lengths :
    ∀ n ∈ Finset.Icc 1 32, (dataTable.getD (n - 1) []).length = 2 * n + 1 := by
  decide +kernel

lemma chND_aux_thermalRow_eq (n : ℕ) (hn : n ∈ Finset.Icc 1 32) :
    thermalRow n = PowerSeries.X ^ n *
      (chND_aux_W ^ (2 * n) * chND_aux_hornerSer (dataTable.getD (n - 1) [])) := by
  have hx : xi0V = PowerSeries.X * chND_aux_W ^ 2 := by rw [xi0V, chND_aux_W_sq]
  have hy : yV = chND_aux_wSer := by rw [yV, chND_aux_wSer, chND_aux_W_sq]
  have hB : aeval yV (dataB n) = chND_aux_hornerSer (dataTable.getD (n - 1) []) := by
    rw [chND_aux_hornerSer_eq, chND_aux_row_lengths n hn, dataB, map_sum, hy]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [dataCoeff]
  rw [thermalRow, hB, hx, mul_pow, ← pow_mul, mul_assoc, mul_comm 2 n]

lemma chND_aux_approx_addShift {n : ℕ} {c : ℚ} {acc : List ℚ} {s : List ℤ}
    {A S : ℚ⟦X⟧} (hA : chND_aux_ApproxQ 33 acc A) (hs : chND_aux_ApproxZ (33 - n) s S) :
    chND_aux_ApproxQ 33 (chND_aux_addShift n c acc s)
      (A + PowerSeries.C c * (PowerSeries.X ^ n * S)) := by
  refine ⟨by rw [chND_aux_addShift_length, hA.1], fun i hi ↦ ?_⟩
  rw [chND_aux_addShift_getD _ _ _ _ _ (by rw [hA.1]; exact hi), map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', hA.2 i hi]
  split_ifs with h
  · rw [hs.2 (i - n) (by omega)]
  · rw [mul_zero]

lemma chND_aux_approx_accumAux (f : ℕ → ℚ) {init : List ℚ} {I : ℚ⟦X⟧}
    (h : chND_aux_ApproxQ 33 init I) (J : ℕ) (hJ : J ≤ 32) :
    chND_aux_ApproxQ 33 (chND_aux_accumAux f init J)
      (I + ∑ i ∈ Finset.range J, PowerSeries.C (f i) * thermalRow (i + 1)) := by
  induction J with
  | zero => simpa [chND_aux_accumAux] using h
  | succ J ih =>
    have := chND_aux_approx_addShift (c := f J) (ih (by omega)) (chND_aux_approx_row (J + 1))
    rw [← chND_aux_thermalRow_eq (J + 1) (by simp; omega)] at this
    rw [Finset.sum_range_succ, ← add_assoc]
    simp only [chND_aux_accumAux, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at this ⊢
    exact this

lemma chND_aux_sum_Icc (g : ℕ → ℚ⟦X⟧) :
    ∑ n ∈ Finset.Icc 1 32, g n = ∑ i ∈ Finset.range 32, g (i + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add']
  rfl

lemma chND_aux_approx_const (a : ℚ) :
    chND_aux_ApproxQ 33 (a :: List.replicate 32 0) (PowerSeries.C a) := by
  refine ⟨by simp, fun i hi ↦ ?_⟩
  rcases i with _ | j
  · simp
  · rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate,
      PowerSeries.coeff_C]
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    split_ifs <;> rfl

lemma chND_aux_approx_chi2 : chND_aux_ApproxQ 33 chND_aux_chi2L chi2V := by
  have := chND_aux_approx_accumAux (fun (_ : ℕ) ↦ 2) (chND_aux_approx_const 1) 32 le_rfl
  have e : chi2V = PowerSeries.C 1 + ∑ i ∈ Finset.range 32,
      PowerSeries.C ((fun (_ : ℕ) ↦ (2 : ℚ)) i) * thermalRow (i + 1) := by
    beta_reduce
    rw [chi2V, chND_aux_sum_Icc, Finset.mul_sum, map_one]
    congr 1
  rw [e]
  exact this

lemma chND_aux_approx_chi4 : chND_aux_ApproxQ 33 chND_aux_chi4L chi4V := by
  have := chND_aux_approx_accumAux (fun (i : ℕ) ↦ -4 * (3 * ((i : ℚ) + 1) + 1))
    (chND_aux_approx_const (-2)) 32 le_rfl
  have e : chi4V = PowerSeries.C (-2) + ∑ i ∈ Finset.range 32,
      PowerSeries.C ((fun (i : ℕ) ↦ -4 * (3 * ((i : ℚ) + 1) + 1)) i) * thermalRow (i + 1) := by
    rw [chi4V, chND_aux_sum_Icc, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [map_neg, map_ofNat, map_mul, map_add, map_one, map_natCast]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [e]
  exact this

lemma chND_aux_approx_artanh : chND_aux_ApproxQ 33 chND_aux_artanhL artanhV :=
  ⟨by simp [chND_aux_artanhL], fun i hi ↦ by
    rw [chND_aux_artanhL, chND_aux_getD_map_range hi, artanhV, PowerSeries.coeff_mk]⟩

lemma chND_aux_approx_pressure : chND_aux_ApproxQ 33 chND_aux_pressureL pressureV := by
  have h0 : chND_aux_ApproxQ 33
      ((List.range 33).map fun (i : ℕ) ↦ 3 * if Odd i then (i : ℚ)⁻¹ else 0) (3 * artanhV) := by
    refine ⟨by simp, fun i hi ↦ ?_⟩
    rw [chND_aux_getD_map_range hi, ← map_ofNat PowerSeries.C 3, PowerSeries.coeff_C_mul,
      artanhV, PowerSeries.coeff_mk]
  have := chND_aux_approx_accumAux (fun (i : ℕ) ↦ -(1 / ((i : ℚ) + 1))) h0 32 le_rfl
  have e : pressureV = 3 * artanhV + ∑ i ∈ Finset.range 32,
      PowerSeries.C ((fun (i : ℕ) ↦ -(1 / ((i : ℚ) + 1))) i) * thermalRow (i + 1) := by
    rw [pressureV, chND_aux_sum_Icc, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_neg, neg_mul]
    push_cast
    rfl
  rw [e]
  exact this

lemma chND_aux_approx_af : chND_aux_ApproxQ 33 chND_aux_afL afPressureV :=
  ⟨by simp [chND_aux_afL], fun i hi ↦ by
    rw [chND_aux_afL, chND_aux_getD_map_range hi, afPressureV, PowerSeries.coeff_mk]⟩

lemma chND_aux_coeff_dK (F : ℚ⟦X⟧) (i : ℕ) :
    PowerSeries.coeff i (dK F) = PowerSeries.coeff i (PowerSeries.derivative F) -
      if 2 ≤ i then PowerSeries.coeff (i - 2) (PowerSeries.derivative F) else 0 := by
  rw [dK, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']

lemma chND_aux_approx_dKL {m : ℕ} {f : List ℚ} {F : ℚ⟦X⟧}
    (h : chND_aux_ApproxQ (m + 1) f F) : chND_aux_ApproxQ m (chND_aux_dKL f) (dK F) := by
  refine ⟨by simp [chND_aux_dKL, h.1], fun i hi ↦ ?_⟩
  rw [chND_aux_dKL, chND_aux_getD_map_range (by rw [h.1]; omega), chND_aux_coeff_dK,
    PowerSeries.coeff_derivative, h.2 (i + 1) (by omega)]
  split_ifs with h2
  · rw [PowerSeries.coeff_derivative, h.2 (i - 2 + 1) (by omega)]
  · rfl

lemma chND_aux_approx_tmul {n d : ℕ} {a b : List ℚ} {A B : ℚ⟦X⟧}
    (hA0 : ∀ j < d, PowerSeries.coeff j A = 0)
    (ha : ∀ i < n, a.getD i 0 = PowerSeries.coeff i A)
    (hb : ∀ i < n - d, b.getD i 0 = PowerSeries.coeff i B) :
    chND_aux_ApproxQ n (chND_aux_tmul n a b) (A * B) := by
  refine ⟨by simp [chND_aux_tmul], fun i hi ↦ ?_⟩
  rw [chND_aux_tmul, chND_aux_getD_map_range hi, chND_aux_sum_map_range, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦ PowerSeries.coeff j A *
      PowerSeries.coeff k B)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [ha j (by omega)]
  by_cases hjd : j < d
  · rw [hA0 j hjd, zero_mul, zero_mul]
  · rw [hb (i - j) (by omega)]

lemma chND_aux_approx_heat {p : List ℚ} {ψ : ℚ⟦X⟧} (h : chND_aux_ApproxQ 33 p ψ) :
    chND_aux_ApproxQ 33 (chND_aux_heatL p) (heatOf ψ) := by
  have h2 : chND_aux_ApproxQ 33 (chND_aux_tmul 33 chND_aux_artanhL chND_aux_artanhL)
      (artanhV ^ 2) := by
    rw [sq]
    exact chND_aux_approx_tmul (d := 0) (by simp) chND_aux_approx_artanh.2
      chND_aux_approx_artanh.2
  have hz : ∀ j < 2, PowerSeries.coeff j (artanhV ^ 2) = 0 := by
    intro j hj
    rw [← h2.2 j (by omega)]
    interval_cases j <;> decide +kernel
  have hdd := chND_aux_approx_dKL (chND_aux_approx_dKL (m := 32) h)
  exact chND_aux_approx_tmul hz h2.2 hdd.2

/-! ### The kernel computations -/

set_option maxRecDepth 100000 in
lemma chND_aux_chi2L_eq : chND_aux_chi2L = [
    1, 6, 30, 150, 726, 3510, 16710, 79494, 375174, 1769686, 8306862, 38975286, 182265822,
    852063558, 3973784886, 18527532310, 86228667894, 401225368086, 1864308847838, 8660961643254,
    40190947325670, 186475398518726, 864404776466406, 4006394107568934, 18554916271112254,
    85923704942057238, 397637244058624494, 1839992653230056950, 8509528288325589438,
    39350934581190850230, 181885145332015353030, 840628109226856546326,
    3883554493872938687622] := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma chND_aux_chi4L_eq : chND_aux_chi4L = [
    -2, -48, -636, -6480, -56316, -441360, -3208812, -22059120, -145118844, -921726704,
    -5687262012, -34255147920, -202130397708, -1171902072144, -6691059944460, -37693869995312,
    -209838929195580, -1155875574355632, -6306916133817628, -34120335459595728,
    -183166058308506108, -976373577976196368, -5171146100490334284, -27226332163104667248,
    -142568763293164634444, -742802541542287694832, -3852077758645353228732,
    -19889927636234900242832, -102285827460799876647276, -524032354324563265001424,
    -2675254748738441623462668, -13612313221459377665328816,
    -69046932344828569266126588] := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma chND_aux_heat_table : chND_aux_heatL chND_aux_pressureL = chND_aux_heatLit := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma chND_aux_heat_af : chND_aux_heatL chND_aux_afL = chND_aux_heatLit := by
  decide +kernel

lemma chND_aux_coeff_heat_table (i : ℕ) (hi : i ≤ 32) :
    PowerSeries.coeff i (heatOf pressureV) = chND_aux_heatLit.getD i 0 := by
  rw [← (chND_aux_approx_heat chND_aux_approx_pressure).2 i (by omega), chND_aux_heat_table]

lemma chND_aux_coeff_heat_af (i : ℕ) (hi : i ≤ 32) :
    PowerSeries.coeff i (heatOf afPressureV) = chND_aux_heatLit.getD i 0 := by
  rw [← (chND_aux_approx_heat chND_aux_approx_af).2 i (by omega), chND_aux_heat_af]

/-- **C54 (appendix D, the data).** The table has the rows `n = 1, …, 32` with `2n + 1` entries
each, and its first three rows are the coefficients of the polynomials `B_1, B_2, B_3` defined in
section 4. (For `n ≥ 4` the agreement with `Bpoly n` is the dataset's claim and is not stated.) -/
theorem data_table_rows :
    dataTable.length = 32 ∧
      (∀ n ∈ Finset.Icc 1 32, (dataTable.getD (n - 1) []).length = 2 * n + 1) ∧
      dataB 1 = Bpoly 1 ∧ dataB 2 = Bpoly 2 ∧ dataB 3 = Bpoly 3 := by
  refine ⟨by decide +kernel, chND_aux_row_lengths, ?_, ?_, ?_⟩
  · rw [ch_Bpoly_eq 1 le_rfl, Ising3D.p2V_B_values.1]
    simp only [dataB, dataCoeff, show dataTable.getD (1 - 1) [] = [1, 1, 1] from rfl]
    simp [Finset.sum_range_succ]
  · rw [ch_Bpoly_eq 2 (by norm_num), Ising3D.p2V_B_values.2.1]
    simp only [dataB, dataCoeff, show dataTable.getD (2 - 1) [] = [3, 6, 9, 8, 7] from rfl]
    simp [Finset.sum_range_succ]
  · rw [ch_Bpoly_eq 3 (by norm_num), Ising3D.p2V_B_values.2.2]
    simp only [dataB, dataCoeff,
      show dataTable.getD (3 - 1) [] = [10, 30, 60, 85, 105, 84, 64] from rfl]
    simp [Finset.sum_range_succ]

/-- **C55 (appendix D.1 and eq:thermal-row, the susceptibility series through order 32).** The
coefficients of `v⁰, …, v³²` (`v = tanh K`) of `χ₂` and `χ₄` obtained from the table by
(eq:thermal-row), (eq:ht-cumulants) and (eq:chi4-moments). (The paper prints only the first terms;
the lists agree with the dataset's `alpha/results/magnetic_series_n32.csv`.) -/
theorem susceptibility_coefficients :
    (List.range 33).map chiCoeff = [
      1, 6, 30, 150, 726, 3510, 16710, 79494, 375174, 1769686, 8306862, 38975286, 182265822,
      852063558, 3973784886, 18527532310, 86228667894, 401225368086, 1864308847838, 8660961643254,
      40190947325670, 186475398518726, 864404776466406, 4006394107568934, 18554916271112254,
      85923704942057238, 397637244058624494, 1839992653230056950, 8509528288325589438,
      39350934581190850230, 181885145332015353030, 840628109226856546326, 3883554493872938687622]
      ∧
    (List.range 33).map (fun r ↦ PowerSeries.coeff r chi4V) = [
      -2, -48, -636, -6480, -56316, -441360, -3208812, -22059120, -145118844, -921726704,
      -5687262012, -34255147920, -202130397708, -1171902072144, -6691059944460, -37693869995312,
      -209838929195580, -1155875574355632, -6306916133817628, -34120335459595728,
      -183166058308506108, -976373577976196368, -5171146100490334284, -27226332163104667248,
      -142568763293164634444, -742802541542287694832, -3852077758645353228732,
      -19889927636234900242832, -102285827460799876647276, -524032354324563265001424,
      -2675254748738441623462668, -13612313221459377665328816, -69046932344828569266126588] := by
  refine ⟨?_, ?_⟩
  · have e : (List.range 33).map chiCoeff =
        (List.range 33).map fun (r : ℕ) ↦ chND_aux_chi2L.getD r 0 :=
      List.map_congr_left fun r hr ↦ (chND_aux_approx_chi2.2 r (List.mem_range.1 hr)).symm
    rw [e, chND_aux_map_getD_range _ _ chND_aux_approx_chi2.1, chND_aux_chi2L_eq]
  · have e : (List.range 33).map (fun r ↦ PowerSeries.coeff r chi4V) =
        (List.range 33).map fun (r : ℕ) ↦ chND_aux_chi4L.getD r 0 :=
      List.map_congr_left fun r hr ↦ (chND_aux_approx_chi4.2 r (List.mem_range.1 hr)).symm
    rw [e, chND_aux_map_getD_range _ _ chND_aux_approx_chi4.1, chND_aux_chi4L_eq]

/-- **C56 (appendix D.2, the specific-heat series).** Through order 32 the zero-field specific heat
`c/k_B = K² d²ψ_3D/dK²` obtained from the table is even in `tanh K`, its 16 terms of orders
`2, 4, …, 32` are nonzero, and they agree with those obtained by differentiating the free-energy
series of Arisue and Fujiwara (as transcribed in ref. [DataSet]) together with `3 log cosh K`. -/
theorem specific_heat_series :
    (∀ i ≤ 32, Odd i → PowerSeries.coeff i (heatOf pressureV) = 0) ∧
      (∀ j ∈ Finset.Icc 1 16, PowerSeries.coeff (2 * j) (heatOf pressureV) ≠ 0) ∧
      ∀ i ≤ 32,
        PowerSeries.coeff i (heatOf pressureV) = PowerSeries.coeff i (heatOf afPressureV) := by
  have hodd : ∀ i < 33, Odd i → chND_aux_heatLit.getD i 0 = 0 := by decide +kernel
  have hne : ∀ j ∈ Finset.Icc 1 16, chND_aux_heatLit.getD (2 * j) 0 ≠ 0 := by decide +kernel
  refine ⟨fun i hi hi' ↦ ?_, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · rw [chND_aux_coeff_heat_table i hi]
    exact hodd i (by omega) hi'
  · rw [chND_aux_coeff_heat_table _ (by simp at hj; omega)]
    exact hne j hj
  · rw [chND_aux_coeff_heat_table i hi, chND_aux_coeff_heat_af i hi]

/-- **C63 (appendix D.2, Rushbrooke).** `α = 2 - 2β_mag - γ` with `β_mag ≃ 0.32631826` and
`γ ≃ 1.23614883` rounds to `0.111215`. Only this arithmetic is stated: the values of `β_mag` and
`γ` come from a fit to external Monte Carlo data and an interpolation formula (refs. [Talapov],
[Hasenbusch], [Kim]) that are not part of this file. -/
theorem rushbrooke_arithmetic : RoundsTo (2 - 2 * 0.32631826 - 1.23614883) 111215 6 := by
  unfold RoundsTo
  norm_num

end IsingGalois
