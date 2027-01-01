import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Numerics.Estimates.IntervalArithmetic

set_option autoImplicit false

/-!
# Paper II challenge: C57, C58 and C64 (appendix D: the critical coupling, the comparisons)

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs are kernel computations on
the data (no `native_decide`).
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

/-! ### Helpers: the coefficients `c_r` and verified enclosures -/

section Helpers

/-- Coefficientwise sum of two integer lists (the shorter one padded with zeros). -/
def chNC_aux_add : List ℤ → List ℤ → List ℤ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: chNC_aux_add l m

/-- `n` coefficients of the quotient of the series `l` by `1 + v` (`p` = previous output). -/
def chNC_aux_div : ℕ → ℤ → List ℤ → List ℤ
  | 0, _, _ => []
  | n + 1, p, l => (l.headD 0 - p) :: chNC_aux_div n (l.headD 0 - p) l.tail

/-- Multiplication by `ξ₀ = v/(1 + v)²`, 33 coefficients. -/
def chNC_aux_mulXi (l : List ℤ) : List ℤ := chNC_aux_div 33 0 (chNC_aux_div 33 0 (0 :: l))

/-- Multiplication by `y = 1 - 4ξ₀`. -/
def chNC_aux_mulY (l : List ℤ) : List ℤ :=
  chNC_aux_add l ((chNC_aux_mulXi l).map fun (a : ℤ) ↦ -4 * a)

/-- `Σ_{k<m} c_k yᵏ` by Horner's rule. -/
def chNC_aux_horner (c : ℕ → ℤ) : ℕ → List ℤ
  | 0 => []
  | m + 1 => chNC_aux_add [c 0] (chNC_aux_mulY (chNC_aux_horner (fun (k : ℕ) ↦ c (k + 1)) m))

/-- The row `ξ₀ⁿ B_n(y)`, 33 coefficients. -/
def chNC_aux_row (n : ℕ) : List ℤ :=
  chNC_aux_mulXi^[n] (chNC_aux_horner (fun (k : ℕ) ↦ dataCoeff n k) (2 * n + 1))

/-- `Σ_{n<m} ξ₀^{n+1} B_{n+1}(y)`. -/
def chNC_aux_rows : ℕ → List ℤ
  | 0 => []
  | m + 1 => chNC_aux_add (chNC_aux_rows m) (chNC_aux_row (m + 1))

/-- The coefficients of `χ₂`. -/
def chNC_aux_chi : List ℤ := chNC_aux_add [1] ((chNC_aux_rows 32).map fun (a : ℤ) ↦ 2 * a)

/-- The coefficients `c_0, …, c_32` of `χ₂` (the list of C55). -/
def chNC_aux_chiLit : List ℤ := [
      1, 6, 30, 150, 726, 3510, 16710, 79494, 375174, 1769686, 8306862, 38975286, 182265822,
      852063558, 3973784886, 18527532310, 86228667894, 401225368086, 1864308847838, 8660961643254,
      40190947325670, 186475398518726, 864404776466406, 4006394107568934, 18554916271112254,
      85923704942057238, 397637244058624494, 1839992653230056950, 8509528288325589438,
      39350934581190850230, 181885145332015353030, 840628109226856546326, 3883554493872938687622]


/-- `f` and the integer list `l` have the same coefficients of `v⁰, …, v³²`. -/
def chNC_aux_Approx (f : ℚ⟦X⟧) (l : List ℤ) : Prop :=
  ∀ i < 33, PowerSeries.coeff i f = ((l.getD i 0 : ℤ) : ℚ)

/-- Coefficients of `chNC_aux_add`. -/
lemma chNC_aux_getD_add (l m : List ℤ) (i : ℕ) :
    (chNC_aux_add l m).getD i 0 = l.getD i 0 + m.getD i 0 := by
  induction l generalizing m i with
  | nil => simp [chNC_aux_add]
  | cons a l ih =>
    cases m with
    | nil => simp [chNC_aux_add]
    | cons b m =>
      cases i with
      | zero => simp [chNC_aux_add]
      | succ i => simp only [chNC_aux_add, List.getD_cons_succ]; exact ih m i

/-- Coefficients of a scaled list. -/
lemma chNC_aux_getD_map (c : ℤ) (l : List ℤ) (i : ℕ) :
    (l.map fun (a : ℤ) ↦ c * a).getD i 0 = c * l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

/-- The list of a sum. -/
lemma chNC_aux_approx_add {f g : ℚ⟦X⟧} {l m : List ℤ} (hf : chNC_aux_Approx f l)
    (hg : chNC_aux_Approx g m) : chNC_aux_Approx (f + g) (chNC_aux_add l m) := by
  intro i hi
  rw [map_add, hf i hi, hg i hi, chNC_aux_getD_add]; push_cast; rfl

/-- The list of a constant multiple. -/
lemma chNC_aux_approx_smul {f : ℚ⟦X⟧} {l : List ℤ} (c : ℤ) (hf : chNC_aux_Approx f l) :
    chNC_aux_Approx (PowerSeries.C (c : ℚ) * f) (l.map fun (a : ℤ) ↦ c * a) := by
  intro i hi
  rw [PowerSeries.coeff_C_mul, hf i hi, chNC_aux_getD_map]; push_cast; rfl

/-- The list of `1`. -/
lemma chNC_aux_approx_one : chNC_aux_Approx 1 [1] := by
  intro i hi
  rw [PowerSeries.coeff_one]
  cases i <;> simp

/-- The list of `0`. -/
lemma chNC_aux_approx_nil : chNC_aux_Approx 0 [] := by
  intro i hi; simp

/-- The list of `v f`. -/
lemma chNC_aux_approx_shift {f : ℚ⟦X⟧} {l : List ℤ} (hf : chNC_aux_Approx f l) :
    chNC_aux_Approx (PowerSeries.X * f) (0 :: l) := by
  intro i hi
  cases i with
  | zero => simp
  | succ i => rw [PowerSeries.coeff_succ_X_mul, hf i (by omega)]; rfl

/-- Coefficients of the tail of a list. -/
lemma chNC_aux_getD_tail (l : List ℤ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l <;> simp

/-- The first coefficient of `chNC_aux_div`. -/
lemma chNC_aux_getD_div_zero (n : ℕ) (p : ℤ) (l : List ℤ) (hn : 0 < n) :
    (chNC_aux_div n p l).getD 0 0 = l.getD 0 0 - p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
  cases l <;> simp [chNC_aux_div]

/-- The recurrence of `chNC_aux_div`. -/
lemma chNC_aux_getD_div_succ (n : ℕ) (p : ℤ) (l : List ℤ) (i : ℕ) (hi : i + 1 < n) :
    (chNC_aux_div n p l).getD (i + 1) 0 = l.getD (i + 1) 0 - (chNC_aux_div n p l).getD i 0 := by
  induction n generalizing p l i with
  | zero => omega
  | succ n ih =>
    simp only [chNC_aux_div, List.getD_cons_succ]
    cases i with
    | zero =>
      rw [chNC_aux_getD_div_zero n _ _ (by omega), chNC_aux_getD_tail, List.getD_cons_zero]
    | succ i =>
      rw [ih _ _ i (by omega), chNC_aux_getD_tail, List.getD_cons_succ]

/-- `chNC_aux_div` computes the quotient by `1 + v`. -/
lemma chNC_aux_approx_div {f g : ℚ⟦X⟧} {l : List ℤ} (hfg : g * (1 + PowerSeries.X) = f)
    (hf : chNC_aux_Approx f l) : chNC_aux_Approx g (chNC_aux_div 33 0 l) := by
  have hc : ∀ k, PowerSeries.coeff k f =
      PowerSeries.coeff k g + PowerSeries.coeff k (g * PowerSeries.X) := by
    intro k; rw [← hfg, mul_add, mul_one, map_add]
  intro i hi
  induction i with
  | zero =>
    rw [chNC_aux_getD_div_zero _ _ _ (by norm_num)]
    push_cast
    rw [← hf 0 hi, hc 0, PowerSeries.coeff_zero_mul_X]
    simp
  | succ i ih =>
    rw [chNC_aux_getD_div_succ _ _ _ _ hi]
    push_cast
    rw [← ih (by omega), ← hf _ hi, hc, PowerSeries.coeff_succ_mul_X]
    ring

/-- `(1 + v)⁻² (1 + v)² = 1`. -/
lemma chNC_aux_inv_mul : PowerSeries.invOfUnit ((1 + PowerSeries.X : ℚ⟦X⟧) ^ 2) 1 *
    (1 + PowerSeries.X) ^ 2 = 1 := by
  rw [mul_comm]
  exact PowerSeries.mul_invOfUnit _ _ (by simp)

/-- The list of `ξ₀ f`. -/
lemma chNC_aux_approx_mulXi {f : ℚ⟦X⟧} {l : List ℤ} (hf : chNC_aux_Approx f l) :
    chNC_aux_Approx (xi0V * f) (chNC_aux_mulXi l) := by
  have hq := chNC_aux_inv_mul
  refine chNC_aux_approx_div (f := xi0V * f * (1 + PowerSeries.X)) rfl
    (chNC_aux_approx_div ?_ (chNC_aux_approx_shift hf))
  rw [xi0V]
  linear_combination (PowerSeries.X * f) * hq

/-- The list of `y f`, from `y = 1 - 4ξ₀`. -/
lemma chNC_aux_approx_mulY {f : ℚ⟦X⟧} {l : List ℤ} (hf : chNC_aux_Approx f l) :
    chNC_aux_Approx (yV * f) (chNC_aux_mulY l) := by
  have hq := chNC_aux_inv_mul
  have e : yV * f = f + PowerSeries.C ((-4 : ℤ) : ℚ) * (xi0V * f) := by
    rw [yV, xi0V, show PowerSeries.C ((-4 : ℤ) : ℚ) = -4 by simp [map_ofNat]]
    linear_combination f * hq
  rw [e]
  exact chNC_aux_approx_add hf (chNC_aux_approx_smul _ (chNC_aux_approx_mulXi hf))

/-- Horner's rule computes `Σ_{k<m} c_k yᵏ`. -/
lemma chNC_aux_approx_horner (m : ℕ) (c : ℕ → ℤ) :
    chNC_aux_Approx (∑ k ∈ Finset.range m, PowerSeries.C ((c k : ℤ) : ℚ) * yV ^ k)
      (chNC_aux_horner c m) := by
  induction m generalizing c with
  | zero => simpa [chNC_aux_horner] using chNC_aux_approx_nil
  | succ m ih =>
    rw [Finset.sum_range_succ', add_comm]
    have e : ∑ k ∈ Finset.range m, PowerSeries.C ((c (k + 1) : ℤ) : ℚ) * yV ^ (k + 1) =
        yV * ∑ k ∈ Finset.range m, PowerSeries.C ((c (k + 1) : ℤ) : ℚ) * yV ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [e, pow_zero, mul_one]
    refine chNC_aux_approx_add ?_ (chNC_aux_approx_mulY (ih fun (k : ℕ) ↦ c (k + 1)))
    simpa using chNC_aux_approx_smul (c 0) chNC_aux_approx_one

/-- The list of `ξ₀ⁿ f`. -/
lemma chNC_aux_approx_iter (n : ℕ) {f : ℚ⟦X⟧} {l : List ℤ} (hf : chNC_aux_Approx f l) :
    chNC_aux_Approx (xi0V ^ n * f) (chNC_aux_mulXi^[n] l) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact chNC_aux_approx_mulXi ih

/-- The list of the thermal row `ξ₀ⁿ B_n(y)`. -/
lemma chNC_aux_approx_row (n : ℕ) : chNC_aux_Approx (thermalRow n) (chNC_aux_row n) := by
  rw [thermalRow, chNC_aux_row]
  refine chNC_aux_approx_iter n ?_
  have e : aeval yV (dataB n) = ∑ k ∈ Finset.range (2 * n + 1),
      PowerSeries.C ((dataCoeff n k : ℤ) : ℚ) * yV ^ k := by
    simp only [dataB, map_sum, map_mul, aeval_C, aeval_X_pow, PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  rw [e]
  exact chNC_aux_approx_horner _ _

/-- The list of `Σ_{n<m} ξ₀^{n+1} B_{n+1}(y)`. -/
lemma chNC_aux_approx_rows (m : ℕ) :
    chNC_aux_Approx (∑ n ∈ Finset.range m, thermalRow (n + 1)) (chNC_aux_rows m) := by
  induction m with
  | zero => simpa [chNC_aux_rows] using chNC_aux_approx_nil
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact chNC_aux_approx_add ih (chNC_aux_approx_row _)

set_option maxRecDepth 100000 in
/-- The kernel computation of the 33 coefficients of `χ₂`. -/
lemma chNC_aux_chi_eq : chNC_aux_chi = chNC_aux_chiLit := by decide +kernel

/-- `c_r` for `r ≤ 32`, from the definition of `χ₂`. -/
lemma chNC_aux_chiCoeff (r : ℕ) (hr : r ≤ 32) :
    chiCoeff r = ((chNC_aux_chiLit.getD r 0 : ℤ) : ℚ) := by
  have h : chNC_aux_Approx chi2V chNC_aux_chi := by
    have e : chi2V = 1 + PowerSeries.C ((2 : ℤ) : ℚ) *
        ∑ n ∈ Finset.range 32, thermalRow (n + 1) := by
      rw [chi2V, show PowerSeries.C ((2 : ℤ) : ℚ) = 2 by simp [map_ofNat],
        show Finset.Icc 1 32 = Finset.Ico 1 33 from rfl, Finset.sum_Ico_eq_sum_range]
      exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]))
    rw [e]
    exact chNC_aux_approx_add chNC_aux_approx_one (chNC_aux_approx_smul _ (chNC_aux_approx_rows _))
  rw [chiCoeff, h r (by omega), chNC_aux_chi_eq]

open NumI

/-- `c_r` as a rational. -/
def chNC_aux_c (r : ℕ) : ℚ := (chNC_aux_chiLit.getD r 0 : ℚ)

/-- `c_r = chNC_aux_c r` for `r ≤ 32`, as reals. -/
lemma chNC_aux_c_eq {r : ℕ} (hr : r ≤ 32) : (chiCoeff r : ℝ) = (chNC_aux_c r : ℝ) := by
  rw [chNC_aux_chiCoeff r hr, chNC_aux_c]

/-- An enclosure of `ℓ_j`. -/
def chNC_aux_ellI (j : ℕ) : Option QI :=
  (QI.pt (chNC_aux_c (j - 2) ^ 2 / (chNC_aux_c j * chNC_aux_c (j - 4)))).log 8

/-- Soundness of the enclosure of `ℓ_j`. -/
lemma chNC_aux_ellI_sound {j : ℕ} (hj : j ≤ 32) {I : QI} (h : chNC_aux_ellI j = some I) :
    I.Mem (ellMR j) := by
  have := QI.mem_log (QI.mem_pt _) h
  rw [ellMR, chNC_aux_c_eq hj, chNC_aux_c_eq (by omega : j - 2 ≤ 32),
    chNC_aux_c_eq (by omega : j - 4 ≤ 32)]
  push_cast at this
  exact this

/-- An enclosure of `s_j`. -/
def chNC_aux_sI (j : ℕ) : Option QI :=
  (chNC_aux_ellI j).bind fun (e1 : QI) ↦ e1.inv.bind fun (a : QI) ↦
    (chNC_aux_ellI (j - 1)).bind fun (e2 : QI) ↦ e2.inv.bind fun (b : QI) ↦ some (a.add b).half

/-- Soundness of the enclosure of `s_j`. -/
lemma chNC_aux_sI_sound {j : ℕ} (hj : j ≤ 32) {I : QI} (h : chNC_aux_sI j = some I) :
    I.Mem (sMR j) := by
  simp only [chNC_aux_sI, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨e1, he1, a, ha, e2, he2, b, hb, rfl⟩ := h
  exact QI.mem_half (QI.mem_add (QI.mem_inv (chNC_aux_ellI_sound hj he1) ha)
    (QI.mem_inv (chNC_aux_ellI_sound (by omega) he2) hb))

/-- An enclosure of the modified ratio approximant `M_r`. -/
def chNC_aux_MI (r : ℕ) : Option QI :=
  (chNC_aux_sI r).bind fun (s : QI) ↦ (chNC_aux_sI (r - 2)).bind fun (s2 : QI) ↦
    ((s.add s2).div ((s.mul (s.sub s2)).add (s.mul (s.sub s2)))).bind fun (e : QI) ↦
      (e.exp 14).bind fun (ex : QI) ↦
        ((QI.pt (chNC_aux_c (r - 2) * chNC_aux_c (r - 3) /
          (chNC_aux_c r * chNC_aux_c (r - 1)))).root 4).bind fun (rt : QI) ↦ some (rt.mul ex)

/-- Soundness of the enclosure of `M_r`. -/
lemma chNC_aux_MI_sound {r : ℕ} (hr : r ≤ 32) {I : QI} (h : chNC_aux_MI r = some I) :
    I.Mem (modRatio r) := by
  simp only [chNC_aux_MI, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨s, hs, s2, hs2, e, he, ex, hex, rt, hrt, rfl⟩ := h
  have hs' := chNC_aux_sI_sound hr hs
  have hs2' := chNC_aux_sI_sound (by omega) hs2
  have hden : ((s.mul (s.sub s2)).add (s.mul (s.sub s2))).Mem
      (2 * sMR r * (sMR r - sMR (r - 2))) := by
    have := QI.mem_add (QI.mem_mul hs' (QI.mem_sub hs' hs2'))
      (QI.mem_mul hs' (QI.mem_sub hs' hs2'))
    convert this using 1; ring
  have he' := QI.mem_div (QI.mem_add hs' hs2') hden he
  have hrt' := QI.mem_root (QI.mem_pt _) hrt
  push_cast at hrt'
  rw [modRatio, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, chNC_aux_c_eq hr,
    chNC_aux_c_eq (by omega : r - 1 ≤ 32), chNC_aux_c_eq (by omega : r - 2 ≤ 32),
    chNC_aux_c_eq (by omega : r - 3 ≤ 32)]
  exact QI.mem_mul hrt' (QI.mem_exp he' hex)

/-- The enclosures of `M_0, …, M_32`, evaluated once. -/
def chNC_aux_MList : List (Option QI) := (List.range 33).map chNC_aux_MI

/-- The enclosure of `M_r` from the list (`[0, 0]` if it failed). -/
def chNC_aux_MIt (r : ℕ) : QI := (chNC_aux_MList.getD r none).getD ⟨0, 0⟩

/-- An enclosure of `x_r = r^{-1-m/d}`. -/
def chNC_aux_xI (r m d : ℕ) : Option QI := (QI.pt (1 / (r : ℚ) ^ (d + m))).root d

/-- The enclosure of `x_r` (`[0, 0]` if it failed). -/
def chNC_aux_XIt (r m d : ℕ) : QI := (chNC_aux_xI r m d).getD ⟨0, 0⟩

/-- The orders `32 - p, 30 - p, …` (`w` of them) as a list. -/
def chNC_aux_orders (w p : ℕ) : List ℕ := (List.range w).map fun (i : ℕ) ↦ 32 - p - 2 * i

/-- All enclosures needed by the fit of parity `p` succeeded. -/
def chNC_aux_okPts (m d w p : ℕ) : Bool :=
  (chNC_aux_orders w p).all fun (r : ℕ) ↦
    (chNC_aux_xI r m d).isSome && (chNC_aux_MList.getD r none).isSome

/-- An enclosure of `artanh` on an interval inside `(-1, 1)`. -/
def chNC_aux_artanhIv (I : QI) : Option QI :=
  if -1 < I.lo ∧ I.hi < 1 then
    (artanhI I.lo).bind fun (a : QI) ↦ (artanhI I.hi).bind fun (b : QI) ↦ some ⟨a.lo, b.hi⟩
  else none

/-- The enclosures of `tanh K_c`, `K_c` and `k_B T_c/J` for `(δ, w) = (m/d, w)`. -/
def chNC_aux_tc (m d w : ℕ) : Option (QI × QI × QI) :=
  (lsI (chNC_aux_orders w 0) (fun (r : ℕ) ↦ chNC_aux_XIt r m d) chNC_aux_MIt).bind
    fun (e : QI) ↦
  (lsI (chNC_aux_orders w 1) (fun (r : ℕ) ↦ chNC_aux_XIt r m d) chNC_aux_MIt).bind
    fun (o : QI) ↦
  (chNC_aux_artanhIv (e.add o).half).bind fun (a : QI) ↦
  a.inv.bind fun (t : QI) ↦ some ((e.add o).half, a, t)

/-- Soundness of the stored enclosure of `M_r`. -/
lemma chNC_aux_MIt_mem {r : ℕ} (hr : r ≤ 32) (h : (chNC_aux_MList.getD r none).isSome) :
    (chNC_aux_MIt r).Mem (modRatio r) := by
  have e : chNC_aux_MList.getD r none = chNC_aux_MI r := by
    simp [chNC_aux_MList, List.getD_eq_getElem?_getD, show r < 33 by omega]
  rw [e] at h
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 h
  rw [chNC_aux_MIt, e, hI, Option.getD_some]
  exact chNC_aux_MI_sound hr hI

/-- Soundness of the enclosure of the intercept of one parity. -/
lemma chNC_aux_fit_sound {m d w p : ℕ} (hd : 0 < d) (hw : w ≤ 15) (hp : p ≤ 1)
    (hok : chNC_aux_okPts m d w p = true) {I : QI}
    (h : lsI (chNC_aux_orders w p) (fun (r : ℕ) ↦ chNC_aux_XIt r m d) chNC_aux_MIt = some I) :
    I.Mem (parityIntercept ((m : ℝ) / d) w p) := by
  simp only [chNC_aux_okPts, List.all_eq_true, Bool.and_eq_true] at hok
  have hl : lastOrders w p = (chNC_aux_orders w p).toFinset := by
    ext a; simp [lastOrders, chNC_aux_orders]
  have hnd : (chNC_aux_orders w p).Nodup :=
    List.nodup_range.map_on fun a ha b hb hab ↦ by
      simp only [List.mem_range] at ha hb; omega
  have hmem : ∀ r ∈ chNC_aux_orders w p, 0 < r ∧ r ≤ 32 := by
    intro r hr
    simp only [chNC_aux_orders, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, rfl⟩ := hr; omega
  rw [parityIntercept, hl]
  refine lsI_sound hnd (fun r hr ↦ ?_) (fun r hr ↦ ?_) h
  · obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 (hok r hr).1
    simp only [chNC_aux_XIt, hJ, Option.getD_some]
    rw [rpow_eq_root (hmem r hr).1 hd]
    exact QI.mem_root (QI.mem_pt _) hJ
  · exact chNC_aux_MIt_mem (hmem r hr).2 (hok r hr).2

/-- Soundness of the enclosure of `artanh` on an interval. -/
lemma chNC_aux_artanhIv_sound {I J : QI} {x : ℝ} (hx : I.Mem x)
    (h : chNC_aux_artanhIv I = some J) : J.Mem (Real.artanh x) := by
  unfold chNC_aux_artanhIv at h
  split_ifs at h with hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  have hlo : (-1 : ℝ) < I.lo := by exact_mod_cast hc.1
  have hhi : (I.hi : ℝ) < 1 := by exact_mod_cast hc.2
  have hle : (I.lo : ℝ) ≤ I.hi := hx.1.trans hx.2
  have h1 : |I.lo| < 1 := by
    rw [abs_lt]; constructor <;> [exact hc.1; exact_mod_cast hle.trans_lt hhi]
  have h2 : |I.hi| < 1 := by
    rw [abs_lt]; constructor <;> [exact_mod_cast hlo.trans_le hle; exact hc.2]
  exact ⟨(artanhI_sound h1 ha).1.trans (Real.artanh_le_artanh hlo (by linarith [hx.2]) hx.1),
    (Real.artanh_le_artanh (by linarith [hx.1]) hhi hx.2).trans (artanhI_sound h2 hb).2⟩

/-- Soundness of the enclosures of `tanh K_c`, `K_c` and `k_B T_c/J`. -/
lemma chNC_aux_tc_sound {m d w : ℕ} (hd : 0 < d) (hw : w ≤ 15)
    (hok0 : chNC_aux_okPts m d w 0 = true) (hok1 : chNC_aux_okPts m d w 1 = true)
    {V A T : QI} (h : chNC_aux_tc m d w = some (V, A, T)) :
    V.Mem (tanhKcEst ((m : ℝ) / d) w) ∧ A.Mem (Real.artanh (tanhKcEst ((m : ℝ) / d) w)) ∧
      T.Mem (1 / Real.artanh (tanhKcEst ((m : ℝ) / d) w)) := by
  simp only [chNC_aux_tc, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨e, he, o, ho, a, ha, t, ht, rfl, rfl, rfl⟩ := h
  have hV : ((e.add o).half).Mem (tanhKcEst ((m : ℝ) / d) w) :=
    QI.mem_half (QI.mem_add (chNC_aux_fit_sound hd hw (by norm_num) hok0 he)
      (chNC_aux_fit_sound hd hw (by norm_num) hok1 ho))
  have hA := chNC_aux_artanhIv_sound hV ha
  exact ⟨hV, hA, by rw [one_div]; exact QI.mem_inv hA ht⟩

/-- The enclosure `I` lies in the rounding cell of `m · 10^{-e}`. -/
def chNC_aux_inCell (I : QI) (m : ℤ) (e : ℕ) : Bool :=
  decide (((m : ℚ) - 1 / 2) / 10 ^ e ≤ I.lo) && decide (I.hi < ((m : ℚ) + 1 / 2) / 10 ^ e)

/-- An enclosure inside a rounding cell proves `RoundsTo`. -/
lemma chNC_aux_rounds {I : QI} {x : ℝ} {m : ℤ} {e : ℕ} (hx : I.Mem x)
    (h : chNC_aux_inCell I m e = true) : RoundsTo x m e := by
  simp only [chNC_aux_inCell, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : ((((m : ℚ) - 1 / 2) / 10 ^ e : ℚ) : ℝ) ≤ I.lo := by exact_mod_cast h.1
  have h2 : (I.hi : ℝ) < ((((m : ℚ) + 1 / 2) / 10 ^ e : ℚ) : ℝ) := by exact_mod_cast h.2
  push_cast at h1 h2
  exact ⟨h1.trans hx.1, hx.2.trans_lt h2⟩

/-- The check of the choice `(δ, w) = (m/d, w)`: all enclosures succeed and satisfy `P`. -/
def chNC_aux_cell (m d w : ℕ) (P : QI × QI × QI → Bool) : Bool :=
  chNC_aux_okPts m d w 0 && chNC_aux_okPts m d w 1 && (chNC_aux_tc m d w).any P

/-- Soundness of the check of one choice `(δ, w)`. -/
lemma chNC_aux_cell_sound {m d w : ℕ} (hd : 0 < d) (hw : w ≤ 15) {P : QI × QI × QI → Bool}
    (h : chNC_aux_cell m d w P = true) : ∃ V A T : QI, P (V, A, T) = true ∧
      V.Mem (tanhKcEst ((m : ℝ) / d) w) ∧ A.Mem (Real.artanh (tanhKcEst ((m : ℝ) / d) w)) ∧
      T.Mem (1 / Real.artanh (tanhKcEst ((m : ℝ) / d) w)) := by
  simp only [chNC_aux_cell, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨⟨h0, h1⟩, ⟨V, A, T⟩, ht, hP⟩ := h
  exact ⟨V, A, T, hP, chNC_aux_tc_sound hd hw h0 h1 ht⟩

/-- The kernel check of the selected choice `(δ, w) = (0.40, 3)`. -/
lemma chNC_aux_selected_check : chNC_aux_cell 8 20 3 (fun (t : QI × QI × QI) ↦
    chNC_aux_inCell t.1 2180942730 10 && chNC_aux_inCell t.2.1 2216543328 10 &&
      chNC_aux_inCell t.2.2 451152922 8) = true := by
  decide +kernel

/-- The three roundings of the selected estimate. -/
lemma chNC_aux_selected :
    RoundsTo (tanhKcEst 0.40 3) 2180942730 10 ∧
      RoundsTo (Real.artanh (tanhKcEst 0.40 3)) 2216543328 10 ∧
      RoundsTo (1 / Real.artanh (tanhKcEst 0.40 3)) 451152922 8 := by
  obtain ⟨V, A, T, hP, hV, hA, hT⟩ :=
    chNC_aux_cell_sound (by norm_num) (by norm_num) chNC_aux_selected_check
  simp only [Bool.and_eq_true] at hP
  rw [show ((8 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) = 0.40 by norm_num] at hV hA hT
  exact ⟨chNC_aux_rounds hV hP.1.1, chNC_aux_rounds hA hP.1.2, chNC_aux_rounds hT hP.2⟩

/-- The enclosure (if any) excludes `0`. -/
def chNC_aux_excl0 (o : Option QI) : Bool :=
  o.any fun (I : QI) ↦ decide (0 < I.lo) || decide (I.hi < 0)

/-- An enclosure excluding `0` proves `x ≠ 0`. -/
lemma chNC_aux_ne_zero {o : Option QI} {x : ℝ} (hs : ∀ I, o = some I → I.Mem x)
    (h : chNC_aux_excl0 o = true) : x ≠ 0 := by
  simp only [chNC_aux_excl0, Option.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨I, hI, h⟩ := h
  have hx := hs I hI
  rcases h with h | h
  · have : (0 : ℝ) < I.lo := by exact_mod_cast h
    exact (this.trans_le hx.1).ne'
  · have : (I.hi : ℝ) < 0 := by exact_mod_cast h
    exact (hx.2.trans_lt this).ne

/-- An enclosure of `s_r (s_r - s_{r-2})`. -/
def chNC_aux_sProdI (r : ℕ) : Option QI :=
  (chNC_aux_sI r).bind fun (s : QI) ↦ (chNC_aux_sI (r - 2)).bind fun (s2 : QI) ↦
    some (s.mul (s.sub s2))

/-- Soundness of the enclosure of `s_r (s_r - s_{r-2})`. -/
lemma chNC_aux_sProdI_sound {r : ℕ} (hr : r ≤ 32) {I : QI} (h : chNC_aux_sProdI r = some I) :
    I.Mem (sMR r * (sMR r - sMR (r - 2))) := by
  simp only [chNC_aux_sProdI, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨s, hs, s2, hs2, rfl⟩ := h
  exact QI.mem_mul (chNC_aux_sI_sound hr hs)
    (QI.mem_sub (chNC_aux_sI_sound hr hs) (chNC_aux_sI_sound (by omega) hs2))

/-- The kernel check that `c_0, …, c_32` are positive. -/
lemma chNC_aux_positive_check :
    (List.range 33).all (fun (r : ℕ) ↦ decide (0 < chNC_aux_chiLit.getD r 0)) = true := by
  decide +kernel

/-- The kernel check that `ℓ_j`, `4 ≤ j ≤ 32`, and `s_r (s_r - s_{r-2})`,
`7 ≤ r ≤ 32`, are bounded away from `0`. -/
lemma chNC_aux_nonzero_check :
    (List.range 33).all (fun (j : ℕ) ↦ decide (j < 4) || chNC_aux_excl0 (chNC_aux_ellI j)) &&
      (List.range 33).all (fun (r : ℕ) ↦ decide (r < 7) || chNC_aux_excl0 (chNC_aux_sProdI r))
      = true := by
  decide +kernel

/-- The numerators `20 δ` of the grid of correction exponents. -/
def chNC_aux_mL : List ℕ := [8, 9, 10, 11, 12, 13, 14, 15, 16, 20]

/-- The grid of exponents as fractions `m/20`. -/
lemma chNC_aux_deltaGrid (i : Fin 10) :
    deltaGrid i = ((chNC_aux_mL.getD i 0 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) := by
  fin_cases i <;> norm_num [deltaGrid, chNC_aux_mL]

/-- Bounds `4.511453224 ≤ k_B T_c/J ≤ 4.5115292238` for all 30 choices, and the least one. -/
def chNC_aux_range_check : Bool :=
  (List.range 10).all (fun (k : ℕ) ↦ (List.range 3).all fun (w : ℕ) ↦
    chNC_aux_cell (chNC_aux_mL.getD k 0) 20 (w + 3) fun (t : QI × QI × QI) ↦
      decide (4511453224 / 10 ^ 9 ≤ t.2.2.lo) && decide (t.2.2.hi ≤ 45115292238 / 10 ^ 10)) &&
  chNC_aux_cell 20 20 5 fun (t : QI × QI × QI) ↦ decide (t.2.2.hi < 4511453225 / 10 ^ 9)

/-- The kernel check of the 30 choices. -/
lemma chNC_aux_range_check_eq : chNC_aux_range_check = true := by
  decide +kernel

/-- The bounds `4.511453224 ≤ k_B T_c/J ≤ 4.5115292238` for all 30 choices. -/
lemma chNC_aux_range_all (i : Fin 10) (w : Fin 3) :
    (4511453224 / 10 ^ 9 : ℝ) ≤ 1 / Real.artanh (tanhKcEst (deltaGrid i) ((w : ℕ) + 3)) ∧
      1 / Real.artanh (tanhKcEst (deltaGrid i) ((w : ℕ) + 3)) ≤ 45115292238 / 10 ^ 10 := by
  have h := chNC_aux_range_check_eq
  simp only [chNC_aux_range_check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨V, A, T, hP, -, -, hT⟩ :=
    chNC_aux_cell_sound (by norm_num) (by omega) (h.1 i i.2 w w.2)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
  rw [chNC_aux_deltaGrid]
  have h1 : (((4511453224 / 10 ^ 9 : ℚ)) : ℝ) ≤ T.lo := by exact_mod_cast hP.1
  have h2 : (T.hi : ℝ) ≤ ((45115292238 / 10 ^ 10 : ℚ) : ℝ) := by exact_mod_cast hP.2
  push_cast at h1 h2
  exact ⟨h1.trans hT.1, hT.2.trans h2⟩

/-- The choice `(δ, w) = (1.00, 5)` gives `k_B T_c/J < 4.511453225`. -/
lemma chNC_aux_range_min :
    1 / Real.artanh (tanhKcEst (deltaGrid 9) (((2 : Fin 3) : ℕ) + 3)) < 4511453225 / 10 ^ 9 := by
  have h := chNC_aux_range_check_eq
  simp only [chNC_aux_range_check, Bool.and_eq_true] at h
  obtain ⟨V, A, T, hP, -, -, hT⟩ := chNC_aux_cell_sound (by norm_num) (by norm_num) h.2
  simp only [decide_eq_true_eq] at hP
  rw [show deltaGrid 9 = ((20 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) by norm_num [deltaGrid]]
  have h2 : (T.hi : ℝ) < ((4511453225 / 10 ^ 9 : ℚ) : ℝ) := by exact_mod_cast hP
  push_cast at h2
  exact hT.2.trans_lt h2

/-- `artanh 0.2180942730` rounds to `0.2216543328`. -/
lemma chNC_aux_artanh_printed : RoundsTo (Real.artanh 0.2180942730) 2216543328 10 := by
  have h : (artanhI (2180942730 / 10 ^ 10)).any
      (fun (I : QI) ↦ chNC_aux_inCell I 2216543328 10) = true := by
    decide +kernel
  obtain ⟨I, hI, hc⟩ := (Option.any_eq_true _ _).1 h
  have := chNC_aux_rounds (artanhI_sound (by norm_num [abs_lt]) hI) hc
  rwa [show (((2180942730 / 10 ^ 10 : ℚ)) : ℝ) = 0.2180942730 by norm_num] at this

end Helpers

/-- **C57 (appendix D.1, eq:modified-ratio and eq:critical-coupling).** The coefficients `c_r`,
`r ≤ 32`, are positive (so the ratios under the root and in the logarithms are defined and
positive); for `7 ≤ r ≤ 32`, `ℓ_j ≠ 0` for `r - 3 ≤ j ≤ r` and `s_r(s_r - s_{r-2}) ≠ 0`; and the
estimate with `δ = 0.40` and the last three approximants of each parity (orders `(28, 30, 32)` and
`(27, 29, 31)`) rounds to `tanh K_c ≃ 0.2180942730`, with `K_c = artanh(tanh K_c) ≃ 0.2216543328`
and `k_B T_c/J = 1/K_c ≃ 4.51152922`. -/
theorem critical_coupling_estimate :
    (∀ r ≤ 32, 0 < chiCoeff r) ∧
      (∀ r ∈ Finset.Icc 7 32,
        (∀ j ∈ Finset.Icc (r - 3) r, ellMR j ≠ 0) ∧ sMR r * (sMR r - sMR (r - 2)) ≠ 0) ∧
      RoundsTo (tanhKcEst 0.40 3) 2180942730 10 ∧
      RoundsTo (Real.artanh (tanhKcEst 0.40 3)) 2216543328 10 ∧
      RoundsTo (1 / Real.artanh (tanhKcEst 0.40 3)) 451152922 8 := by
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, chNC_aux_selected⟩
  · have h := chNC_aux_positive_check
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    rw [chNC_aux_chiCoeff r hr]
    exact_mod_cast h r (by omega)
  · have h := chNC_aux_nonzero_check
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rw [Finset.mem_Icc] at hr
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [Finset.mem_Icc] at hj
      exact chNC_aux_ne_zero (fun I hI ↦ chNC_aux_ellI_sound (by omega) hI)
        ((h.1 j (by omega)).resolve_left (by omega))
    · exact chNC_aux_ne_zero (fun I hI ↦ chNC_aux_sProdI_sound hr.2 hI)
        ((h.2 r (by omega)).resolve_left (by omega))

/-- **C58 (appendix D.1, the range over the 30 choices).** Over `δ ∈ {0.40, 0.45, …, 0.80, 1.00}`
and the last `w ∈ {3, 4, 5}` approximants of each parity, the least and the greatest estimate of
`k_B T_c/J = 1/artanh(tanh K_c)` round to `4.51145322` and `4.51152922`. -/
theorem critical_temperature_range :
    RoundsTo (⨅ (i : Fin 10) (w : Fin 3),
        1 / Real.artanh (tanhKcEst (deltaGrid i) ((w : ℕ) + 3))) 451145322 8 ∧
      RoundsTo (⨆ (i : Fin 10) (w : Fin 3),
        1 / Real.artanh (tanhKcEst (deltaGrid i) ((w : ℕ) + 3))) 451152922 8 := by
  set f : Fin 10 → Fin 3 → ℝ :=
    fun i w ↦ 1 / Real.artanh (tanhKcEst (deltaGrid i) ((w : ℕ) + 3)) with hf
  have hb := chNC_aux_range_all
  have hmax : RoundsTo (f 0 0) 451152922 8 := by
    have h := chNC_aux_selected.2.2
    simpa [hf, deltaGrid] using h
  have hmin := chNC_aux_range_min
  unfold RoundsTo at hmax ⊢
  push_cast at hmax ⊢
  constructor
  · constructor
    · refine le_ciInf fun i ↦ le_ciInf fun w ↦ ?_
      linarith [(hb i w).1]
    · have h1 : (⨅ (i : Fin 10) (w : Fin 3), f i w) ≤ ⨅ (w : Fin 3), f 9 w :=
        ciInf_le (Set.finite_range _).bddBelow 9
      have h2 : (⨅ (w : Fin 3), f 9 w) ≤ f 9 2 := ciInf_le (Set.finite_range _).bddBelow 2
      have h3 : f 9 2 < 4511453225 / 10 ^ 9 := hmin
      linarith
  · constructor
    · have h1 : (⨆ (w : Fin 3), f 0 w) ≤ ⨆ (i : Fin 10) (w : Fin 3), f i w :=
        le_ciSup (f := fun (i : Fin 10) ↦ ⨆ (w : Fin 3), f i w)
          (Set.finite_range _).bddAbove 0
      have h2 : f 0 0 ≤ ⨆ (w : Fin 3), f 0 w := le_ciSup (Set.finite_range _).bddAbove 0
      linarith [hmax.1]
    · have : (⨆ (i : Fin 10) (w : Fin 3), f i w) ≤ 45115292238 / 10 ^ 10 :=
        ciSup_le fun i ↦ ciSup_le fun w ↦ (hb i w).2
      linarith

/-- **C64 (appendix D.3, the comparisons).** (i) The printed values in (eq:critical-coupling) are
consistent: `artanh 0.2180942730 ≃ 0.2216543328` and `1/0.2216543328 ≃ 4.51152922`. (ii) The Monte
Carlo coupling `0.221654626` gives `k_B T_c/J = 1/K_c ≃ 4.51152326`, which the printed series value
`4.51152922`, and the D.1 estimate itself, exceed by `1.32` parts per million. (iii) The reference
values of `α` in table `tab:critical-comparisons` from `α = 2 - 3ν`: `ν = 0.629912(86)` gives
`0.110264(258)`, `ν = 0.63012(16)` gives `0.1096(5)`, and `1/ν = 3 - Δ_ε`, `Δ_ε = 1.41262528(29)`,
gives `0.11008708(35)` (uncertainties propagated linearly). (iv) The two series estimates differ
from the bootstrap value `0.11008708` by `+0.00216` and `-0.01191`. -/
theorem comparison_arithmetic :
    (RoundsTo (Real.artanh 0.2180942730) 2216543328 10 ∧ RoundsTo (1 / 0.2216543328) 451152922 8) ∧
      (RoundsTo (1 / 0.221654626) 451152326 8 ∧
        RoundsTo ((4.51152922 - 4.51152326) / 4.51152326 * 10 ^ 6) 132 2 ∧
        RoundsTo ((1 / Real.artanh (tanhKcEst 0.40 3) - 1 / 0.221654626) / (1 / 0.221654626) *
          10 ^ 6) 132 2) ∧
      ((2 - 3 * 0.629912 : ℝ) = 0.110264 ∧ (3 * 0.000086 : ℝ) = 0.000258 ∧
        RoundsTo (2 - 3 * 0.63012) 1096 4 ∧ RoundsTo (3 * 0.00016) 5 4 ∧
        RoundsTo (2 - 3 / (3 - 1.41262528)) 11008708 8 ∧
        RoundsTo (3 / (3 - 1.41262528) ^ 2 * 0.00000029) 35 8) ∧
      (RoundsTo (0.11225 - 0.11008708) 216 5 ∧ RoundsTo (0.09818 - 0.11008708) (-1191) 5) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact chNC_aux_artanh_printed
  · unfold RoundsTo; norm_num
  · unfold RoundsTo; norm_num
  · unfold RoundsTo; norm_num
  · have h := chNC_aux_selected.2.2
    unfold RoundsTo at h ⊢
    set T := 1 / Real.artanh (tanhKcEst 0.40 3)
    norm_num at h ⊢
    constructor <;> nlinarith [h.1, h.2]
  · norm_num
  · norm_num
  · unfold RoundsTo; norm_num
  · unfold RoundsTo; norm_num
  · unfold RoundsTo; norm_num
  · unfold RoundsTo; norm_num
  · unfold RoundsTo; norm_num
  · unfold RoundsTo; norm_num

end IsingGalois
