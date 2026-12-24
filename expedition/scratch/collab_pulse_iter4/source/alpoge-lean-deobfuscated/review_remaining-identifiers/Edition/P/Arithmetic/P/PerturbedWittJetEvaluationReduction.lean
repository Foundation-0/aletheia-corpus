/- Reading edition
Control coefficients and translations in the Witt filtration. Combine bounds on shifted coefficients
and the inverse Jacobian with the perturbed equation and evaluation lemmas to estimate the jet.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions
import P.Arithmetic.W.WittStageCoefficientBoundReductions
import P.Vojta.P.ProductBoundForGrowthIterates

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial squareThickening)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

namespace FilteredWittTranslationReduction

section Graded
variable {A ι : Type} [CommRing A] {Φ : ℕ → AddSubgroup A}

private def coeffsInFiltration (Φ : ℕ → AddSubgroup A) (e : ℕ) (q : MvPolynomial ι A) : Prop :=
  ∀ a, q.coeff a ∈ Φ e

private theorem coeffs_in_filtration_mono (hmono : Monotone Φ) {e e' : ℕ} (h : e ≤ e')
    {q : MvPolynomial ι A} (hq : coeffsInFiltration Φ e q) : coeffsInFiltration Φ e' q :=
  fun a => hmono h (hq a)

private theorem coeffs_in_filtration_const {e : ℕ} {r : A} (hr : r ∈ Φ e) :
    coeffsInFiltration Φ e (C r : MvPolynomial ι A) := by
  intro a
  classical
  rw [coeff_C]
  split_ifs
  · exact hr
  · exact zero_mem _

private theorem coeffs_in_filtration_var (hmono : Monotone Φ) (hBase4 : (1 : A) ∈ Φ 0) (e : ℕ)
    (l : ι) : coeffsInFiltration Φ e (X l : MvPolynomial ι A) := by
  classical
  intro a
  rw [coeff_X]
  split_ifs
  · exact hmono (Nat.zero_le e) hBase4
  · exact zero_mem _

private theorem coeffs_in_filtration_add {e : ℕ} {q r : MvPolynomial ι A} (hq : coeffsInFiltration Φ e q)
    (hr : coeffsInFiltration Φ e r) : coeffsInFiltration Φ e (q + r) :=
  fun a => by simpa using add_mem (hq a) (hr a)

private theorem coeffs_in_filtration_sub {e : ℕ} {q r : MvPolynomial ι A} (hq : coeffsInFiltration Φ e q)
    (hr : coeffsInFiltration Φ e r) : coeffsInFiltration Φ e (q - r) :=
  fun a => by rw [coeff_sub]; exact sub_mem (hq a) (hr a)

private theorem coeffs_in_filtration_sum {e : ℕ} {β : Type} (s : Finset β) (f : β → MvPolynomial ι A)
    (h : ∀ b ∈ s, coeffsInFiltration Φ e (f b)) : coeffsInFiltration Φ e (∑ b ∈ s, f b) :=
  fun a => by rw [coeff_sum]; exact sum_mem fun b hb => h b hb a

private theorem coeffs_in_filtration_mul (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {e e' : ℕ} {q r : MvPolynomial ι A} (hq : coeffsInFiltration Φ e q) (hr : coeffsInFiltration Φ e' r) :
    coeffsInFiltration Φ (e + e') (q * r) := by
  classical
  intro a
  rw [coeff_mul]
  exact sum_mem fun u _ => hmul _ _ _ _ (hq _) (hr _)

private theorem coeffs_in_filtration_one (hBase4 : (1 : A) ∈ Φ 0) : coeffsInFiltration Φ 0 (1 : MvPolynomial ι A) := by
  rw [← C_1]
  exact coeffs_in_filtration_const hBase4

private theorem coeffs_in_filtration_pow (hBase4 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {e : ℕ}
    {q : MvPolynomial ι A} (hq : coeffsInFiltration Φ e q) (n : ℕ) : coeffsInFiltration Φ (n * e) (q ^ n) := by
  induction n with
  | zero => simpa using coeffs_in_filtration_one hBase4
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeffs_in_filtration_mul hmul ih hq

private theorem coeffs_in_filtration_prod (hBase4 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → MvPolynomial ι A) (d : β → ℕ)
    (h : ∀ b ∈ s, coeffsInFiltration Φ (d b) (f b)) :
    coeffsInFiltration Φ (∑ b ∈ s, d b) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffs_in_filtration_one hBase4
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact coeffs_in_filtration_mul hmul (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem prod_mem_filtration_sum2 (hBase4 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    {β : Type}
    (s : Finset β) (f : β → A) (d : β → ℕ) (h : ∀ b ∈ s, f b ∈ Φ (d b)) :
    ∏ b ∈ s, f b ∈ Φ (∑ b ∈ s, d b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hBase4
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact hmul _ _ _ _ (h b (Finset.mem_insert_self b s))
      (ih fun b' hb' => h b' (Finset.mem_insert_of_mem hb'))

private theorem det_mem_filtration (hBase4 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) : N.det ∈ Φ (card ι * e) := by
  rw [Matrix.det_apply]
  refine sum_mem fun τ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem ?_ _
  have := prod_mem_filtration_sum2 hBase4 hmul Finset.univ (fun i => N (τ i) i) (fun _ => e) fun i _ => h _ _
  simpa [Finset.sum_const, Finset.card_univ] using this

private theorem adjugate_entry_mem_filtration (hmono : Monotone Φ) (hBase4 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
    [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) {e : ℕ} (h : ∀ i j, N i j ∈ Φ e) (i j : ι) :
    N.adjugate i j ∈ Φ (card ι * e) := by
  rw [Matrix.adjugate_apply]
  refine det_mem_filtration hBase4 hmul _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact hmono (Nat.zero_le e) hBase4
    · exact zero_mem _
  · exact h a b

end Graded

section Expansion
variable {A ι : Type} [CommRing A] (x : ι → A)

private theorem coeff_mul_const_add_var (P : MvPolynomial ι A) (a : A) (n : ι) (m : ι →₀ ℕ) :
    (P * (C a + X n)).coeff m = P.coeff m * a + (P * X n).coeff m := by
  have h1 : (P * C a).coeff m = P.coeff m * a := by rw [mul_comm, coeff_C_mul, mul_comm]
  rw [mul_add]
  simp [h1]

private theorem translated_coeff_zero_eq_eval (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff 0 = eval x F := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    rw [map_mul, aeval_X, coeff_mul_const_add_var, hf, coeff_mul_X']
    simp [mul_comm]

private theorem translated_linear_coeff_eq_pderiv (j : ι) (F : MvPolynomial ι A) :
    (aeval (fun l => C (x l) + X l) F).coeff (Finsupp.single j 1) = eval x (pderiv j F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a =>
    have hNonzero : (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [coeff_C, hNonzero]
  | add f g hf hg => rw [map_add, map_add, map_add, ← hf, ← hg]; simp
  | mul_X f n hf =>
    have hsum : ((aeval fun l => C (x l) + X l) f * (C (x n) + X n)).coeff (Finsupp.single j 1) =
        ((aeval fun l => C (x l) + X l) f).coeff (Finsupp.single j 1) * x n +
          ((aeval fun l => C (x l) + X l) f * X n).coeff (Finsupp.single j 1) := by
      exact coeff_mul_const_add_var _ _ _ _
    rw [map_mul, aeval_X, hsum, hf, coeff_mul_X', pderiv_mul, map_add, map_mul, map_mul, eval_X]
    by_cases hn : n = j
    · subst hn
      simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte, tsub_self]
      rw [translated_coeff_zero_eq_eval, pderiv_X_self, map_one, mul_one]
    · have hn' : n ∉ (Finsupp.single j 1).support := by simp [hn]
      simp only [hn', ↓reduceIte]
      rw [pderiv_X_of_ne hn, map_zero, mul_zero, add_zero]

private theorem translated_coeffs_in_filtration {Φ : ℕ → AddSubgroup A}
    (hmono : Monotone Φ) (hBase4 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) {c k : ℕ}
    (hx : ∀ l, x l ∈ Φ c) (F : MvPolynomial ι A) (hF : ∀ a, F.coeff a ∈ Φ 0)
    (hIndexWeightEq : ∀ b ∈ F.support, (b.sum fun _ e => e) ≤ k) :
    coeffsInFiltration Φ (c * k) (aeval (fun l => C (x l) + X l) F) := by
  classical
  have hl : ∀ l, coeffsInFiltration Φ c (C (x l) + X l : MvPolynomial ι A) :=
    fun l => coeffs_in_filtration_add (coeffs_in_filtration_const (hx l)) (coeffs_in_filtration_var hmono hBase4 c l)
  rw [F.as_sum, map_sum]
  refine coeffs_in_filtration_sum _ _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  have hProdMem := coeffs_in_filtration_prod hBase4 hmul b.support (fun i => (C (x i) + X i) ^ b i)
    (fun i => b i * c) fun i _ => coeffs_in_filtration_pow hBase4 hmul (hl i) _
  have hsum : ∑ i ∈ b.support, b i * c ≤ c * k := by
    rw [← Finset.sum_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (hIndexWeightEq b hb)
  exact coeffs_in_filtration_mono hmono (by omega) (coeffs_in_filtration_mul hmul (coeffs_in_filtration_const (hF b)) hProdMem)

end Expansion

private theorem weighted_span_bound_mono5 {p : ℕ} {K S η : Type} [Field K] [CommRing S]
    [Algebra K S] {n : ℕ} {w : η → WittVector p S} (hmono : Monotone (evalSpace p K n w))
    {c c' : ℝ} (h : c ≤ c') {a : WittVector p S} (ha : WittWeightBound p K n w c a) :
    WittWeightBound p K n w c' a :=
  fun j hj => hmono (by gcongr) (ha j hj)

private def wittSpanSubgroup (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S η : Type} [CommRing S]
    [Algebra K S] (n : ℕ) (w : η → WittVector p S) (hmono : Monotone (evalSpace p K n w))
    (hBaseWeight : WittWeightBound p K n w 0 0)
    (hAddRelation : ∀ (c : ℕ) a b, WittWeightBound p K n w c a → WittWeightBound p K n w c b →
      WittWeightBound p K n w c (a + b) ∧ WittWeightBound p K n w c (-a)) (e : ℕ) :
    AddSubgroup (WittVector p S) where
  carrier := {a | WittWeightBound p K n w e a}
  add_mem' ha hb := (hAddRelation e _ _ ha hb).1
  zero_mem' := weighted_span_bound_mono5 hmono (Nat.cast_nonneg e) hBaseWeight
  neg_mem' ha := (hAddRelation e _ _ ha ha).2

private theorem three_mul_quadratic_sum_le_fourth_power (c k : ℕ) : 3 * (c + c * k + k * (c * k)) ≤ (c + k + 2) ^ 4 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · have h3 : 3 ≤ c + k + 2 := by omega
    have hc1 : c ≤ c + k + 2 := by omega
    have hk : (k + 1) ^ 2 ≤ (c + k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 3 * (c + c * k + k * (c * k)) ≤ 3 * c * (k + 1) ^ 2 := by nlinarith [Nat.zero_le (c * k)]
      _ ≤ (c + k + 2) * (c + k + 2) * (c + k + 2) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul h3 hc1) hk
      _ = (c + k + 2) ^ 4 := by ring

end FilteredWittTranslationReduction

open FilteredWittTranslationReduction in
theorem filtered_witt_translation_reduction : FilteredWittTranslationReduction := by
  intro hSpan hinv p _ m c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x w hcard hρ hx hIndexJ
  obtain ⟨hSpanBase, hSpanAux, -, -, hint, hIntOne, hIntAux, -⟩ := hSpan p K (m + 1) η S w
  have hBaseWeight : WittWeightBound p K (m + 1) w 0 0 := by simpa using hint 0
  let Φ := wittSpanSubgroup p K (m + 1) w hSpanBase hBaseWeight hIntOne
  have hmono : Monotone Φ := fun a b hab y hy =>
    weighted_span_bound_mono5 hSpanBase (by exact_mod_cast hab) hy
  have hBase4 : (1 : WittVector p S) ∈ Φ 0 := by
    change WittWeightBound p K (m + 1) w ((0 : ℕ) : ℝ) 1
    simpa using hint 1
  have hmul : ∀ a b (y z : WittVector p S), y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b) :=
    fun a b y z hy hz => hIntAux a b y z hy hz
  have hx' : ∀ l, x l ∈ Φ c := hx
  have hconst : ∀ r : WittVector p K, WittVector.map (algebraMap K S) r ∈ Φ 0 := by
    intro r
    change WittWeightBound p K (m + 1) w ((0 : ℕ) : ℝ) _
    intro j _
    rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
    have := Submodule.smul_mem _ (r.coeff j) hSpanAux
    simpa using this
  let F : ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
    fun i => MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)
  have hFSpan : ∀ i, coeffsInFiltration Φ (c * k) (aeval (fun l => C (x l) + X l) (F i)) := by
    intro i
    refine translated_coeffs_in_filtration x hmono hBase4 hmul hx' (F i) (fun a => ?_) fun b hb => ?_
    · rw [coeff_map]
      exact hconst _
    · exact (le_totalDegree (support_map_subset _ _ hb)).trans (hρ i)
  have hEvalCoeff : ∀ i, evalWittPolynomial p K x (ρ i) = (aeval (fun l => C (x l) + X l) (F i)).coeff 0 := by
    intro i
    rw [translated_coeff_zero_eq_eval, eval_map]
    rfl
  have h0 : ∀ l, (translatedWittCoordinates p ρ x l).coeff 0 = 0 ∧
      coeffsInFiltration Φ (c * k) (translatedWittCoordinates p ρ x l) := by
    rintro (s | i)
    · exact ⟨coeff_zero_X _, coeffs_in_filtration_var hmono hBase4 _ _⟩
    · refine ⟨?_, ?_⟩
      · simp only [translatedWittCoordinates, Sum.elim_inr, coeff_sub, coeff_C, ↓reduceIte]
        rw [hEvalCoeff i, sub_self]
      · simp only [translatedWittCoordinates, Sum.elim_inr]
        refine coeffs_in_filtration_sub (hFSpan i) (coeffs_in_filtration_const ?_)
        rw [hEvalCoeff i]
        exact hFSpan i 0
  let M : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) :=
    Matrix.of fun i j => (translatedWittCoordinates p ρ x i).coeff (Finsupp.single j 1)
  have hM : ∀ i j, M i j ∈ Φ (c * k) := fun i j => (h0 i).2 _
  have hDetEq : M.det = evalWittPolynomial p K x (jacobianDet9 ρ) := by
    have hBlockOneEq : M.toBlocks₁₁ = 1 := by
      ext s s'
      simp [M, translatedWittCoordinates, Matrix.toBlocks₁₁, Matrix.one_apply, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s i
      simp [M, translatedWittCoordinates, Matrix.toBlocks₁₂, coeff_X,
        Finsupp.single_left_inj one_ne_zero]
    have hBlockTwoTwo : M.toBlocks₂₂ =
        (evalWittPolynomial p K x).mapMatrix (Matrix.of fun i j => pderiv (Sum.inr j) (ρ i)) := by
      ext i j
      simp only [M, translatedWittCoordinates, Matrix.toBlocks₂₂, Matrix.of_apply, Sum.elim_inr,
        coeff_sub, coeff_C, RingHom.mapMatrix_apply, Matrix.map_apply]
      have hNonzero : (0 : σ ⊕ ν →₀ ℕ) ≠ Finsupp.single (Sum.inr j) 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      simp only [hNonzero, ↓reduceIte, sub_zero]
      rw [translated_linear_coeff_eq_pderiv, pderiv_map, eval_map]
      rfl
    rw [← Matrix.fromBlocks_toBlocks M, hBlockOneEq, h12, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul, hBlockTwoTwo, ← RingHom.map_det]
    rfl
  obtain ⟨a', ha', hDetVal⟩ := hIndexJ.2
  let B : Matrix (σ ⊕ ν) (σ ⊕ ν) (WittVector p S) := a' • M.adjugate
  have hB : ∀ i j, B i j ∈ Φ (c + c * k + k * (c * k)) := by
    intro i j
    have := hmul _ _ _ _ hDetVal (adjugate_entry_mem_filtration hmono hBase4 hmul M hM i j)
    exact hmono (Nat.add_le_add (Nat.le_add_right c (c * k)) (Nat.mul_le_mul_right _ hcard)) this
  have hBM : B * M = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hDetEq, mul_comm a', ha', one_smul]
  obtain ⟨g, hg⟩ := hinv (WittVector p S) (σ ⊕ ν) Φ (c + c * k + k * (c * k)) T
    (translatedWittCoordinates p ρ x) B hmono hBase4 hmul
    (fun l => ⟨(h0 l).1, fun a => hmono ((Nat.le_add_left _ c).trans (Nat.le_add_right _ _))
      ((h0 l).2 a)⟩) hB hBM
  refine ⟨g, fun l => ⟨(hg l).1, fun a => ?_, (hg l).2.2.1, (hg l).2.2.2⟩⟩
  exact hmono (Nat.mul_le_mul_right _ (three_mul_quadratic_sum_le_fourth_power c k)) ((hg l).2.1 a)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial squareThickening)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

namespace PerturbedWittJetReduction

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem coeff_eq_zero_of_index_le {Γ T : ℕ} {κ S : Type} [CommRing S]
    {P : CoordPolynomial S fun _ : κ => m + 1} (hP : P ∈ highIndexIdeal2 p m Γ T κ S) {I : WittMultiIndex fun _ : κ => m + 1}
    (hI : index p m Γ I ≤ T) : P.coeff I = 0 := by
  by_contra h
  exact absurd (hP I (mem_support_iff.2 h)) (not_lt.2 hI)

omit [Fact p.Prime] in
private theorem witt_index_mono {Γ : ℕ} {κ : Type} {I J : WittMultiIndex fun _ : κ => m + 1} (h : I ≤ J) :
    index p m Γ I ≤ index p m Γ J := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold index; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem slot_degree_mono2 {κ : Type} [DecidableEq κ] {I J : WittMultiIndex fun _ : κ => m + 1} (h : I ≤ J)
    (l : κ) : slotDegree p I l ≤ slotDegree p J l := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold slotDegree; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem coeff_mul_mem_submodule_mul {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (P P' : CoordPolynomial S fun _ : κ => m + 1) (J : WittMultiIndex fun _ : κ => m + 1) (𝔄 𝔅 : Submodule K S)
    (hP : ∀ I ≤ J, P.coeff I ∈ 𝔄) (hP' : ∀ I ≤ J, P'.coeff I ∈ 𝔅) : (P * P').coeff J ∈ 𝔄 * 𝔅 := by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  exact Submodule.mul_mem_mul (hP _ (hq ▸ le_self_add)) (hP' _ (hq ▸ le_add_self))

private theorem eval_coeff_eq_of_coeff_eq {A S ι : Type} [CommRing A] [CommRing S]
    (c : A →+* WittVector p S)
    (x y : CoordinateFamily p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

private theorem ev_eval_witt_polynomial_coeff {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : CoordinateFamily p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((evalWittPolynomial p K (wittVariables p (fun _ : ι => m + 1) K) f).coeff j) =
      (evalWittPolynomial p K x f).coeff j := by
  set φ := AuxiliaryTheory.CoordinateModels.WittPolynomials.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have hMapComp : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (CoordPolynomial K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((evalWittPolynomial p K (AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (evalWittPolynomial p K (AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [ArithmeticCore.UniformSelection.WittPolynomialInputs.evalWittPolynomial, coe_eval₂Hom]
  rw [eval₂_comp_left, hMapComp]
  refine eval_coeff_eq_of_coeff_eq _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables,
    WittVector.coeff_mk]
  split
  · rw [hφ, AuxiliaryTheory.CoordinateModels.WittPolynomials.ev]
    exact MvPolynomial.aeval_X _ _
  · omega

private theorem eval_universal_witt_jet_substitution {K ι ν S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : CoordinateFamily p ι S) (ρ : ν → MvPolynomial ι (WittVector p K)) (M : WittCoordinatePolynomial K (m + 1) ν) :
    ev K (fun _ : ι => m + 1) x
        (ev K (fun _ : ν => m + 1) (fun i => evalWittPolynomial p K (wittVariables p (fun _ : ι => m + 1) K) (ρ i)) M) =
      ev K (fun _ : ν => m + 1) (fun i => evalWittPolynomial p K x (ρ i)) M := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  exact ev_eval_witt_polynomial_coeff x (ρ v.1.1) (Nat.lt_succ_iff.mp v.2)

end PerturbedWittJetReduction

open PerturbedWittJetReduction in
theorem perturbed_witt_jet_reduction : PerturbedEquationReduction → ShiftedCoeffFilteredSpanBound →
    PerturbedEvaluationReduction → JacobianInverseBoundReduction → PerturbedWittJetReduction := by
  intro hRemainderWeights hSat hPD hJI hSL hSub p _ m Γ t c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I hΓ hk hT hρ
      hQ hEvalZero hx hu hg
    hI hSlotDegreeEq
  obtain ⟨E, hE, hmem⟩ := hEvalZero
  set z := perturbedWittFamily p m x g with hz
  set U := (evalWittPolynomial p K z (jacobianDet9 ρ)).coeff 0 ^ (E * p ^ m) with hU
  obtain ⟨V, hV, hVU⟩ := hJI hSL hSub p m Γ c k T E K S σ ν η ρ x g w hΓ hk hT hE hρ hx hu hg
  have hN : shiftedWittJetSubstitution p m x g Q = ev K _ z Q := rfl
  set 𝔐 := positiveFilteredSpan p K (m + 1) k (fun i : ν => evalWittPolynomial p K x (ρ i)) *
    evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) with hSupLe2
  let W' : Submodule K (CoordPolynomial S fun _ : σ ⊕ ν => m + 1) :=
    { carrier := {P | ∀ J, index p m Γ J ≤ T → ∑ i, slotDegree p J (Sum.inr i) + p ^ m ≤ t * p ^ m →
        P.coeff J ∈ 𝔐}
      add_mem' := fun ha hb J h1 h2 => by
        rw [AddMonoidAlgebra.coeff_add]; exact 𝔐.add_mem (ha J h1 h2) (hb J h1 h2)
      zero_mem' := fun J _ _ => by rw [AddMonoidAlgebra.coeff_zero]; exact 𝔐.zero_mem
      smul_mem' := fun a P hP J h1 h2 => by
        rw [MvPolynomial.coeff_smul]; exact 𝔐.smul_mem a (hP J h1 h2) }
  have hMemW : ∀ P ∈ highIndexIdeal2 p m Γ T (σ ⊕ ν) S, P ∈ W' := fun P hP J h1 _ => by
    rw [coeff_eq_zero_of_index_le hP h1]; exact 𝔐.zero_mem
  obtain ⟨-, -, hFilt, -⟩ := hSL p K (m + 1) η S w
  have hFiltMul : evalSpace p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ) *
      evalSpace p K (m + 1) w ((c + k + 2) ^ 5 : ℕ) ≤
          evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) := by
    have : (((c + k + 2) ^ 6 : ℕ) : ℝ) =
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) + (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    exact Submodule.mul_le.2 fun a ha b hb => hFilt _ _ a b ha hb
  have hBase4 : positiveFilteredSpan p K (m + 1) k (fun i : ν => evalWittPolynomial p K x (ρ i)) ≤
      positiveFilteredSpan p K (m + 1) k (fun i : ν => evalWittPolynomial p K x (ρ i)) * ⊤ := by
    intro a ha; simpa using Submodule.mul_mem_mul ha (Submodule.mem_top (x := (1 : S)))
  have hWeightMem : ∀ M ∈ weightAtLeast p (fun _ : ν => m + 1) K 1 (t : ℝ) ⊓ weightAtMost p (fun _ : ν => m + 1) K 1 k,
      ∀ B ∈ weightAtMost p (fun _ : σ ⊕ ν => m + 1) K 1 k,
      V * ev K _ z (ev K (fun _ : ν => m + 1)
        (fun i => evalWittPolynomial p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) M * B) ∈ W' := by
    intro M hM B hB
    rw [map_mul, eval_universal_witt_jet_substitution]
    set A := ev K _ (fun i => WittVector.map C (evalWittPolynomial p K x (ρ i)) +
      wittVariables p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M
    have hH := hRemainderWeights hSub p m Γ c k T K S σ ν η ρ x g w M hΓ hg
    have hsplit : V * (ev K _ (fun i => evalWittPolynomial p K z (ρ i)) M * ev K _ z B) =
        A * (V * ev K _ z B) +
          (ev K _ (fun i => evalWittPolynomial p K z (ρ i)) M - A) * (V * ev K _ z B) := by ring
    rw [hsplit]
    refine W'.add_mem ?_ (hMemW _ (Ideal.mul_mem_right _ _ hH))
    intro J hIndexJ hJt
    have h1 := coeff_mul_mem_submodule_mul (m := m) A (V * ev K _ z B) J
      (positiveFilteredSpan p K (m + 1) k (fun i : ν => evalWittPolynomial p K x (ρ i)))
      (evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ))
      (fun I' hI' => hSat p m t k K S σ ν _ M I' hM
        (le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => slot_degree_mono2 hI' _) _) hJt))
      (fun I' hI' => hFiltMul (coeff_mul_mem_submodule_mul (m := m) V (ev K _ z B) I' _ _
        (fun I'' hSub22 => hV I'' ((witt_index_mono hSub22).trans ((witt_index_mono hI').trans hIndexJ)))
        (fun I'' hSub22 => hPD hSL hSub p m Γ c k T K S σ ν η ρ x g w B I'' hΓ hk hT hx hg hB
          ((witt_index_mono hSub22).trans ((witt_index_mono hI').trans hIndexJ)))))
    exact h1
  have hFiltMem : ∀ P ∈ squareThickening p K (m + 1) (t : ℝ) k
      (fun i => evalWittPolynomial p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * weightAtMost p _ K 1 k,
      V * ev K _ z P ∈ W' := by
    intro P hP
    refine Submodule.mul_induction_on hP (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨M, hM, rfl⟩ := ha
      exact hWeightMem M hM b hb
    · rw [map_add, mul_add]; exact W'.add_mem ha hb
  have hEvCoeff : ev K _ z ((evalWittPolynomial p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (jacobianDet9 ρ)).coeff 0) =
      (evalWittPolynomial p K z (jacobianDet9 ρ)).coeff 0 := ev_eval_witt_polynomial_coeff z _ (Nat.zero_le _)
  have hfin : V * U * shiftedWittJetSubstitution p m x g Q ∈ W' := by
    have := hFiltMem _ hmem
    rwa [map_mul, map_pow, hEvCoeff, ← hU, ← hN, ← mul_assoc] at this
  have hVUMem : (V * U - 1) * shiftedWittJetSubstitution p m x g Q ∈ W' :=
    hMemW _ (Ideal.mul_mem_right _ _ hVU)
  have := W'.sub_mem hfin hVUMem
  rw [show V * U * shiftedWittJetSubstitution p m x g Q - (V * U - 1) * shiftedWittJetSubstitution p m x g Q =
    shiftedWittJetSubstitution p m x g Q by ring] at this
  exact this I hI hSlotDegreeEq

end ArithmeticCore.FixedDegree2

end
