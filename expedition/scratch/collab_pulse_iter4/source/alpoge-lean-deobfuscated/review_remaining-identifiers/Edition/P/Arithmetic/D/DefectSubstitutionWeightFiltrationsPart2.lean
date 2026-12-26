/- Reading edition
Defines a Witt family substituting polynomials minus fresh variables, and proves its
coordinates and evaluations lie in suitable negative-weight and vanishing filtrations,
culminating in a substitution statement.
-/

import P.Arithmetic.S.StageProductMembershipCriteriaPart2
import P.CoordinateModels.W.WittDegreeBoundsUnderPolynomialEvaluation

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace DefectSubstitution

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem indexWeight_add4 (ω₁ ω₂ : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p (fun l => ω₁ l + ω₂ l) a = indexWeight p ω₁ a + indexWeight p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [multiIndexWeight_add, multiIndexWeight_add, multiIndexWeight_add, ha, hb]; ring
  | single v c => simp only [indexWeight, Finsupp.weight_single, nsmul_eq_mul]; ring

theorem indexWeight_indicator_eq [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : WittMultiIndex dep) :
    indexWeight p (indicatorWeight2 T) a = (Finsupp.weight (scaledCoordWeight p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := scaled_weight_eq_index_weight_mul (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp

theorem monotone_eval_image {S : Type} [CommRing S] [Algebra K S] (Φ : WittAuxiliary.Filtration2 S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : CoordIndex dep → ℤ) (z : CoordinateFamily p ι S)
    (hz : ∀ v : CoordIndex dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : WittMultiIndex dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WittAuxiliary.Filtration2.aeval_mem_of_homogeneous Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem mem_neg_weight_filtration_zero {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WittAuxiliary.weightFiltration2 K fun v => -(w v : ℤ)).F 0 := WittAuxiliary.mem_weightFiltration_iff.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp [smul_eq_mul]; positivity
end gen

section powerScale
variable {σ : Type}
theorem weight_neg_nat_cast (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WittAuxiliary.weight_nat_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
theorem weight_int_mul_nat_cast2 (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WittAuxiliary.weight_nat_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end powerScale

section ruleSystem
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

def constDepth2 (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n

variable {p} in
theorem coordinate_depth_le_n (hn : 0 < n) (l : AuxiliaryBounds ι κ φ s) : coordinateDepth ι κ φ n s l ≤ n := by
  unfold coordinateDepth; split <;> omega

variable (φ s) in
def defectWittFamily (ρ : κ → MvPolynomial ι ℤ) : CoordinateFamily p (Bool × κ) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) := fun quarterMin =>
  if quarterMin.1 then aeval (fun m => wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inl m)) (ρ quarterMin.2) -
      wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl quarterMin.2))
  else wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl quarterMin.2))

theorem witt_variables_has_witt_degree_bound3 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p dep (PrimeCoordinates.PrimeFieldClosure p) n Finset.univ) 1 m (wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) l) := by
  have h := genericWitt_degreeBound (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h

theorem defectWitt_weight_degree_bound {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (quarterMin : Bool × κ) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) n Finset.univ) (k : ℤ) m (defectWittFamily φ s p ρ quarterMin) := by
  have hm : Monotone (weightFiltration p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) n Finset.univ).F := WittAuxiliary.weightFiltration_monotone _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (witt_variables_has_witt_degree_bound3 (τ := AuxiliaryBounds ι κ φ s) (dep := coordinateDepth ι κ φ n s) p (.inr (.inl quarterMin.2)) rfl m).mono hm hk'
  unfold defectWittFamily
  split_ifs
  · have hr := FiltrationTransfer.hasWittDegreeBound_aeval hm zero_le_one
      (fun l => witt_variables_has_witt_degree_bound3 (τ := AuxiliaryBounds ι κ φ s) (dep := coordinateDepth ι κ φ n s) p (.inl l) rfl m) (hρ quarterMin.2)
    rw [sub_eq_add_neg]
    exact (hr.of_eq2 (by ring)).add hy.neg2
  · exact hy
end ruleSystem

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ) in
def falseTags : Finset (Bool × κ) := Finset.univ.filter fun quarterMin => quarterMin.1 = false
variable (κ) in
def updatedFamily2 : Finset (Bool × κ) := Finset.univ.filter fun quarterMin => quarterMin.1 = true

theorem witt_variables_coeff_of_lt4 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) l).coeff j = X (⟨(l, j), hj⟩ : CoordIndex dep) := by
  simp only [wittVariables, WittVector.coeff_mk]; exact dif_pos hj

theorem witt_variables_coeff_of_not_lt {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) l).coeff j = 0 := by
  simp only [wittVariables, WittVector.coeff_mk]; exact dif_neg hj

theorem witt_variables_neg_weight_degree_bound3 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) fun v : CoordIndex dep => -(scaledCoordWeight p n Finset.univ v : ℤ)) (-1) m
      (wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [witt_variables_coeff_of_lt4 p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(scaledCoordWeight p n Finset.univ (⟨(l, j), hj⟩ : CoordIndex dep) : ℤ) := by
      simp [scaledCoordWeight, hl]
    rw [hw]; exact WittAuxiliary.X_mem_weightFiltration _ _

  · rw [witt_variables_coeff_of_not_lt p l hj]; exact zero_mem _

theorem defectWitt_coeff_mem_negWeight (ρ : κ → MvPolynomial ι ℤ) (v : CoordIndex (constDepth2 κ n)) :
    (defectWittFamily φ s p ρ v.1.1).coeff v.1.2 ∈
      (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) fun w : CoordIndex (coordinateDepth ι κ φ n s) =>
        -(scaledCoordWeight p n (baseConstraintSlots (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F (-(scaledCoordWeight p n (falseTags κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < coordinateDepth ι κ φ n s (.inr (.inl c)) := hj
    have hc : (defectWittFamily φ s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : CoordIndex (coordinateDepth ι κ φ n s)) :=
      witt_variables_coeff_of_lt4 p (dep := coordinateDepth ι κ φ n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ falseTags κ := by simp [falseTags]
    have h2 : (.inr (.inl c) : AuxiliaryBounds ι κ φ s) ∈ baseConstraintSlots (ι := ι) (φ := φ) (s := s) κ := by simp [baseConstraintSlots]
    have hw : (scaledCoordWeight p n (falseTags κ) (⟨((false, c), j), hj⟩ : CoordIndex (constDepth2 κ n)) : ℤ) =
        scaledCoordWeight p n (baseConstraintSlots (ι := ι) (φ := φ) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : CoordIndex (coordinateDepth ι κ φ n s)) := by
      simp only [scaledCoordWeight]; rw [if_pos h1, if_pos h2]; rfl
    rw [hc, hw]; exact WittAuxiliary.X_mem_weightFiltration _ _
  · have hw : (scaledCoordWeight p n (falseTags κ) (⟨((true, c), j), hj⟩ : CoordIndex (constDepth2 κ n)) : ℤ) = 0 := by simp [scaledCoordWeight, falseTags]
    rw [hw]; exact mem_neg_weight_filtration_zero _ _

theorem vanishing_filtration_monotone {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : CoordinateFamily p τ (PrimeCoordinates.PrimeFieldClosure p)) : Monotone (vanishingFiltration dep (PrimeCoordinates.PrimeFieldClosure p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WittAuxiliary.weightFiltration_monotone _ h (AddSubgroup.mem_comap.1 hP))

theorem mem_vanishing_filtration_zero {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : CoordinateFamily p τ (PrimeCoordinates.PrimeFieldClosure p)) (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) : P ∈ (vanishingFiltration dep (PrimeCoordinates.PrimeFieldClosure p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (mem_neg_weight_filtration_zero _ _)

variable {p} in
theorem defectWitt_coeff_mem_vanishing (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (vertexInputBound ι n s k + 1)) (v : CoordIndex (constDepth2 κ n)) :
    (defectWittFamily φ s p ρ v.1.1).coeff v.1.2 ∈
      (vanishingFiltration (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) n (stageSlots2 (ι := ι) (φ := φ) κ i)
        (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(scaledCoordWeight p n (updatedFamily2 κ) v : ℤ)) := by
  set y := integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) with hy
  have hLift := vanishing_filtration_monotone p (n := n) (dep := coordinateDepth ι κ φ n s) (stageSlots2 (ι := ι) (φ := φ) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (scaledCoordWeight p n (updatedFamily2 κ) (⟨((false, c), j), hj⟩ : CoordIndex (constDepth2 κ n)) : ℤ) = 0 := by simp [scaledCoordWeight, updatedFamily2]
    rw [hw]; exact mem_vanishing_filtration_zero p _ _ _
  · have hU : ∀ l : AuxiliaryBounds ι κ φ s, l ∈ stageSlots2 (ι := ι) (φ := φ) κ i → coordinateDepth ι κ φ n s l = n →
        WittAuxiliary.HasWittDegreeBound (vanishingFiltration (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) n (stageSlots2 (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
          (wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) l -
            CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) y l) := fun l hl hd => by
      have h := sub_const_vanishing_degree_bound (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := coordinateDepth ι κ φ n s) (n := n)
        (stageSlots2 (ι := ι) (φ := φ) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have hMapEq : ∀ l, CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) y l =
        ((vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) : WittVector p _) := fun l => by
      simp [CoordinateFamily.map, hy, integerWittPoint]
    have h3 : aeval (fun m => CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) y (.inl m)) (ρ c) =
        CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) y (.inr (.inl c)) := by
      have e1 : (fun m => CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) y (.inl m)) =
          integerWittPoint p _ (fun m => vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m)) :=
        funext fun m => hMapEq (.inl m)
      rw [e1, FiltrationTransfer.aeval_integerWittPoint, hMapEq]
      rfl
    have hsub := FiltrationTransfer.degreeBound_aeval_sub hLift (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) y (.inl m))
      (u := fun m => wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inl m))
      (fun m => by rw [hMapEq]; exact FiltrationTransfer.degreeBound_intCast _)
      (fun m => hU (.inl m) (by simp [stageSlots2]) rfl) (ρ c)
    have hE : WittAuxiliary.HasWittDegreeBound (vanishingFiltration (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) n (stageSlots2 (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
        (defectWittFamily φ s p ρ (true, c)) := by
      have e : defectWittFamily φ s p ρ (true, c) =
          (aeval (fun m => wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inl m)) (ρ c) -
            aeval (fun m => CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) y (.inl m)) (ρ c)) +
          -(wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl c)) -
            CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s)) y (.inr (.inl c))) := by
        show aeval (fun m => wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inl m)) (ρ c) -
          wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [stageSlots2]) rfl).neg2
    have hw : (-(scaledCoordWeight p n (updatedFamily2 κ) (⟨((true, c), j), hj⟩ : CoordIndex (constDepth2 κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [scaledCoordWeight, updatedFamily2, constDepth2]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split

section PadicLifting
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ n) in
def sumWittVariables3 : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth2 κ n)) := fun c =>
  wittVariables p (constDepth2 κ n) (PrimeCoordinates.PrimeFieldClosure p) (false, c) + wittVariables p (constDepth2 κ n) (PrimeCoordinates.PrimeFieldClosure p) (true, c)

theorem halfSupport_monomial_weight_eq (B : WittMultiIndex (fun _ : κ => n)) (a : WittMultiIndex (constDepth2 κ n))
    (ha : a ∈ (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (sumWittVariables3 κ n p) (monomial B 1)).support) :
    Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : CoordIndex (constDepth2 κ n) → ℤ) (c : PrimeCoordinates.PrimeFieldClosure p),
      algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth2 κ n)) c ∈ (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ c
  apply le_antisymm
  · have hV : ∀ c m, WittAuxiliary.HasWittDegreeBound (weightFiltration p (constDepth2 κ n) (PrimeCoordinates.PrimeFieldClosure p) n Finset.univ) 1 m (sumWittVariables3 κ n p c) :=
      fun c m => (witt_variables_has_witt_degree_bound3 p (τ := Bool × κ) (dep := constDepth2 κ n) (false, c) rfl m).add
        (witt_variables_has_witt_degree_bound3 p (τ := Bool × κ) (dep := constDepth2 κ n) (true, c) rfl m)
    have h := monotone_eval_image (weightFiltration p (constDepth2 κ n) (PrimeCoordinates.PrimeFieldClosure p) n Finset.univ) (hK _)
      (fun v : CoordIndex (fun _ : κ => n) => (scaledCoordWeight p n Finset.univ v : ℤ)) (sumWittVariables3 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (scaledCoordWeight p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [scaledCoordWeight]
        rw [e]; exact h1) B
    have h2 := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
    rw [WittAuxiliary.weight_nat_cast, WittAuxiliary.weight_nat_cast] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) fun v : CoordIndex (constDepth2 κ n) => -(scaledCoordWeight p n Finset.univ v : ℤ))
        (-1) m (sumWittVariables3 κ n p c) :=
      fun c m => (witt_variables_neg_weight_degree_bound3 p (τ := Bool × κ) (dep := constDepth2 κ n) (false, c) rfl m).add
        (witt_variables_neg_weight_degree_bound3 p (τ := Bool × κ) (dep := constDepth2 κ n) (true, c) rfl m)
    have h := monotone_eval_image (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) fun v : CoordIndex (constDepth2 κ n) => -(scaledCoordWeight p n Finset.univ v : ℤ)) (hK _)
      (fun v : CoordIndex (fun _ : κ => n) => -(scaledCoordWeight p n Finset.univ v : ℤ)) (sumWittVariables3 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(scaledCoordWeight p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [scaledCoordWeight]
        rw [e]; exact h1) B
    have h2 := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
    rw [weight_neg_nat_cast, weight_neg_nat_cast] at h2
    exact_mod_cast neg_le_neg_iff.1 h2

theorem ev_defect_halfSupport_eq_copy (ρ : κ → MvPolynomial ι ℤ) (B : WittMultiIndex (fun _ : κ => n)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (constDepth2 κ n) (defectWittFamily φ s p ρ) (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (sumWittVariables3 κ n p) (monomial B 1)) =
      copyIndex (κ := κ) (φ := φ) (s := s) p n (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n)
        (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth2 κ n) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s) :=
    (ev (PrimeCoordinates.PrimeFieldClosure p) (constDepth2 κ n) (defectWittFamily (n := n) φ s p ρ) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constDepth2 κ n) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s))
  let ε : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s) :=
    (copyIndex (ι := ι) (κ := κ) (φ := φ) (s := s) p n : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (wittVariables p (constDepth2 κ n) (PrimeCoordinates.PrimeFieldClosure p) (b, c))) =
      WittVector.truncate n (defectWittFamily φ s p ρ (b, c)) := fun b =>
    truncate_map_ev_genericWitt (K := PrimeCoordinates.PrimeFieldClosure p) (dep := constDepth2 κ n) (defectWittFamily (n := n) φ s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) m) =
      wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [witt_variables_coeff_of_lt4 p (dep := fun _ : ι => n) m hjm,
        witt_variables_coeff_of_lt4 p (dep := coordinateDepth ι κ φ n s) (.inl m) (show j < coordinateDepth ι κ φ n s (.inl m) from hjm)]
      show rename (includeWittCoord (κ := κ) (φ := φ) (s := s) n)
        (X (⟨(m, j), hjm⟩ : CoordIndex (fun _ : ι => n)) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [witt_variables_coeff_of_not_lt p (dep := fun _ : ι => n) m hjm,
        witt_variables_coeff_of_not_lt p (dep := coordinateDepth ι κ φ n s) (.inl m) (show ¬ j < coordinateDepth ι κ φ n s (.inl m) from hjm), map_zero]
  have hTruncEq : WittVector.truncate n (WittVector.map σ (sumWittVariables3 κ n p c)) =
      WittVector.truncate n (WittVector.map ε (aeval (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c))) := by
    rw [FiltrationTransfer.map_aeval_int, funext hε, sumWittVariables3, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl c)) +
      (aeval (fun m => wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inl m)) (ρ c) -
        wittVariables p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) hTruncEq
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end PadicLifting

section mono
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

theorem ev_defectWitt_monomial_weight_bound (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : WittMultiIndex (constDepth2 κ n)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (constDepth2 κ n) (defectWittFamily (n := n) φ s p ρ) (monomial a 1) ∈
      weightAtMost p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) 1 (k * indexWeight p (indicatorWeight2 (Finset.univ : Finset (Bool × κ))) a) := by
  have h := monotone_eval_image (K := PrimeCoordinates.PrimeFieldClosure p) (dep := constDepth2 κ n) (weightFiltration p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ c)
    (fun v : CoordIndex (constDepth2 κ n) => (k : ℤ) * (scaledCoordWeight p n Finset.univ v : ℤ)) (defectWittFamily (n := n) φ s p ρ) (fun v => by
      have h1 := (defectWitt_weight_degree_bound (φ := φ) (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (scaledCoordWeight p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [scaledCoordWeight, constDepth2]
      rw [e]; exact h1) a
  rw [weight_int_mul_nat_cast2] at h
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  have h2 := WittAuxiliary.mem_weightFiltration_iff.1 h b hb
  rw [WittAuxiliary.weight_nat_cast] at h2
  have h3 : (Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset (AuxiliaryBounds ι κ φ s))) b : ℝ) ≤
      k * (Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : indexWeight p (1 : AuxiliaryBounds ι κ φ s → ℝ) b = indexWeight p (indicatorWeight2 (Finset.univ : Finset (AuxiliaryBounds ι κ φ s))) b := by
    congr 1; funext l; simp [indicatorWeight2]
  rw [e1, indexWeight_indicator_eq (p := p) (dep := coordinateDepth ι κ φ n s) (n := n) (coordinate_depth_le_n hn) Finset.univ b, indexWeight_indicator_eq (p := p) (dep := constDepth2 κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset (AuxiliaryBounds ι κ φ s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset (AuxiliaryBounds ι κ φ s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ k * (Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

theorem ev_defectWitt_monomial_mem_filtration (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ) (a : WittMultiIndex (constDepth2 κ n)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (constDepth2 κ n) (defectWittFamily (n := n) φ s p ρ) (monomial a 1) ∈
      weightAtLeast p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (indicatorWeight2 (baseConstraintSlots (ι := ι) (φ := φ) (s := s) κ)) (indexWeight p (indicatorWeight2 (falseTags κ)) a) := by
  have h := monotone_eval_image (K := PrimeCoordinates.PrimeFieldClosure p) (dep := constDepth2 κ n) (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) fun w : CoordIndex (coordinateDepth ι κ φ n s) =>
      -(scaledCoordWeight p n (baseConstraintSlots (ι := ι) (φ := φ) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ c)
    (fun v : CoordIndex (constDepth2 κ n) => -(scaledCoordWeight p n (falseTags κ) v : ℤ)) (defectWittFamily (n := n) φ s p ρ) (defectWitt_coeff_mem_negWeight p ρ) a
  rw [weight_neg_nat_cast] at h
  refine mem_weightedDegGeOne.2 fun b hb => ?_
  have h2 := WittAuxiliary.mem_weightFiltration_iff.1 h b hb
  rw [weight_neg_nat_cast] at h2
  have h3 : (Finsupp.weight (scaledCoordWeight p n (falseTags κ)) a : ℝ) ≤
      (Finsupp.weight (scaledCoordWeight p n (baseConstraintSlots (ι := ι) (φ := φ) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [indexWeight_indicator_eq (p := p) (dep := coordinateDepth ι κ φ n s) (n := n) (coordinate_depth_le_n hn) _ b, indexWeight_indicator_eq (p := p) (dep := constDepth2 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (scaledCoordWeight p n (falseTags κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (scaledCoordWeight p n (falseTags κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring

variable {p} in
theorem translate_ev_defectWitt_mem (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (vertexInputBound ι n s k + 1)) (a : WittMultiIndex (constDepth2 κ n)) :
    translateWitt (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (ev (PrimeCoordinates.PrimeFieldClosure p) (constDepth2 κ n) (defectWittFamily (n := n) φ s p ρ) (monomial a 1)) ∈
      weightAtLeast p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (indicatorWeight2 (stageSlots2 (ι := ι) (φ := φ) κ i)) (indexWeight p (indicatorWeight2 (updatedFamily2 κ)) a) := by
  have h := monotone_eval_image (K := PrimeCoordinates.PrimeFieldClosure p) (dep := constDepth2 κ n) (vanishingFiltration (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) n (stageSlots2 (ι := ι) (φ := φ) κ i)
      (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))))
    (fun c => mem_vanishing_filtration_zero p _ _ _) (fun v : CoordIndex (constDepth2 κ n) => -(scaledCoordWeight p n (updatedFamily2 κ) v : ℤ)) (defectWittFamily (n := n) φ s p ρ)
    (defectWitt_coeff_mem_vanishing hn z ρ u i g) a
  rw [weight_neg_nat_cast] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine mem_weightedDegGeOne.2 fun b hb => ?_
  have h2 := WittAuxiliary.mem_weightFiltration_iff.1 h' b hb
  rw [weight_neg_nat_cast] at h2
  have h3 : (Finsupp.weight (scaledCoordWeight p n (updatedFamily2 κ)) a : ℝ) ≤
      (Finsupp.weight (scaledCoordWeight p n (stageSlots2 (ι := ι) (φ := φ) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [indexWeight_indicator_eq (p := p) (dep := coordinateDepth ι κ φ n s) (n := n) (coordinate_depth_le_n hn) _ b, indexWeight_indicator_eq (p := p) (dep := constDepth2 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (scaledCoordWeight p n (updatedFamily2 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (scaledCoordWeight p n (updatedFamily2 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono

section main
open AuxiliaryTheory.CoordinateModels (LatticeExpression)

theorem mem_expression_submodule_join_expressions {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → ℤ) (x₀ : LatticeExpression (Constraint τ V)) (l : List (LatticeExpression (Constraint τ V)))
    {q : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N} (h₀ : q ∈ expressionSubmodule p dep N y x₀) (h : ∀ x ∈ l, q ∈ expressionSubmodule p dep N y x) :
    q ∈ expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ expressionSubmodule p dep N y x ⊓ expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')⟩

theorem map_mul_eq_sum_filter_not_add_sum_filter2 {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S] (σ : MvPolynomial τ K →ₐ[K] S)
    (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop) [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (G.coeff a) = G.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
end main

end DefectSubstitution

open DefectSubstitution in
theorem substitution_statement_holds : RelationMonomialMembership := by
  intro param ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ _ _ hcong i B A hBASpec hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (AuxiliaryBounds ι κ φ s)) l, 0 ≤ indicatorWeight2 T l := fun T l => by unfold indicatorWeight2; split_ifs <;> norm_num
  have hCongr : ∀ v l, vertexInput (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ coordinateDepth ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (coordinate_depth_le_n hn l))
  rw [← ev_defect_halfSupport_eq_copy p ρ B, map_mul_eq_sum_filter_not_add_sum_filter2 _ _ A (fun a => errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseTags κ)) a)]
  set G := ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (sumWittVariables3 κ n p) (monomial B 1) with hG
  set σ := ev (PrimeCoordinates.PrimeFieldClosure p) (constDepth2 κ n) (defectWittFamily (n := n) φ s p ρ) with hσ
  have hIndexWeightEq : ∀ a ∈ G.support, indexWeight p (indicatorWeight2 (Finset.univ : Finset (Bool × κ))) a = indexWeight p 1 B := fun a ha => by
    have e1 : indexWeight p (1 : κ → ℝ) B = indexWeight p (indicatorWeight2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [indicatorWeight2]
    rw [e1, indexWeight_indicator_eq (p := p) (dep := constDepth2 κ n) (n := n) (fun _ => le_rfl) _ a,
      indexWeight_indicator_eq (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, halfSupport_monomial_weight_eq p B a ha]
  have hSubset : ∀ S : Finset (WittMultiIndex (constDepth2 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ truncatedSpace p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := ev_defectWitt_monomial_weight_bound (φ := φ) (s := s) p hn hk ρ hρ a
      rw [hIndexWeightEq a (hS ha)] at h1
      have h2 := mul_mem_weightAtMost (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_weight_lt_iff.2 fun b hb => (mem_weightAtMost_iff.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseTags κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      translatedWeightAbove (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (y' (.inl ())))
        (indicatorWeight2 (baseConstraintSlots (ι := ι) (φ := φ) (s := s) κ)) (errorThreshold2 k s * N) := by
    refine param p (coordinateDepth ι κ φ n s) (vertexInput (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (errorThreshold2 k s * N)
      (fun l _ => hCongr _ l) subset_rfl ?_
    have h0 : integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (vertexInput (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [integerWittPoint, vertexInput]
    rw [h0, vanishing_space_zero]
    refine Submodule.sum_mem _ fun a ha => ?_
    have haAux6 := (Finset.mem_filter.1 ha).2
    have h1 := ev_defectWitt_monomial_mem_filtration (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weightAbove p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
        (indicatorWeight2 (baseConstraintSlots (ι := ι) (φ := φ) (s := s) κ)) (errorThreshold2 k s * N) :=
      mem_weight_gt_iff.2 fun b hb => haAux6.trans_le (mem_weightedDegGeOne.1 h1 b hb)
    have h3 := mul_mem_weight_gt_of_gt_ge h2 (mem_weightedDegGeOne.2 fun b _ => indexWeight_nonneg (hω _) b : A ∈ weightAtLeast p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hSumEq : ∀ g : ι → Fin (vertexInputBound ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseTags κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        translatedWeightAbove (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (y' (.inr (.inr (i, g)))))
          (indicatorWeight2 (stageSlots2 (ι := ι) (φ := φ) κ i)) (2 * errorThreshold2 k s * N) := by
    intro g
    refine param p (coordinateDepth ι κ φ n s) (vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * errorThreshold2 k s * N) (fun l _ => hCongr _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨hMemSupport, haAux6⟩ := Finset.mem_filter.1 ha
    have hsplit : indexWeight p (indicatorWeight2 (Finset.univ : Finset (Bool × κ))) a =
        indexWeight p (indicatorWeight2 (falseTags κ)) a + indexWeight p (indicatorWeight2 (updatedFamily2 κ)) a := by
      rw [← indexWeight_add4]; congr 1; funext quarterMin
      rcases quarterMin with ⟨b, c⟩; cases b <;> simp [indicatorWeight2, falseTags, updatedFamily2]
    have hE : 2 * errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (updatedFamily2 κ)) a := by
      have := hIndexWeightEq a hMemSupport; push_neg at haAux6; linarith
    have h1 := translate_ev_defectWitt_mem (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ translatedWeightAbove (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p)
        (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (vertexInput (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (indicatorWeight2 (stageSlots2 (ι := ι) (φ := φ) κ i)) (2 * errorThreshold2 k s * N) :=
      Submodule.mem_comap.2 (mem_weight_gt_iff.2 fun b hb => hE.trans_le (mem_weightedDegGeOne.1 h1 b hb))
    have h3 := mul_mem_vanishing_space (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold supportBelow
  refine ⟨add_mem (hSubset _ (Finset.filter_subset _ _)) (hSubset _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ expressionSubmodule p (coordinateDepth ι κ φ n s) N y' (stageTupleConstraintJoin κ n i) ⊔ expressionSubmodule p (coordinateDepth ι κ φ n s) N y' (baseConstraint κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hSubset _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hSubset _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold stageTupleConstraintJoin
  refine mem_expression_submodule_join_expressions p _ N y' _ _ (hSumEq _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hSumEq g

end ArithmeticCore.ConstantTuple2
