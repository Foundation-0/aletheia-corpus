/- Reading edition
Splits Witt polynomial substitutions into paired coordinates and combines weight and
translated vanishing estimates to establish membership for substituted monomials.
-/

import P.NumberFields.N.NullMembershipReductionStatementsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression)

namespace CopiedRelationMonomialEstimate

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem index_weight_add4 (ω₁ ω₂ : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p (fun l => ω₁ l + ω₂ l) a = indexWeight p ω₁ a + indexWeight p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [multiIndexWeight_add, multiIndexWeight_add, multiIndexWeight_add, ha, hb]; ring
  | single v c => simp only [indexWeight, Finsupp.weight_single, nsmul_eq_mul]; ring

theorem index_weight_indicator_eq_scaled_weight [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : WittMultiIndex dep) :
    indexWeight p (indicatorWeight2 T) a = (Finsupp.weight (scaledCoordWeight p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := scaled_weight_eq_index_weight_mul (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp

omit [Fact p.Prime] in
theorem ev_monomial_mem_filtration_weight {S : Type} [CommRing S] [Algebra K S] (Φ : WittAuxiliary.Filtration2 S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : CoordIndex dep → ℤ) (z : CoordinateFamily p ι S)
    (hz : ∀ v : CoordIndex dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : WittMultiIndex dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WittAuxiliary.Filtration2.aeval_mem_of_homogeneous Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem mem_neg_weight_filtration_zero {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WittAuxiliary.weightFiltration2 K fun v => -(w v : ℤ)).F 0 := WittAuxiliary.mem_weightFiltration_iff.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp; positivity
end gen

section weights
variable {σ : Type}

theorem weight_neg_nat_cast2 (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WittAuxiliary.weight_nat_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

theorem weight_int_mul_nat_cast (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WittAuxiliary.weight_nat_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end weights

section subst
variable {p : ℕ} [Fact p.Prime] {S R σ : Type} [CommRing S] [CommRing R] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ}

theorem has_witt_degree_bound_eval2 (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, WittAuxiliary.HasWittDegreeBound Φ 0 m (f a))
    {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WittAuxiliary.HasWittDegreeBound Φ γ m (u i))
    {P : MvPolynomial σ R} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) : WittAuxiliary.HasWittDegreeBound Φ (e₀ * γ) m (eval₂ f u P) := by
  rw [eval₂_eq]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
  have hProdDegBound : ∀ t : Finset σ, WittAuxiliary.HasWittDegreeBound Φ (((∑ i ∈ t, a i : ℕ) : ℤ) * γ) m (∏ i ∈ t, u i ^ a i) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using WittAuxiliary.HasWittDegreeBound.one2
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eq2 (by push_cast; ring)
  refine ((hf _).mul (hProdDegBound a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem has_witt_degree_bound_eval_sub_eval2 (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, WittAuxiliary.HasWittDegreeBound Φ 0 m (f a))
    {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, WittAuxiliary.HasWittDegreeBound Φ 0 m (c i))
    (hu : ∀ i, WittAuxiliary.HasWittDegreeBound Φ γ m (u i - c i)) (P : MvPolynomial σ R) :
    WittAuxiliary.HasWittDegreeBound Φ γ m (eval₂ f u P - eval₂ f c P) := by
  have hu0 : ∀ i, WittAuxiliary.HasWittDegreeBound Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using WittAuxiliary.HasWittDegreeBound.zero_wittVector
  | add P Q hP hQ =>
    have e : eval₂ f u (P + Q) - eval₂ f c (P + Q) = (eval₂ f u P - eval₂ f c P) + (eval₂ f u Q - eval₂ f c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ f u (P * X i) - eval₂ f c (P * X i) =
        (eval₂ f u P - eval₂ f c P) * u i + eval₂ f c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    have hEvalDegBound : WittAuxiliary.HasWittDegreeBound Φ 0 m (eval₂ f c P) := by
      simpa using has_witt_degree_bound_eval2 hm f hf le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).of_eq2 (add_zero γ)).add ((hEvalDegBound.mul (hu i)).of_eq2 (zero_add γ))
end subst

section ModPReduction2
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

def pairedDepth2 (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n

omit [Fintype ι] [Fintype κ] in
variable {p} in
theorem coordinate_depth_le2 (hn : 0 < n) (l : AuxiliaryBounds ι κ Unit s) : coordinateDepth ι κ Unit n s l ≤ n := by
  unfold coordinateDepth; split <;> omega

variable (s) in
def pairedSubstitution (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) : CoordinateFamily p (Bool × κ) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) :=
  fun quarterMin =>
  if quarterMin.1 then eval₂ (WittVector.map C) (fun m => wittVariables p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (.inl m)) (ρ quarterMin.2) -
      wittVariables p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl quarterMin.2))
  else wittVariables p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl quarterMin.2))

theorem witt_variables_degree_bound_one {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p dep (PrimeCoordinates.PrimeFieldClosure p) n Finset.univ) 1 m (wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) l) := by
  have h := genericWitt_degreeBound (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h

theorem witt_map_constant_degree_zero {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (m : ℕ) (a : ResidueClosureWittVectors p) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p dep (PrimeCoordinates.PrimeFieldClosure p) n Finset.univ) 0 m
      (WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) a) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact WittAuxiliary.C_mem_weightFiltration _ _

theorem paired_substitution_degree_bound {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (quarterMin : Bool × κ) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) n Finset.univ) (k : ℤ) m (pairedSubstitution s p ρ quarterMin) := by
  have hm : Monotone (weightFiltration p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) n Finset.univ).F := WittAuxiliary.weightFiltration_monotone _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (witt_variables_degree_bound_one (τ := AuxiliaryBounds ι κ Unit s) (dep := coordinateDepth ι κ Unit n s) p (.inr (.inl quarterMin.2)) rfl m).mono hm hk'
  unfold pairedSubstitution
  split_ifs
  · have hr := has_witt_degree_bound_eval2 hm _ (witt_map_constant_degree_zero p m) zero_le_one
      (fun l => witt_variables_degree_bound_one (τ := AuxiliaryBounds ι κ Unit s) (dep := coordinateDepth ι κ Unit n s) p (.inl l) rfl m) (hρ quarterMin.2)
    rw [sub_eq_add_neg]
    exact (hr.of_eq2 (by ring)).add hy.neg2
  · exact hy
end ModPReduction2

section split
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ) in
def falseCopies : Finset (Bool × κ) := Finset.univ.filter fun quarterMin => quarterMin.1 = false
variable (κ) in
def trueCopies : Finset (Bool × κ) := Finset.univ.filter fun quarterMin => quarterMin.1 = true

theorem witt_variables_coeff_lt {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) l).coeff j = X (⟨(l, j), hj⟩ : CoordIndex dep) := by
  simp only [wittVariables, WittVector.coeff_mk]; exact dite_eq_left hj

theorem witt_variables_coeff_ge {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) l).coeff j = 0 := by
  simp only [wittVariables, WittVector.coeff_mk]; exact dite_eq_right hj

theorem witt_variables_degree_bound_neg_one2 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) fun v : CoordIndex dep => -(scaledCoordWeight p n Finset.univ v : ℤ)) (-1) m
      (wittVariables p dep (PrimeCoordinates.PrimeFieldClosure p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [witt_variables_coeff_lt p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(scaledCoordWeight p n Finset.univ (⟨(l, j), hj⟩ : CoordIndex dep) : ℤ) := by
      simp [scaledCoordWeight, hl]
    rw [hw]; exact WittAuxiliary.X_mem_weightFiltration _ _
  · rw [witt_variables_coeff_ge p l hj]; exact zero_mem _

theorem paired_substitution_coeff_mem_neg (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (v : CoordIndex (pairedDepth2 κ n)) :
    (pairedSubstitution s p ρ v.1.1).coeff v.1.2 ∈
      (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) fun w : CoordIndex (coordinateDepth ι κ Unit n s) =>
        -(scaledCoordWeight p n (baseConstraintSlots (ι := ι) (φ := Unit) (s := s) κ) w : ℤ)).F (-(scaledCoordWeight p n (falseCopies κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < coordinateDepth ι κ Unit n s (.inr (.inl c)) := hj
    have hc : (pairedSubstitution s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : CoordIndex (coordinateDepth ι κ Unit n s)) :=
      witt_variables_coeff_lt p (dep := coordinateDepth ι κ Unit n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ falseCopies κ := by simp [falseCopies]
    have h2 : (.inr (.inl c) : AuxiliaryBounds ι κ Unit s) ∈ baseConstraintSlots (ι := ι) (φ := Unit) (s := s) κ := by simp [baseConstraintSlots]
    have hw : (scaledCoordWeight p n (falseCopies κ) (⟨((false, c), j), hj⟩ : CoordIndex (pairedDepth2 κ n)) : ℤ) =
        scaledCoordWeight p n (baseConstraintSlots (ι := ι) (φ := Unit) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : CoordIndex (coordinateDepth ι κ Unit n s)) := by
      simp only [scaledCoordWeight]; rw [ite_eq_left h1, ite_eq_left h2]; rfl
    rw [hc, hw]; exact WittAuxiliary.X_mem_weightFiltration _ _
  · have hw : (scaledCoordWeight p n (falseCopies κ) (⟨((true, c), j), hj⟩ : CoordIndex (pairedDepth2 κ n)) : ℤ) = 0 := by
      simp [scaledCoordWeight, falseCopies]
    rw [hw]; exact mem_neg_weight_filtration_zero _ _

theorem translated_weight_filtration_monotone {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : CoordinateFamily p τ (PrimeCoordinates.PrimeFieldClosure p)) : Monotone (vanishingFiltration dep (PrimeCoordinates.PrimeFieldClosure p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WittAuxiliary.weightFiltration_monotone _ h (AddSubgroup.mem_comap.1 hP))

theorem mem_vanishing_filtration_zero {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : CoordinateFamily p τ (PrimeCoordinates.PrimeFieldClosure p)) (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) : P ∈ (vanishingFiltration dep (PrimeCoordinates.PrimeFieldClosure p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (mem_neg_weight_filtration_zero _ _)

theorem bounded_vanishing_filtration_zero {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : CoordinateFamily p τ (PrimeCoordinates.PrimeFieldClosure p)) (m : ℕ) (w : WittVector p (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep)) :
    WittAuxiliary.HasWittDegreeBound (vanishingFiltration dep (PrimeCoordinates.PrimeFieldClosure p) n T y) 0 m w := fun j _ => by
  rw [zero_mul]; exact mem_vanishing_filtration_zero p T y _

omit [Fintype κ] [DecidableEq κ] in
variable {p} in
theorem lifted_point_at_full_depth {k : ℕ} (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι)
    (v : VertexInputIndex ι s (vertexInputBound ι n s k)) (l : AuxiliaryBounds ι κ Unit s) (hl : coordinateDepth ι κ Unit n s l = n) :
    vertexWittFamily (s := s) (k := k) n z ρ pl v l = inputTupleValue (s := s) (k := k) n z ρ pl v l := by
  simp only [vertexWittFamily, CoordinateFamily.iterateFrobenius2, hl, Nat.sub_self, Function.iterate_zero, id]

variable {p} in
theorem paired_coeff_mem_vanishing_filtration {k : ℕ} (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι)
    (i : Fin s) (g : ι → Fin (vertexInputBound ι n s k + 1)) (v : CoordIndex (pairedDepth2 κ n)) :
    (pairedSubstitution s p ρ v.1.1).coeff v.1.2 ∈
      (vanishingFiltration (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) n (stageSlots2 (ι := ι) (φ := Unit) κ i)
        (vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))).F
        (-(scaledCoordWeight p n (trueCopies κ) v : ℤ)) := by
  set y := vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) with hy
  have hDepWitness := translated_weight_filtration_monotone p (n := n) (dep := coordinateDepth ι κ Unit n s) (stageSlots2 (ι := ι) (φ := Unit) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (scaledCoordWeight p n (trueCopies κ) (⟨((false, c), j), hj⟩ : CoordIndex (pairedDepth2 κ n)) : ℤ) = 0 := by
      simp [scaledCoordWeight, trueCopies]
    rw [hw]; exact mem_vanishing_filtration_zero p _ _ _
  · have hn : 0 < n := by have : j < n := hj; omega
    have hU : ∀ l : AuxiliaryBounds ι κ Unit s, l ∈ stageSlots2 (ι := ι) (φ := Unit) κ i → coordinateDepth ι κ Unit n s l = n →
        WittAuxiliary.HasWittDegreeBound (vanishingFiltration (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) n (stageSlots2 (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
          (wittVariables p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) l -
            CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) y l) := fun l hl hd => by
      have h := sub_const_vanishing_degree_bound (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := coordinateDepth ι κ Unit n s) (n := n)
        (stageSlots2 (ι := ι) (φ := Unit) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have h3 : eval₂ (WittVector.map C)
        (fun m => CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) y (.inl m)) (ρ c) =
        CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) y (.inr (.inl c)) := by
      simp only [CoordinateFamily.map, hy, lifted_point_at_full_depth z ρ pl _ (.inl _) rfl,
        lifted_point_at_full_depth z ρ pl _ (.inr (.inl c)) rfl, inputTupleValue, MvPolynomial.eval, coe_eval₂Hom]
      rw [hom_eval₂, RingHom.comp_id]
    have hsub := has_witt_degree_bound_eval_sub_eval2 hDepWitness (WittVector.map C) (fun _ => bounded_vanishing_filtration_zero p _ y _ _) (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) y (.inl m))
      (u := fun m => wittVariables p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (.inl m))
      (fun m => bounded_vanishing_filtration_zero p _ y _ _)
      (fun m => hU (.inl m) (by simp [stageSlots2]) rfl) (ρ c)
    have hE : WittAuxiliary.HasWittDegreeBound (vanishingFiltration (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) n (stageSlots2 (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
        (pairedSubstitution s p ρ (true, c)) := by
      have e : pairedSubstitution s p ρ (true, c) =
          (eval₂ (WittVector.map C) (fun m => wittVariables p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (.inl m)) (ρ c) -
            eval₂ (WittVector.map C)
              (fun m => CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) y (.inl m)) (ρ c)) +
          -(wittVariables p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl c)) -
            CoordinateFamily.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) y (.inr (.inl c))) := by
        show eval₂ (WittVector.map C) (fun m => wittVariables p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (.inl m)) (ρ c) -
          wittVariables p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [stageSlots2]) rfl).neg2
    have hw : (-(scaledCoordWeight p n (trueCopies κ) (⟨((true, c), j), hj⟩ : CoordIndex (pairedDepth2 κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [scaledCoordWeight, trueCopies, pairedDepth2]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split

section PrimeReduction3
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ n) in
def sumWittVariables2 : CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth2 κ n)) := fun c =>
  wittVariables p (pairedDepth2 κ n) (PrimeCoordinates.PrimeFieldClosure p) (false, c) + wittVariables p (pairedDepth2 κ n) (PrimeCoordinates.PrimeFieldClosure p) (true, c)

theorem paired_sum_support_weight_eq (B : WittMultiIndex (fun _ : κ => n)) (a : WittMultiIndex (pairedDepth2 κ n))
    (ha : a ∈ (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (sumWittVariables2 κ n p) (monomial B 1)).support) :
    Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : CoordIndex (pairedDepth2 κ n) → ℤ) (c : PrimeCoordinates.PrimeFieldClosure p),
      algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth2 κ n)) c ∈ (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ c
  apply le_antisymm
  · have hV : ∀ c m, WittAuxiliary.HasWittDegreeBound (weightFiltration p (pairedDepth2 κ n) (PrimeCoordinates.PrimeFieldClosure p) n Finset.univ) 1 m (sumWittVariables2 κ n p c) :=
      fun c m => (witt_variables_degree_bound_one p (τ := Bool × κ) (dep := pairedDepth2 κ n) (false, c) rfl m).add
        (witt_variables_degree_bound_one p (τ := Bool × κ) (dep := pairedDepth2 κ n) (true, c) rfl m)
    have h := ev_monomial_mem_filtration_weight (weightFiltration p (pairedDepth2 κ n) (PrimeCoordinates.PrimeFieldClosure p) n Finset.univ) (hK _)
      (fun v : CoordIndex (fun _ : κ => n) => (scaledCoordWeight p n Finset.univ v : ℤ)) (sumWittVariables2 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (scaledCoordWeight p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [scaledCoordWeight]
        rw [e]; exact h1) B
    have h2 := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
    rw [WittAuxiliary.weight_nat_cast, WittAuxiliary.weight_nat_cast] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) fun v : CoordIndex (pairedDepth2 κ n) =>
        -(scaledCoordWeight p n Finset.univ v : ℤ)) (-1) m (sumWittVariables2 κ n p c) :=
      fun c m => (witt_variables_degree_bound_neg_one2 p (τ := Bool × κ) (dep := pairedDepth2 κ n) (false, c) rfl m).add
        (witt_variables_degree_bound_neg_one2 p (τ := Bool × κ) (dep := pairedDepth2 κ n) (true, c) rfl m)
    have h := ev_monomial_mem_filtration_weight (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) fun v : CoordIndex (pairedDepth2 κ n) => -(scaledCoordWeight p n Finset.univ v : ℤ))
      (hK _) (fun v : CoordIndex (fun _ : κ => n) => -(scaledCoordWeight p n Finset.univ v : ℤ)) (sumWittVariables2 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(scaledCoordWeight p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [scaledCoordWeight]
        rw [e]; exact h1) B
    have h2 := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
    rw [weight_neg_nat_cast2, weight_neg_nat_cast2] at h2
    exact_mod_cast neg_le_neg_iff.1 h2

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem ev_paired_sum_monomial_eq_copy (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (B : WittMultiIndex (fun _ : κ => n)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth2 κ n) (pairedSubstitution s p ρ)
        (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (sumWittVariables2 κ n p) (monomial B 1)) =
      copyIndex (κ := κ) (φ := Unit) (s := s) p n (ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (substitutedWittFamily p n ρ) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth2 κ n) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s) :=
    (ev (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth2 κ n) (pairedSubstitution (n := n) s p ρ) :
      CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth2 κ n) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s))
  let ε : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s) :=
    (copyIndex (ι := ι) (κ := κ) (φ := Unit) (s := s) p n :
      CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (wittVariables p (pairedDepth2 κ n) (PrimeCoordinates.PrimeFieldClosure p) (b, c))) =
      WittVector.truncate n (pairedSubstitution s p ρ (b, c)) := fun b =>
    truncate_map_ev_genericWitt (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (dep := pairedDepth2 κ n) (pairedSubstitution (n := n) s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) m) =
      wittVariables p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [witt_variables_coeff_lt p (dep := fun _ : ι => n) m hjm,
        witt_variables_coeff_lt p (dep := coordinateDepth ι κ Unit n s) (.inl m) (show j < coordinateDepth ι κ Unit n s (.inl m) from hjm)]
      show rename (includeWittCoord (κ := κ) (φ := Unit) (s := s) n)
        (X (⟨(m, j), hjm⟩ : CoordIndex (fun _ : ι => n)) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [witt_variables_coeff_ge p (dep := fun _ : ι => n) m hjm,
        witt_variables_coeff_ge p (dep := coordinateDepth ι κ Unit n s) (.inl m) (show ¬ j < coordinateDepth ι κ Unit n s (.inl m) from hjm), map_zero]
  have hC : (WittVector.map (p := p) ε).comp
        (WittVector.map (p := p) (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n))) =
      WittVector.map (p := p) (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ Unit n s)) := by
    refine RingHom.ext fun w => WittVector.ext fun j => ?_
    simp only [RingHom.comp_apply, WittVector.map_coeff]
    exact MvPolynomial.algHom_C (copyIndex (ι := ι) (κ := κ) (φ := Unit) (s := s) p n) _
  have hTruncateMap : WittVector.truncate n (WittVector.map σ (sumWittVariables2 κ n p c)) =
      WittVector.truncate n (WittVector.map ε (substitutedWittFamily p n ρ c)) := by
    rw [substitutedWittFamily, hom_eval₂, hC, funext hε, sumWittVariables2, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show wittVariables p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl c)) +
      (eval₂ (WittVector.map C) (fun m => wittVariables p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (.inl m)) (ρ c) -
        wittVariables p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) hTruncateMap
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end PrimeReduction3

section mono
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

theorem ev_paired_substitution_weight_bound (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p))
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : WittMultiIndex (pairedDepth2 κ n)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth2 κ n) (pairedSubstitution (n := n) s p ρ) (monomial a 1) ∈
      weightAtMost p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) 1 (k * indexWeight p (indicatorWeight2 (Finset.univ : Finset (Bool × κ))) a) := by
  have h := ev_monomial_mem_filtration_weight (K := PrimeCoordinates.PrimeFieldClosure p) (dep := pairedDepth2 κ n)
    (weightFiltration p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ c)
    (fun v : CoordIndex (pairedDepth2 κ n) => (k : ℤ) * (scaledCoordWeight p n Finset.univ v : ℤ)) (pairedSubstitution (n := n) s p ρ) (fun v => by
      have h1 := (paired_substitution_degree_bound (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (scaledCoordWeight p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [scaledCoordWeight, pairedDepth2]
      rw [e]; exact h1) a
  rw [weight_int_mul_nat_cast] at h
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  have h2 := WittAuxiliary.mem_weightFiltration_iff.1 h b hb
  rw [WittAuxiliary.weight_nat_cast] at h2
  have h3 : (Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset (AuxiliaryBounds ι κ Unit s))) b : ℝ) ≤
      k * (Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : indexWeight p (1 : AuxiliaryBounds ι κ Unit s → ℝ) b = indexWeight p (indicatorWeight2 (Finset.univ : Finset (AuxiliaryBounds ι κ Unit s))) b := by
    congr 1; funext l; simp [indicatorWeight2]
  rw [e1, index_weight_indicator_eq_scaled_weight (p := p) (dep := coordinateDepth ι κ Unit n s) (n := n) (coordinate_depth_le2 hn) Finset.univ b,
    index_weight_indicator_eq_scaled_weight (p := p) (dep := pairedDepth2 κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset (AuxiliaryBounds ι κ Unit s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset (AuxiliaryBounds ι κ Unit s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
          ring
    _ ≤ k * (Finsupp.weight (scaledCoordWeight p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

theorem ev_paired_substitution_filtration_zero (hn : 0 < n) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (a : WittMultiIndex (pairedDepth2 κ n)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth2 κ n) (pairedSubstitution (n := n) s p ρ) (monomial a 1) ∈
      weightAtLeast p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (indicatorWeight2 (baseConstraintSlots (ι := ι) (φ := Unit) (s := s) κ))
        (indexWeight p (indicatorWeight2 (falseCopies κ)) a) := by
  have h := ev_monomial_mem_filtration_weight (K := PrimeCoordinates.PrimeFieldClosure p) (dep := pairedDepth2 κ n)
    (WittAuxiliary.weightFiltration2 (PrimeCoordinates.PrimeFieldClosure p) fun w : CoordIndex (coordinateDepth ι κ Unit n s) =>
      -(scaledCoordWeight p n (baseConstraintSlots (ι := ι) (φ := Unit) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ c)
    (fun v : CoordIndex (pairedDepth2 κ n) => -(scaledCoordWeight p n (falseCopies κ) v : ℤ)) (pairedSubstitution (n := n) s p ρ) (paired_substitution_coeff_mem_neg p ρ) a
  rw [weight_neg_nat_cast2] at h
  refine mem_weightAtLeast_iff.2 fun b hb => ?_
  have h2 := WittAuxiliary.mem_weightFiltration_iff.1 h b hb
  rw [weight_neg_nat_cast2] at h2
  have h3 : (Finsupp.weight (scaledCoordWeight p n (falseCopies κ)) a : ℝ) ≤
      (Finsupp.weight (scaledCoordWeight p n (baseConstraintSlots (ι := ι) (φ := Unit) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [index_weight_indicator_eq_scaled_weight (p := p) (dep := coordinateDepth ι κ Unit n s) (n := n) (coordinate_depth_le2 hn) _ b,
    index_weight_indicator_eq_scaled_weight (p := p) (dep := pairedDepth2 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (scaledCoordWeight p n (falseCopies κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (scaledCoordWeight p n (falseCopies κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring

variable {p} in
theorem translate_lifted_point_eval (hn : 0 < n) {k : ℕ} (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p))
    (pl : ℕ → ι) (i : Fin s) (g : ι → Fin (vertexInputBound ι n s k + 1)) (a : WittMultiIndex (pairedDepth2 κ n)) :
    translateWitt (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))
             (ev (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth2 κ n) (pairedSubstitution (n := n) s p ρ) (monomial a 1)) ∈
      weightAtLeast p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (indicatorWeight2 (stageSlots2 (ι := ι) (φ := Unit) κ i))
        (indexWeight p (indicatorWeight2 (trueCopies κ)) a) := by
  have h := ev_monomial_mem_filtration_weight (K := PrimeCoordinates.PrimeFieldClosure p) (dep := pairedDepth2 κ n)
    (vanishingFiltration (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) n (stageSlots2 (ι := ι) (φ := Unit) κ i)
      (vertexWittFamily (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))))
    (fun c => mem_vanishing_filtration_zero p _ _ _) (fun v : CoordIndex (pairedDepth2 κ n) => -(scaledCoordWeight p n (trueCopies κ) v : ℤ))
    (pairedSubstitution (n := n) s p ρ) (paired_coeff_mem_vanishing_filtration z ρ pl i g) a
  rw [weight_neg_nat_cast2] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine mem_weightAtLeast_iff.2 fun b hb => ?_
  have h2 := WittAuxiliary.mem_weightFiltration_iff.1 h' b hb
  rw [weight_neg_nat_cast2] at h2
  have h3 : (Finsupp.weight (scaledCoordWeight p n (trueCopies κ)) a : ℝ) ≤
      (Finsupp.weight (scaledCoordWeight p n (stageSlots2 (ι := ι) (φ := Unit) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [index_weight_indicator_eq_scaled_weight (p := p) (dep := coordinateDepth ι κ Unit n s) (n := n) (coordinate_depth_le2 hn) _ b,
    index_weight_indicator_eq_scaled_weight (p := p) (dep := pairedDepth2 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (scaledCoordWeight p n (trueCopies κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (scaledCoordWeight p n (trueCopies κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono

section main

theorem mem_join_expressions2 {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → ResidueClosureWittVectors p) (x₀ : LatticeExpression (Constraint τ V)) (l : List (LatticeExpression (Constraint τ V)))
    {q : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N} (h₀ : q ∈ expressionSubspace p dep N y x₀) (h : ∀ x ∈ l, q ∈ expressionSubspace p dep N y x) :
    q ∈ expressionSubspace p dep N y (LatticeExpression.joinExpressions x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ expressionSubspace p dep N y x ⊓ expressionSubspace p dep N y (LatticeExpression.joinExpressions x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')⟩

theorem map_mul_eq_sum_filter_not_add_sum_filter {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S] (σ : MvPolynomial τ K →ₐ[K] S)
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

end CopiedRelationMonomialEstimate

open CopiedRelationMonomialEstimate in
theorem copied_relation_monomial_estimate : CopiedRelationMonomialEstimate := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ _ _ i B A hIMem hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (AuxiliaryBounds ι κ Unit s)) l, 0 ≤ indicatorWeight2 T l := fun T l => by unfold indicatorWeight2; split_ifs <;> norm_num
  rw [← ev_paired_sum_monomial_eq_copy (s := s) p ρ B, map_mul_eq_sum_filter_not_add_sum_filter _ _ A (fun a => errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseCopies κ)) a)]
  set G := ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n) (sumWittVariables2 κ n p) (monomial B 1) with hG
  set σ := ev (PrimeCoordinates.PrimeFieldClosure p) (pairedDepth2 κ n) (pairedSubstitution (n := n) s p ρ) with hσ
  set y := vertexWittFamily (s := s) (k := k) n z ρ pl with hy
  have hIndexWeightEq : ∀ a ∈ G.support, indexWeight p (indicatorWeight2 (Finset.univ : Finset (Bool × κ))) a = indexWeight p 1 B := fun a ha => by
    have e1 : indexWeight p (1 : κ → ℝ) B = indexWeight p (indicatorWeight2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [indicatorWeight2]
    rw [e1, index_weight_indicator_eq_scaled_weight (p := p) (dep := pairedDepth2 κ n) (n := n) (fun _ => le_rfl) _ a,
      index_weight_indicator_eq_scaled_weight (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, paired_sum_support_weight_eq p B a ha]
  have hSubsetSupport : ∀ S : Finset (WittMultiIndex (pairedDepth2 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ truncatedSpace p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := ev_paired_substitution_weight_bound (s := s) p hn hk ρ hρ a
      rw [hIndexWeightEq a (hS ha)] at h1
      have h2 := mul_mem_weightAtMost (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_weight_lt_iff.2 fun b hb => (mem_weightAtMost_iff.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseCopies κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        translatedWeightAbove (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (y (.inl ()))
          (indicatorWeight2 (baseConstraintSlots (ι := ι) (φ := Unit) (s := s) κ)) (errorThreshold2 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, vanishing_space_zero]
    refine Submodule.sum_mem _ fun a ha => ?_
    have haAux6 := (Finset.mem_filter.1 ha).2
    have h1 := ev_paired_substitution_filtration_zero (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ weightAbove p (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p)
        (indicatorWeight2 (baseConstraintSlots (ι := ι) (φ := Unit) (s := s) κ)) (errorThreshold2 k s * N) :=
      mem_weight_gt_iff.2 fun b hb => haAux6.trans_le (mem_weightAtLeast_iff.1 h1 b hb)
    have h3 := mul_mem_weight_gt_of_gt_ge h2 (mem_weightAtLeast_iff.2 fun b _ => indexWeight_nonneg (hω _) b : A ∈ weightAtLeast p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hFilteredSum : ∀ g : ι → Fin (vertexInputBound ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (falseCopies κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        translatedWeightAbove (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (y (.inr (.inr (i, g))))
          (indicatorWeight2 (stageSlots2 (ι := ι) (φ := Unit) κ i)) (2 * errorThreshold2 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨hMemSupport, haAux6⟩ := Finset.mem_filter.1 ha
    have hsplit : indexWeight p (indicatorWeight2 (Finset.univ : Finset (Bool × κ))) a =
        indexWeight p (indicatorWeight2 (falseCopies κ)) a + indexWeight p (indicatorWeight2 (trueCopies κ)) a := by
      rw [← index_weight_add4]; congr 1; funext quarterMin
      rcases quarterMin with ⟨b, c⟩; cases b <;> simp [indicatorWeight2, falseCopies, trueCopies]
    have hE : 2 * errorThreshold2 k s * N < indexWeight p (indicatorWeight2 (trueCopies κ)) a := by
      have := hIndexWeightEq a hMemSupport; push Not at haAux6; linarith
    have h1 := translate_lifted_point_eval (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ translatedWeightAbove (coordinateDepth ι κ Unit n s) (PrimeCoordinates.PrimeFieldClosure p) (y (.inr (.inr (i, g))))
        (indicatorWeight2 (stageSlots2 (ι := ι) (φ := Unit) κ i)) (2 * errorThreshold2 k s * N) :=
      Submodule.mem_comap.2 (mem_weight_gt_iff.2 fun b hb => hE.trans_le (mem_weightAtLeast_iff.1 h1 b hb))
    have h3 := mul_mem_vanishing_space (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold satisfiesExpression
  refine ⟨add_mem (hSubsetSupport _ (Finset.filter_subset _ _)) (hSubsetSupport _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ expressionSubspace p (coordinateDepth ι κ Unit n s) N y (stageGridConstraint κ n i) ⊔ expressionSubspace p (coordinateDepth ι κ Unit n s) N y (baseConstraint κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hSubsetSupport _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hSubsetSupport _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold stageGridConstraint
  refine mem_join_expressions2 p _ N y _ _ (hFilteredSum _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hFilteredSum g

end ArithmeticCore.NumberFields.PrimeSelectionBound
