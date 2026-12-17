/- Reading edition
Establishes monotonicity and multiplication laws for the localized Witt filtration, bounds
graph evaluations and constructs bounded polynomial representatives of relation elements.
-/

import P.Arithmetic.F.ForwardChainParameterBounds

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

private abbrev optionCoords : Option α → WittVector p D.Field := fun o => o.elim D.inverseDenominator D.localizedUniversal

private theorem filtration_eq_evaluated_filtration (b : ℝ) : D.localizedEvalSpace b = evalSpace p (PrimeFieldClosure p) D.n (optionCoords D) b := rfl

theorem shift_span_mono {a b : ℝ} (h : a ≤ b) : D.localizedEvalSpace a ≤ D.localizedEvalSpace b :=
  (D.localData18 p (PrimeFieldClosure p) D.n (Option α) D.Field (optionCoords D)).1 h

theorem one_mem_filtration_zero2 : (1 : D.Field) ∈ D.localizedEvalSpace 0 :=
  (D.localData18 p (PrimeFieldClosure p) D.n (Option α) D.Field (optionCoords D)).2.1

theorem filtration_mul_le_add (a b : ℝ) : D.localizedEvalSpace a * D.localizedEvalSpace b ≤ D.localizedEvalSpace (a + b) :=
  Submodule.mul_le.2 fun y hy z hz => (D.localData18 p (PrimeFieldClosure p) D.n (Option α) D.Field (optionCoords D)).2.2.1 a b y z hy hz

section WittWeightBound
open ArithmeticCore.V.PeriodRepresentation (WittWeightBound)
variable {η S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] {x : η → WittVector p S}

private theorem weighted_span_bound_mono12 {c c' : ℝ} {a : WittVector p S} (h : WittWeightBound p (PrimeFieldClosure p) D.n x c a) (hc : c ≤ c') :
    WittWeightBound p (PrimeFieldClosure p) D.n x c' a := fun j hj =>
  (D.localData18 p (PrimeFieldClosure p) D.n η S x).1 (by gcongr) (h j hj)

private theorem weightedSpanBound_map_algebraMap2 (w : WittVector p (PrimeFieldClosure p)) :
    WittWeightBound p (PrimeFieldClosure p) D.n x 0 (WittVector.map (algebraMap (PrimeFieldClosure p) S) w) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (D.localData18 p (PrimeFieldClosure p) D.n η S x).2.1

private theorem weightedSpanBound_prod_pow {σ : Type} (y : σ → WittVector p S) (hy : ∀ a, WittWeightBound p (PrimeFieldClosure p) D.n x 1 (y a))
    (m : σ → ℕ) (s : Finset σ) : WittWeightBound p (PrimeFieldClosure p) D.n x (∑ i ∈ s, m i : ℕ) (∏ i ∈ s, y i ^ m i) := by
  classical
  have L := D.localData18 p (PrimeFieldClosure p) D.n η S x
  induction s using Finset.induction_on with
  | empty => simpa using L.2.2.2.2.1 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine L.2.2.2.2.2.2.1 _ _ _ _ ?_ ih
    clear ih
    induction m i with
    | zero => simpa using L.2.2.2.2.1 1
    | succ e he =>
      rw [pow_succ]
      exact L.2.2.2.2.2.2.1 e 1 _ _ he (by exact_mod_cast hy i)

private theorem weightedSpanBound_evalWittPolynomial {σ : Type} [Fintype σ] (y : σ → WittVector p S)
    (hy : ∀ a, WittWeightBound p (PrimeFieldClosure p) D.n x 1 (y a)) {M : ℕ} (P : MvPolynomial σ (ResidueClosureWittVectors p)) (hP : P.totalDegree ≤ M) :
    WittWeightBound p (PrimeFieldClosure p) D.n x M (evalWittPolynomial p (PrimeFieldClosure p) y P) := by
  have L := D.localData18 p (PrimeFieldClosure p) D.n η S x
  rw [evalWittPolynomial, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_induction _ (WittWeightBound p (PrimeFieldClosure p) D.n x M) (fun a b ha hb => (L.2.2.2.2.2.1 M a b ha hb).1)
    (weighted_span_bound_mono12 D (by simpa using L.2.2.2.2.1 0) (Nat.cast_nonneg M)) fun d hd => ?_
  have hSumLe : (∑ i, d i : ℕ) ≤ M := by
    have := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hP
  have := L.2.2.2.2.2.2.1 0 _ _ _ (by exact_mod_cast weightedSpanBound_map_algebraMap2 D (P.coeff d)) (weightedSpanBound_prod_pow D y hy d Finset.univ)
  exact weighted_span_bound_mono12 D this (by exact_mod_cast (zero_add _).le.trans hSumLe)

end WittWeightBound

open ArithmeticCore.V.PeriodRepresentation (WittWeightBound) in
theorem graph_eval_mem_filtration {b : ℕ} {A : UniformCoordPolynomial (PrimeFieldClosure p) D.n (α ⊕ β)} (hA : A ∈ weightAtMost p _ (PrimeFieldClosure p) 1 b) :
    D.graphEval2 A ∈ D.localizedEvalSpace ((D.N + 1) * b : ℕ) := by
  have L := D.localData18 p (PrimeFieldClosure p) D.n (Option α) D.Field (optionCoords D)
  have hSomeProp : ∀ a, WittWeightBound p (PrimeFieldClosure p) D.n (optionCoords D) 1 (D.localizedUniversal a) := fun a => L.2.2.2.1 (some a)
  have hAllProp : ∀ l, WittWeightBound p (PrimeFieldClosure p) D.n (optionCoords D) (D.N + 1 : ℕ) (D.trivialAbelianVariety l) := by
    rintro (a | l)
    · exact weighted_span_bound_mono12 D (hSomeProp a) (by exact_mod_cast Nat.le_add_left 1 D.N)
    · have h := L.2.2.2.2.2.2.1 1 D.N _ _ (by exact_mod_cast L.2.2.2.1 none)
        (weightedSpanBound_evalWittPolynomial D D.localizedUniversal hSomeProp (D.num l) (D.num_le l))
      rw [add_comm] at h
      exact h
  have h := L.2.2.2.2.2.2.2 (α ⊕ β) D.trivialAbelianVariety (D.N + 1) b hAllProp (Submodule.mem_map_of_mem hA)
  rw [filtration_eq_evaluated_filtration, Nat.cast_mul]
  exact h

open ArithmeticCore.V.PeriodRepresentation (WittWeightBound) in
theorem relation_space_le_filtration : D.differenceChartEquations ≤ D.localizedEvalSpace (D.N * D.k : ℕ) := by
  have L := D.localData18 p (PrimeFieldClosure p) D.n (Option α) D.Field (optionCoords D)
  have hr : ∀ i, WittWeightBound p (PrimeFieldClosure p) D.n (optionCoords D) D.N (evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal (D.ρ i)) := fun i =>
    weightedSpanBound_evalWittPolynomial D D.localizedUniversal (fun a => L.2.2.2.1 (some a)) (D.ρ i) (D.deg_le i)
  refine (Submodule.map_mono inf_le_right).trans ?_
  rw [filtration_eq_evaluated_filtration]
  push_cast
  exact L.2.2.2.2.2.2.2 κ _ D.N D.k hr

private theorem map_ev3 {ι S S' : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] [CommRing S'] [Algebra (PrimeFieldClosure p) S']
    (f : S →ₐ[PrimeFieldClosure p] S') (z : CoordinateFamily p ι S) (Q : UniformCoordPolynomial (PrimeFieldClosure p) D.n ι) :
    f (ev (PrimeFieldClosure p) _ z Q) = ev (PrimeFieldClosure p) _ (fun l => WittVector.map f.toRingHom (z l)) Q := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittVector.map_coeff]

private theorem map_evalWittPolynomial {σ S S' : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] [CommRing S'] [Algebra (PrimeFieldClosure p) S']
    (f : S →ₐ[PrimeFieldClosure p] S') (z : σ → WittVector p S) (P : MvPolynomial σ (ResidueClosureWittVectors p)) :
    WittVector.map f.toRingHom (evalWittPolynomial p (PrimeFieldClosure p) z P) =
      evalWittPolynomial p (PrimeFieldClosure p) (fun a => WittVector.map f.toRingHom (z a)) P := by
  unfold evalWittPolynomial
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  refine RingHom.ext fun w => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

open ArithmeticCore.V.PeriodRepresentation (WittWeightBound) in
theorem exists_lift_of_mem_differenceChart {y : D.Field} (hy : y ∈ D.differenceChartEquations) (hk : D.k ≤ D.k') :
    ∃ Z : UniformCoordPolynomial (PrimeFieldClosure p) D.n α, Z ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (D.N * D.k : ℕ) ∧ algebraMap _ D.Field Z = y ∧
      D.pullLeft Z ∈ D.relationSubmodule3 := by
  obtain ⟨G, hG, rfl⟩ := hy
  set r : CoordinateFamily p κ (UniformCoordPolynomial (PrimeFieldClosure p) D.n α) := fun i => evalWittPolynomial p (PrimeFieldClosure p) (wittVariables p _ (PrimeFieldClosure p)) (D.ρ i) with hr
  refine ⟨ev (PrimeFieldClosure p) _ r G, ?_, ?_, ?_⟩
  · have L := D.localData18 p (PrimeFieldClosure p) D.n α (UniformCoordPolynomial (PrimeFieldClosure p) D.n α) (wittVariables p _ (PrimeFieldClosure p))
    have hRowsGood : ∀ i, WittWeightBound p (PrimeFieldClosure p) D.n (wittVariables p _ (PrimeFieldClosure p)) D.N (r i) := fun i =>
      weightedSpanBound_evalWittPolynomial D _ (fun a => L.2.2.2.1 a) (D.ρ i) (D.deg_le i)
    obtain ⟨Z, hZSpec, he⟩ := L.2.2.2.2.2.2.2 κ r D.N D.k hRowsGood (Submodule.mem_map_of_mem hG.2)
    have hEvalEq : ev (PrimeFieldClosure p) _ r G = Z := by simpa [ev_witt_variables] using he.symm
    rw [hEvalEq, Nat.cast_mul]
    exact hZSpec
  · have h := map_ev3 D (IsScalarTower.toAlgHom (PrimeFieldClosure p) (UniformCoordPolynomial (PrimeFieldClosure p) D.n α) D.Field) r G
    rw [IsScalarTower.coe_toAlgHom'] at h
    rw [h]
    show ev (PrimeFieldClosure p) _ _ G = ev (PrimeFieldClosure p) _ (fun i => evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal (D.ρ i)) G
    congr 2
    funext i
    exact map_evalWittPolynomial _ _ (D.ρ i)
  · have hinj : Function.Injective fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool) := fun a b h => by
      simpa using h
    have hSomeInrInj : Function.Injective fun i : κ => (some (Sum.inr i) : Option (β ⊕ κ)) := fun a b h => by
      simpa using h
    have hMapCore : ∀ i, ArithmeticCore.UniformSelection.Core.WittCoeffAgreement D.n (WittVector.map (pull p (PrimeFieldClosure p) D.n fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)).toRingHom
        (r i)) (D.auxiliaryPolys (some (.inr i))) := fun i j _ => by
      congr 1
      simp only [hr, auxiliaryPolys, augmentedGraphEquations, evalWittPolynomial, coe_eval₂Hom, eval₂_rename, MvPolynomial.algebraMap_eq]
      exact ArithmeticCore.V.QuotientClosure.Construction14.map_pull_eval_wittVariables D.n _ id (D.ρ i)
    have h := (D.split_gadget_property_all_levels _ hinj).2.2.2.2 _ r D.auxiliaryPolys D.k hSomeInrInj hMapCore
    exact ArithmeticCore.UniformSelection.HasSmallRelation3.relationSpace_mono8 hk _ (h (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hG)))

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
