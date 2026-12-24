/- Reading edition
Combines fibre countability, density, torsion, and diagonalization inputs to show that
field degree and size bounds at a point transfer linearly along a compatible lift.
-/

import P.PureShimura.F.FieldGrowthTransferForProductTheta

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Top.FieldGrowthTransfer
open MvPolynomial Module Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.CoordinateAgreement
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (AlgNumbers)

variable {D D' : Datum2} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {z : Vec2 D'.n ℝ}
theorem evalGraphClosure (fib : RelativeScaledBasisBound) (frameworkInput : F.SpecialPointCountabilityAndDensity) (pd : ProductDatumExists) (lp : productCompat) (productCompatibility_holds : ProductCompatibility3) (sp : BoundedSymplecticDiagonalization) (ignoreExtra : positiveRepresentationTraceBounds) (C : D.ThetaFamilyData) (C' : D'.ThetaFamilyData)
    (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (lieCenter : ad D'.L ℝ z * realMatrix α = 0 ∧ D'.shiftDerivation (D'.partner z) = ⊥) (mem : ∀ y ∈ D.X, realMatrix α *ᵥ y + z ∈ D'.X) :
    ∃ c : ℕ, ∀ y ∈ D.X, ∀ (k : TriBits) η, FiniteDimensional ℚ k → 0 ≤ η → IsBoundedAlgebraicVector k η (C.θ 3 y) → ∃ k' : TriBits, k ≤ k' ∧
      FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧ IsBoundedAlgebraicVector k' (c * (η + 1)) (C'.θ 3 (realMatrix α *ᵥ y + z)) := by
  obtain ⟨E, e, hESpec⟩ := pd D D'
  obtain ⟨U, -, -, hU⟩ := (sp D).1
  obtain ⟨G, hGSpec⟩ := (productCompatibility_holds D D' E e hESpec).1 U α
  have hThetaProp := ((productCompatibility_holds D D' E e hESpec).2.2 U α G hGSpec).2.1
  obtain ⟨y₁, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (frameworkInput D).2.2 ⊤ D.y₀
    ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, mem_realSpan_top⟩⟩
  obtain ⟨hLie, hLieSpec⟩ := special_and_comparison_of_lift lie lieCenter cm (mem _ cm.1) (hU _ cm.1).1
  obtain ⟨⟨⟨T, t1, t2⟩, -⟩, hTSpec⟩ := ignoreExtra D D' E e hESpec C C' 3 U α G y₁ _ three_pos dvd_rfl hLieSpec hGSpec
  replace hTSpec := hTSpec cm hLie
  have f1 := countable_fiber (z := z) e lp hESpec hThetaProp y₁
  have f2 : ∀ y ∈ D.X, prob e y (realMatrix α *ᵥ y + z) ∈ orbitSet (E.level2 3) (E.subspaceSlice G (prob e y₁ (realMatrix α *ᵥ y₁ + z))) := fun y hy => by
    refine PrimeFiltrationFamily.subset_arithmetic_saturation _ _ ⟨(hESpec.2.1 _ _).2 ⟨hy, mem y hy⟩, ?_⟩
    rw [baseChangePointMap_sub, hThetaProp, add_sub_add_right_eq_sub, mulVec_sub]
    exact ⟨sub_mem (hU y hy).2.1 (hU _ cm.1).2.1, rfl⟩
  generalize orbitSet (E.level2 3) (E.subspaceSlice G (prob e y₁ (realMatrix α *ᵥ y₁ + z))) = W at t2 hTSpec f1 f2
  replace t2 : ∀ τ, τ ∈ W ↔ τ ∈ E.X ∧ ∀ f ∈ T, f τ = 0 := fun τ => by rw [t2]; rfl
  obtain ⟨π, π', p1, p2, hProj⟩ : ∃ (π : Vec2 E.n ℝ → Vec2 D.n ℝ) (π' : Vec2 E.n ℝ → Vec2 D'.n ℝ), (∀ x x', π (prob e x x') = x ∧
      π' (prob e x x') = x') ∧ (∀ w, prob e (π w) (π' w) = w) ∧
        stateAt e (C.θ 3) (C'.θ 3) = fun w => outerProduct (C.θ 3 (π w)) (C'.θ 3 (π' w)) :=
    ⟨fun w i => w (e (.inl i)), fun w i => w (e (.inr i)), fun x x' => ⟨baseChangePointMap_inl e x x', baseChangePointMap_inr e x x'⟩, pairPoint_split e, productTheta_eq e _ _⟩
  rw [hProj] at hTSpec t1
  have hW : ∀ τ ∈ W, π τ ∈ D.X ∧ π' τ ∈ D'.X := fun τ h => (hESpec.2.1 _ _).1 (by rw [p2]; exact ((t2 τ).1 h).1)
  obtain ⟨c, hc⟩ := exists_isBoundedAlgebraicVector_transfer fib (C.base 3 three_pos dvd_rfl).1.model (C'.base 3 three_pos dvd_rfl).1.model hW hTSpec fun x hx => by
    refine (f1 x).mono ?_
    rintro x' ⟨h1, h2⟩
    refine Set.mem_setOf.2 ((t2 (prob e x x')).2 ⟨(hESpec.2.1 x x').2 ⟨hx, h1⟩, fun f hf => ?_⟩)
    have b := fun τ b => ((t2 τ).1 b).2 f hf
    obtain ⟨k, P, a, -, rfl⟩ := t1 hf
    simp only [p1]
    exact h2 k P a b
  refine ⟨c, fun y hy => ?_⟩
  simpa only [p1] using hc _ (f2 y hy)

open IntermediateField in
theorem hDegreeLe2 (fib : RelativeScaledBasisBound) (frameworkInput : F.SpecialPointCountabilityAndDensity) (pd : ProductDatumExists) (lp : productCompat) (productCompatibility_holds : ProductCompatibility3) (sp : BoundedSymplecticDiagonalization) (ignoreExtra : positiveRepresentationTraceBounds) (C : D.ThetaFamilyData) (C' : D'.ThetaFamilyData)
    (lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (lieCenter : ad D'.L ℝ z * realMatrix α = 0 ∧ D'.shiftDerivation (D'.partner z) = ⊥) (mem : ∀ y ∈ D.X, realMatrix α *ᵥ y + z ∈ D'.X) :
    ∃ c : ℕ, ∀ y k η, C.Support2 k y → C.HasIntegralHeightBound k y η → ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ c * finrank ℚ k ∧
      C'.Support2 k' (realMatrix α *ᵥ y + z) ∧ C'.HasIntegralHeightBound k' (realMatrix α *ᵥ y + z) (c * (η + 1)) := by
  obtain ⟨c, hc⟩ := evalGraphClosure fib frameworkInput pd lp productCompatibility_holds sp ignoreExtra C C' lie lieCenter mem
  have hζ := (C'.base 3 three_pos dvd_rfl).2
  have := adjoin.finiteDimensional hζ.isIntegral
  refine ⟨c * finrank ℚ ℚ⟮C'.ζ 3⟯, fun y k η ⟨hy, hK, _, _⟩ ⟨h0, s, s0, hs⟩ => ?_⟩
  have h1 := add_nonneg h0 zero_le_one
  obtain ⟨k', hScaledLe, hTagCapacity, hIndexCard, s', s1, hCostLe⟩ := hc y hy (ℚ⟮C'.ζ 3⟯ ⊔ k) η inferInstance h0 ⟨s, s0, fun i => ⟨le_sup_right (b := k) (hs i).1, (hs i).2⟩⟩
  have l : c ≤ c * finrank ℚ ℚ⟮C'.ζ 3⟯ := Nat.le_mul_of_pos_right c finrank_pos
  refine ⟨k', le_sup_right.trans hScaledLe, hIndexCard.trans ((Nat.mul_le_mul_left c (finrank_sup_le _ _)).trans_eq (mul_assoc _ _ _).symm),
    ⟨mem y hy, hTagCapacity, hScaledLe (le_sup_left (b := k) (mem_adjoin_simple_self _ _)), fun i j => ?_⟩,
      mul_nonneg (Nat.cast_nonneg _) h1, s', s1, fun i => ⟨(hCostLe i).1, (hCostLe i).2.1, fun σ => ((hCostLe i).2.2 σ).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) h1))⟩⟩
  rw [← mul_div_mul_left _ _ s1]
  exact div_mem (hCostLe i).1 (hCostLe j).1

theorem degree4 (fib : RelativeScaledBasisBound) (frameworkInput : F.SpecialPointCountabilityAndDensity) (pd : ProductDatumExists) (lp : productCompat) (productCompatibility_holds : ProductCompatibility3) (sp : BoundedSymplecticDiagonalization) (ignoreExtra : positiveRepresentationTraceBounds) : HeightTransfer4 :=
  fun _ _ C C' _ _ h => hDegreeLe2 fib frameworkInput pd lp productCompatibility_holds sp ignoreExtra C C' h.lie h.lieCenter h.mem

end PureShimura2.Top.FieldGrowthTransfer
