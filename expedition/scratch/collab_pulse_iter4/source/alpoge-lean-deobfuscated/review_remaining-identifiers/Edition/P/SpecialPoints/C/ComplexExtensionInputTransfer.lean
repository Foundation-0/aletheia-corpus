/- Reading edition
Combines an auxiliary hypothesis with three supporting results, including complex
equivalence extension, to establish the required intermediate implication.
-/

import P.SpecialPoints.Z.ZilberPinkIntermediateStatements
import P.SpecialPoints.P.PolynomialEvaluationRepresentations

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Z.IndexBound
open MvPolynomial PureShimuraBounds2.AlgebraicHeight
open PureShimura2.Z (combinedVector)
open scoped Classical

theorem transfer_of_complex_extension_inputs (hBase54 : IdealGeneratedByBoundedPolys) (hLatticeIndex : K.LatticeIndexBound) (he : K.polynomialMatrixDegreeBounds) (hComplexExt : K.complexEquivalenceExtension) : MonicRelationDegreeBound2 := fun s κ _ η I R b n pr a₁ a₂ S Q d₁ d₂ ⟨m, h⟩ => by
  obtain ⟨c₁, rfl⟩ := exists_coeffs_of_totalDegree_le2 d₁
  obtain ⟨c₂, rfl⟩ := exists_coeffs_of_totalDegree_le2 d₂
  have y := hBase54 s κ η I R b n pr
  have hABound : ∀ k, ScaleAtLeast65536 (A k R) := fun k => le_trans b (le_ack_iterate2 k R)
  have l : 2 ≤ A 11 R := le_trans (by omega) (show 65536 ≤ _ from hABound 11)
  have l1 := one_le_two.trans l
  have r := le_ack_iterate2 11 R
  let α := ((κ → Fin (R + 1)) → ℂ) × ((κ → Fin (R + 1)) → ℂ)
  have hCardSLe : Fintype.card S ≤ R := (Fintype.card_subtype_le _).trans n
  have e0 : lexKey ℂ α = (R + 1) ^ Fintype.card κ + (R + 1) ^ Fintype.card κ := (Fintype.card_congr
    (.refl ((κ → Fin (R + 1)) × Unit ⊕ (κ → Fin (R + 1)) × Unit))).trans (by simp)
  have e1 : lexKey ℂ (Option S → ℂ) = Fintype.card S + 1 := (Fintype.card_congr (.refl (Option S × Unit))).trans (by simp)
  have e2 : lexKey ℂ (κ → ℂ) = Fintype.card κ := Fintype.card_congr (Equiv.prodPUnit κ)
  have hCardProd : lexKey ℂ (α × (Option S → ℂ)) = lexKey ℂ α + lexKey ℂ (Option S → ℂ) := Fintype.card_sum
  have hCardProdKappa : lexKey ℂ ((α × (Option S → ℂ)) × (κ → ℂ)) = lexKey ℂ (α × (Option S → ℂ)) + lexKey ℂ (κ → ℂ) := Fintype.card_sum
  have n0 : lexKey ℂ ((α × (Option S → ℂ)) × (κ → ℂ)) ≤ A 11 R := by
    have := twice_pow_le (a := R + 1) (b := Fintype.card κ) (x := R) (by omega) (by omega)
    have := scale_le_level_bound R
    have := square_le_bound (scale2 R)
    rw [hCardProdKappa, hCardProd, e2, e1, e0]
    exact le_trans (show _ ≤ scale2 (scale2 R) by nlinarith) ((iterate_le_A_one_of_large (k := 2) b).trans (monotone_A (by omega) R))
  have co := ValuationLowerBound2.co (α := (α × (Option S → ℂ)) × (κ → ℂ)) l1
  have v : ∀ j, ValuationLowerBound2 (A 11 R) fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.2 j := fun j => (co (Sum.inr (j, ())) :)
  have x : ∀ j, ValuationLowerBound2 (A 11 R) fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.1.2 j := fun j => (co (Sum.inl (Sum.inr (j, ()))) :)
  have p1 := ValuationLowerBound2.right_base_of_compatible_forms n0 l (n.trans r) v r (c := fun p => p.1.1.1) fun j => (co (Sum.inl (Sum.inl (Sum.inl (j, ())))) :)
  have p2 := ValuationLowerBound2.right_base_of_compatible_forms n0 l (n.trans r) v r (c := fun p => p.1.1.2) fun j => (co (Sum.inl (Sum.inl (Sum.inr (j, ())))) :)
  have hMulBound := ValuationLowerBound2.mul (n0.trans (ground_le_iterated_scale 28 _)) (l.trans (ground_le_iterated_scale 28 _)) ((x none).mono (ground_le_iterated_scale 28 _)) p1
  have u : ∀ k ≤ 99, scale2^[k] (A 11 R) ≤ A 12 R := fun k h => (iterate_le_A_one_of_large (hABound 11)).trans_eq (A_comp_eq_add 1 11 R)
  have r1 : A 11 R ≤ A 12 R := monotone_A (by omega) R
  have z := ValuationLowerBound2.topPath (α := (α × (Option S → ℂ)) × (κ → ℂ)) (l1.trans r1)
  have hCardLe := (Nat.le_add_right _ _).trans (hCardProdKappa.ge.trans n0)
  have yz := Set.ext_iff.1 ((congrArg (zeroLocus ℂ) y).trans (zeroLocus_span _))
  have D := complex_invariant_exists hComplexExt (hABound 12) (hCardLe.trans r1) (e2.trans_le (n.trans (r.trans r1)))
    (S := fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.2 ∈ combinedVector η ∧ eval p.2 (polyOfCoeffs R p.1.1.2) ≠ 0 ∧
      p.1.2 none * eval p.2 (polyOfCoeffs R p.1.1.1) = eval p.2 (polyOfCoeffs R p.1.1.2) ∧ ∀ j : S, p.1.2 (some j) = p.2 j) fun _ p _ p' q k =>
    ⟨(yz _).2 fun f t => (((ValuationLowerBound2.ev n0 l (n.trans r) v t.2).mono (u 28 (by omega))).eq z q).1 ((yz _).1 k.1 f t),
    ((p2.mono (u 28 (by omega))).eq z q).not.1 k.2.1,
    ((hMulBound.mono ((Function.iterate_add_apply scale2 8 28 _).ge.trans (u _ (by omega)))).eq (p2.mono (u 28 (by omega))) q).1 k.2.2.1,
    fun j => (((x (some j)).mono r1).eq ((v j).mono r1) q).1 (k.2.2.2 j)⟩
  rw [A_comp_eq_add] at D
  have r2 : A 11 R ≤ A (1 + 12) R := monotone_A (by omega) R
  have hCardOptionLe : Fintype.card (Option S) ≤ A (1 + 12) R := Fintype.card_option.trans_le (e1.ge.trans ((Nat.le_add_left _ _).trans (hCardProd.ge.trans (hCardLe.trans r2))))
  have G := ((hLatticeIndex α (Option S) _ _ (c₁, c₂) (hABound _) ((Nat.le_add_right _ _).trans (hCardProd.ge.trans (hCardLe.trans r2))) hCardOptionLe D).2 _ (Set.mem_insert _ _)).1
  rw [A_comp_eq_add] at G
  obtain ⟨B, hB⟩ := exists_inverse_in_vanishingIdeal_of_monic m (T := {x | ∃ y, y ∈ combinedVector η ∧ eval y (polyOfCoeffs R c₂) ≠ 0 ∧ x none * eval y (polyOfCoeffs R c₁) = eval y (polyOfCoeffs R c₂) ∧
    ∀ j : S, x (some j) = y j}) fun x ⟨y, k1_2, k2, hLower8, hSomeEq⟩ =>
      ⟨eval y (polyOfCoeffs R c₁) / eval y (polyOfCoeffs R c₂), by rw [← mul_div_assoc, hLower8, div_self k2], by rw [funext hSomeEq]; exact h y k1_2 k2⟩
  obtain ⟨B, hInfMinors, hEtaleSpec⟩ := scaleParameter (hCardOptionLe.trans (monotone_A (by omega) R)) he (hABound _) G none hB
  rw [A_comp_eq_add] at hInfMinors
  obtain ⟨Q', hBoundedPreds, hExistsScalars, hEval, hFourTensor⟩ := exists_monic_of_inverse_in_vanishingIdeal hInfMinors hEtaleSpec
  refine ⟨Q', ⟨hBoundedPreds, fun y k1_2 k2 => hFourTensor _ _ fun hLower8 => ⟨y, k1_2, k2, ?_, fun _ => rfl⟩⟩, hExistsScalars.trans ?_,
    fun i => (hEval i).trans (monotone_A (by omega) R)⟩
  · exact (congrArg (· * _) (inv_div _ _)).trans (div_mul_cancel₀ _ (div_ne_zero_iff.1 hLower8).1)
  · exact ((Nat.le_mul_self _).trans ((square_le_bound _).trans (iterate_le_A_one_of_large (k := 1) (hABound _)))).trans ((A_comp_eq_add 1 _ R).trans_le (monotone_A (by omega) R))

end PureShimuraBounds2.Z.IndexBound
