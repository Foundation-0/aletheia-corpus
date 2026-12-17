/- Reading edition
Derives the model valuation upper bound from a ground relation by choosing a point where a
coordinate evaluation does not vanish.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.extendLie.ThetaModelValuation
open PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel MvPolynomial PureShimura2.AsympMonotone.T
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {A : Subgroup T.G} {ι : Type} {F : T.X → ℂ} {j p : ℕ}
open PureShimuraBounds2.K in
theorem model_valuation_upper_of_ground {ℱ : ℕ → ℕ} (hGround2 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) : PureShimuraBounds2.M.ModelValuationUpperSpec ℱ := fun T m R h p hp lt V v k z => by
  obtain ⟨x, n⟩ := not_forall.1 (mt (fun e : ∀ x, T.ev x (m.z k) = 0 => (eq_of_agree_on_eigenvectors fun x => (e x).trans (map_zero (T.ev x)).symm : m.z k = 0)) z)
  have b := h.1
  have : levelPowerOperator (hcLe3 b) (Fintype.card m.κ) 0 := ⟨h.2.1⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) h.2.2.2.2.2).comp
  have c : PureShimuraBounds2.lexKey ℂ (m.κ → ℂ) ≤ R := by simpa [PureShimuraBounds2.lexKey, PureShimuraBounds2.FiniteCoords.ι] using h.2.1
  have u : ∀ j, PureShimuraBounds2.lexKey ℂ Unit ≤ j := fun j => by simp [PureShimuraBounds2.lexKey, PureShimuraBounds2.FiniteCoords.ι]
  obtain ⟨_, ⟨⟨y, rfl⟩, n⟩, r⟩ := (everyAtom.complex_fiber_witnesses Unit _ _ (PureShimuraBounds2.Setup6.hundred_le_lam (j := 5) b) (u _) (PureShimuraBounds2.Setup6.standardProductBasis c)
    (fun _ q => q.2 ∈ Set.range (PureShimuraBounds2.M.hCrossIntegral m) ∧ q.2 k ≠ 0) (predicate_bound_at_level (hcLe3 b) 5) () () _ ⟨⟨x, rfl⟩, n⟩).1
  rw [PureShimuraBounds2.Setup6.A_comp_eq_add] at r
  have xs := everyAtom.coordinate_height_transfer.1 Unit _ _ (PureShimuraBounds2.Setup6.hundred_le_lam b) (u _) (PureShimuraBounds2.Setup6.standardProductBasis c) () _ (·.elim) r
  rw [PureShimuraBounds2.Setup6.A_comp_eq_add] at xs
  replace xs : PureShimuraBounds2.M.HasBoundedAlgCoords m (ℱ R) y := PureShimuraBounds2.M.coords_bounded_mono xs hGround2.iter_le_of_le_nine
  exact ⟨y, xs.point2 p hp lt V v, PureShimuraBounds2.M.large_primes_valuation_eq_one (xs.flagWeights_ev k) n p hp lt V v⟩
end PureShimura2.extendLie.ThetaModelValuation
