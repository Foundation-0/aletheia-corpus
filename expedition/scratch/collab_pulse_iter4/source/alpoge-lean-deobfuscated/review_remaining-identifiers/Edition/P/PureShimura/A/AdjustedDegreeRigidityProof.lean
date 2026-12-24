/- Reading edition
Proves the rigidity statement for adjusted degree relations, giving cross-multiplication
identities and showing self relations with a unit pairing are trivial, using a
separability witness for étale maps.
-/

import P.PureShimura.C.CongruenceLevelDichotomy
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.E.EnvironmentLevelStructuralStatements
import P.PureShimura.L.LargePrimeQuantifierCombinators
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix LatticeModel LatticeModel.K LatticeModel.A Datum2
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex ThetaRatioCoordinates)
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {M L L' : ℕ} {α : SquareMatrix D.n ℚ} {κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
  {y : Vec2 D.n ℝ} {γ : IntGL D.n}
theorem adjusted_degree_rigidity (hEtaleIdempotent : EtaleDiagonalIdempotent) : AdjustedDegreeRigidity := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( forAllLargePrimesEnv_of_forall fun D 𝒞 p _ e _ h3 M c a m A _ j pa κ k => by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨fun b _ x x' g i f i' f' P o o' r r' => sub_eq_zero.1 (eq_zero_of_dvd_all_pow pa fun n => ?_), ?_⟩
  · have := P n (X (.inl (f r)) * X (.inr (.inl (f' r'))) - X (.inl (f r')) * X (.inr (.inl (f' r)))) fun α y ξ baseHom2 Γ _ t => by
      obtain ⟨γ, g, rfl⟩ := norm_le_max h3 l k t
      obtain ⟨-, -, E, E', u, u', -⟩ := t
      simp [val, cross_ratio_eq g o o' u (mulVec_castInt_eq γ y ▸ u') r r']
    simpa [val] using this
  obtain ⟨n, u, u', h, s⟩ := exists_partition_dichotomy hEtaleIdempotent h3 c m
  refine ⟨n, u, u', h, fun x x' g P v _ => ?_⟩
  have key : ∀ G, (∀ ξ, congruentModAwayFromP (3 * M) κ 1 → val e a a e.ι ξ ξ 1 G = 0) → val e a a j x x' g G = 0 := fun G w => eq_zero_of_dvd_all_pow pa fun i => by
    have q : ∀ (B : Type) [CommRing B] (j : e.W →+* B) x x' g, val e a a j x x' g
        ((∑ l, X (.inl (u l)) * X (.inr (.inl (u' l)))) ^ i * G) = (∑ l, x (u l) * x' (u' l)) ^ i * val e a a j x x' g G :=
      fun B _ j x x' g => by simp [val, MvPolynomial.eval₂_sum]
    refine (v.pow i).dvd_mul_left.1 (q A j x x' g ▸ P i _ fun α y ξ baseHom2 Γ _ t => ?_)
    obtain ⟨γ, g, rfl⟩ := norm_le_max h3 l k t
    obtain ⟨-, t, E, E', o, o', z⟩ := t
    rw [q]
    obtain d | ⟨g', rfl, d⟩ := s γ g ξ baseHom2 y E E' o (mulVec_castInt_eq γ y ▸ o')
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    obtain rfl : Γ = 1 := Matrix.map_injective e.w.V.subtype_injective (left_cancel_of_onChart o (by
      beta_reduce
      rw [← z, d, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, mul_zero, pow_zero, one_smul]))
    rw [w ξ (sameValueAt_trans (sameValueAt_symm t) (congruent_one_of_mem_congruence g' fact_prime)), mul_zero]
    exact dvd_zero _
  refine ⟨RingHom.ext fun r => sub_eq_zero.1 ?_, Matrix.ext fun i i' => sub_eq_zero.1 ?_, by_contra fun z => ?_⟩
  · have := key (X (.inl r) - X (.inr (.inl r))) fun _ _ => by simp [val]
    rwa [val, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at this
  · have := key (X (.inr (.inr (i, i'))) - if i = i' then 1 else 0) fun _ _ => by by_cases z : i = i' <;> simp [val, one_apply, z]
    by_cases z : i = i' <;> simpa [val, one_apply, z] using this
  · simpa [val] using key 1 fun _ w => (z w).elim)
end PureShimura2.FrobeniusChartsAndTransfer
