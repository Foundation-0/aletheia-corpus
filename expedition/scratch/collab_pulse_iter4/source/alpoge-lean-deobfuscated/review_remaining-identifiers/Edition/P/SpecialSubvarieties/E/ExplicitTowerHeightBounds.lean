/- Reading edition
Shows a flag weight condition implies a height bound and derives bounded representations
from local inputs for the explicit tower.
-/

import P.SpecialSubvarieties.F.FactorialAndAckermannEstimates

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsProductDecomp
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S MvPolynomial
open MixedShimura3 hiding LayeredIndex
open Siegel2 (CoordinateFamily LayeredIndex SymplecticIndex siegelProof thetaConstantAtLevel GradingRep admissibleFamilies)
open MixedShimura2 (co siegelBlockMatrices hSignSq tau2 PreservesUpper UpperIndex)
open GrowthBounds (E Le ScaleAtLeast65536 le_E_succ_of_Le le_E_one_of_Le le_E_of_le)
open PureShimuraBounds2.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))}

theorem height_of_polynomial_bound {q : ℚ} (h : PureShimuraBounds2.flagWeightsSatisfy R q) : PureShimuraBounds2.HeightAtMost2 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, PureShimuraBounds2.K.EqualityExpansion.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := PureShimuraBounds2.K.EqualityExpansion.inv2 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ PureShimuraBounds2.K.EqualityExpansion.den p1 c' e']
theorem sum_inclusion_projection (li : BoundedGeneralizedInverse) : ScaledBoundStatement := fun n D μ₀ h₀ g r B 𝔲 e R ⟨hScaleChain, hGraph, hSubAdd, sα, hRhoSpec, _⟩ => by
  obtain ⟨hCore, sd, -⟩ : PureShimuraBounds2.isBoundedDatum B.D R := hSubAdd.1
  replace hCore : ScaleAtLeast65536 R := hCore
  refine ⟨le_E_of_le 3 hScaleChain.1, le_E_of_le 3 (le_add_self.trans hGraph), fun i p p' => heightAtMost_mono (height_of_polynomial_bound (hRhoSpec i p p')) (GrowthBounds.le_E 3 R), fun t h A hBound b i => ?_⟩
  have cd : Fintype.card ((SymplecticIndex (g + r) × SymplecticIndex (g + r)) ⊕ Fin B.D.n) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact le_E_one_of_Le hCore (.add (.mul (.add (.pairSub hGraph) (.pairSub hGraph)) (.add (.pairSub hGraph) (.pairSub hGraph))) (.pairSub sd.1))
  obtain ⟨Q, hQ, ht⟩ := li _ _ _ (fromRows (of fun p i => e.ρ (Pi.single i 1) p.1 p.2) e.α) (hCore.E 1) cd
    ((Fintype.card_fin n).trans_le (le_E_of_le 1 hScaleChain.1)) (by
      rintro (p | p) j
      exacts [heightAtMost_mono (height_of_polynomial_bound (hRhoSpec j p.1 p.2)) (GrowthBounds.le_E 1 R), heightAtMost_mono (height_of_polynomial_bound (sα p j)) (GrowthBounds.le_E 1 R)])
  generalize hP : fromRows (of fun (p : SymplecticIndex (g + r) × SymplecticIndex (g + r)) i => e.ρ (Pi.single i 1) p.1 p.2) e.α = P at hQ
  have inj : ∀ x, P *ᵥ x = 0 → x = 0 := fun x z => by
    subst hP
    refine e.inj.2.1 x (Matrix.ext fun p p' => Eq.trans ?_ (congrFun z (.inl (p, p')))) (funext fun j => congrFun z (.inr j))
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  have hQPInv : Q * P = 1 := matrix_ext_of_mul_vec fun v => sub_eq_zero.1 (inj _ (by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hQ, one_mulVec, sub_self]))
  have hEntryBound : ∀ p, |(hqMem3 ℝ P *ᵥ t) p| ≤ A := by
    subst hP
    rintro (p | p)
    · simpa [hqMem3, mulVec, dotProduct, mul_comm] using b p.1 p.2
    · have := congrFun (PeriodFrames.alpha_vanishes_on_positive_grade e (k := 1) (map_mem_grade ofRealHom h)) p
      refine (abs_eq_zero.2 (ofReal_eq_zero.1 ?_)).trans_le hBound
      simpa [hqMem3, mulVec, dotProduct] using this
  rw [← one_mulVec t, ← show hqMem3 ℝ (1 : SquareMatrix n ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, ← hQPInv, ratCastMatrix_mul2, ← mulVec_mulVec]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((E 2 R : ℝ) * A) fun p _ => ?_).trans ?_)
  · rw [abs_mul]
    refine mul_le_mul ?_ (hEntryBound p) (abs_nonneg _) (Nat.cast_nonneg _)
    have := abs_le_of_heightAtMost (ht i p)
    rw [GrowthBounds.E_comp] at this
    exact show |((Q i p : ℚ) : ℝ)| ≤ E 2 R by exact_mod_cast this
  · rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_E_succ_of_Le hCore (.mul (.pairSub (GrowthBounds.up cd)) (.pairSub le_rfl)))) hBound
end ShimuraComponentBounds.IsProductDecomp
