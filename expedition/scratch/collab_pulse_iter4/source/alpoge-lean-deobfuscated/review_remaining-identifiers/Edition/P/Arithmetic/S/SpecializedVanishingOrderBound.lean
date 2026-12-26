/- Reading edition
Uses conservation of divisor degree under specialization to bound the vanishing order of a
reduced section at a unique branch by the original divisor degree.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain
import P.Arithmetic.G.GeneratedSubringsAndResidueReduction

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V IsLocalRing
open scoped Classical

namespace SpecializedOrderBounds

theorem reduction_order_le_degree {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [hasGraphSizeBound K L] {W : ValuationSubring K}
    {f z : L} (hDegEq22 : ∀ c : Preliminaries5 W f, c.D.degree = ∑ᶠ V ∈ residualTranscendenceLocus W f, (c.E V).degree) (b : GoodReductionData L W)
    (on : b.1 ∈ residualTranscendenceLocus W f) (only : ∀ b' : GoodReductionData L W, b'.1 ∈ residualTranscendenceLocus W f → b'.localizedCoordinateSubring f = b.localizedCoordinateSubring f → b' = b)
    {D : Divisor3 K L} (hz : z ∈ riemannRochSpace D) (v1 : b.1.V.valuation z = 1)
    (hD : ∀ P, localizedCoordinateSubring W f (compositeValuationSubring W P) = b.localizedCoordinateSubring f → D P = 0) : b.2.ord2 (b.1.reduce2 z) ≤ D.degree := by
  have z0 : z ≠ 0 := fun e => by simp [e] at v1
  let c : Preliminaries5 W f :=
    { t := fun O => if O = b.localizedCoordinateSubring f then z⁻¹ else 1
      D := (principalDivisorOfFunction K z).filter fun P => localizedCoordinateSubring W f (compositeValuationSubring W P) = b.localizedCoordinateSubring f
      E := Pi.single b.1 (Finsupp.single b.2 (b.2.ord2 (b.1.reduce2 z)))
      unit := fun b' hbMem41 => by
        split_ifs with e
        · rw [only b' hbMem41 e, map_inv₀, v1, inv_one]
        · exact map_one _
      generic2 := fun P => by
        rw [Finsupp.filter_apply, principal_divisor_apply]
        split_ifs <;> simp [Place2.ord2]
      closed := fun b' hbMem41 => by
        split_ifs with e
        · rw [only b' hbMem41 e, Pi.single_eq_same, Finsupp.single_eq_same, b.1.reduce_inv3 v1]
          simp [Place2.ord2]
        · rw [ResidualTranscendentalValuation.reduce_one4, show b'.2.ord2 1 = 0 by simp [Place2.ord2], neg_zero]
          obtain ⟨V, P⟩ := b
          obtain ⟨V', P'⟩ := b'
          by_cases s : V' = V
          · subst s
            rw [Pi.single_eq_same]
            exact Finsupp.single_eq_of_ne fun e' : P' = P => e (by rw [e'])
          · rw [Pi.single_eq_of_ne s]
            rfl }
  have hDEq : ∀ P, c.D P = if localizedCoordinateSubring W f (compositeValuationSubring W P) = b.localizedCoordinateSubring f then P.ord2 z else 0 := fun P => by
    rw [← principal_divisor_apply]; rfl
  have c1 : c.E b.1 = Finsupp.single b.2 (b.2.ord2 (b.1.reduce2 z)) := by simp only [c, Pi.single_eq_same]
  have c0 : ∀ V ≠ b.1, c.E V = 0 := fun V ne => Pi.single_eq_of_ne ne _
  have deg : c.D.degree = b.2.ord2 (b.1.reduce2 z) := by
    rw [hDegEq22 c, finsum_eq_single _ b.1 fun V ne => by simp [c0 V ne], c1]
    simp [on]
  have le : 0 ≤ D + principalDivisorOfFunction K z - c.D := fun P => by
    have := (mem_riemann_roch_iff_neg_le_order z0).1 hz P
    rw [Finsupp.sub_apply, Finsupp.add_apply, principal_divisor_apply, hDEq, Finsupp.zero_apply]
    split_ifs with e
    · rw [hD P e]
      omega
    · omega
  have nn : 0 ≤ (D + principalDivisorOfFunction K z - c.D).degree := Finset.sum_nonneg fun P _ => le P
  rw [map_sub, map_add, degree_principal_divisor, deg] at nn
  omega

end SpecializedOrderBounds

theorem count_of_goodReductionFiniteness (h : WithMarkedLocalData) : CurveHeightHypotheses.ResidueDegreeBound := fun K L _ _ _ _ _ _ W hW f m Q ν hzMem i _ _ hz v1 hD =>
  SpecializedOrderBounds.reduction_order_le_degree (h.exact K L W hW f m Q ν).2.2.1 _ (ν.memCover i) (h.hExistsPoint K L W hW f m Q ν hzMem i).2.1 hz v1 hD

end ArithmeticCore.Pipeline.CurveHeightHypotheses
