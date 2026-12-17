/- Reading edition
Compares the sum of two height scores with the scores of the join and meet.
Local height and Gram pairing errors are bounded by the local join defect. For
the combined rational score χ this gives χ(S) + χ(T) − 4 ≤ χ(S ⊔ T) + χ(S ⊓ T).
-/

module
public import P.AuxiliaryBounds.L.LocalPointScoreFunction
public import P.ZeroEstimates.S.StepFunctionGramSlopeBounds
public import P.AuxiliaryBounds.F.FiniteLocalJoinDefects
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.ZeroEstimates.F.FrobeniusLiftLatticePreservation
public import P.Auxiliary.H.HeightFunctionsOnClosedSystems
public import P.Auxiliary.F.FiltrationPairingAndOpposites

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field.HeightScores
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

namespace Submodularity2

theorem heightAt_add_sub_localJoinDefect_le_sup_add_inf (ν : h.LocalPointData) (p : Place2 L) {S S' : h.W.M.Sub Unit} (hS : h.W.Generated S) (hS' : h.W.Generated S') :
    (h.stageFactor p).T.heightAt ((h.stageFactor p).placeImage S) (ν.n p).pt.1 + (h.stageFactor p).T.heightAt ((h.stageFactor p).placeImage S') (ν.n p).pt.1 -
        ((h.matrixBlock p).localJoinDefect S S').toReal ≤
      (h.stageFactor p).T.heightAt ((h.stageFactor p).placeImage (S ⊔ S')) (ν.n p).pt.1 +
        (h.stageFactor p).T.heightAt ((h.stageFactor p).placeImage (S ⊓ S')) (ν.n p).pt.1 := by
  have hfin := JoinDefectFiniteness.localJoinDefect_ne_top h S S' hS hS' p
  have hFrobeniusLiftInf : (h.stageFactor p).placeImage (S ⊓ S') = (h.stageFactor p).placeImage S ⊓ (h.stageFactor p).placeImage S' := (h.matrixBlock p).lift_inf2 S S'
  rw [hFrobeniusLiftInf]
  exact Closed2.heightAt_submodular ((h.matrixBlock p).pure2 S).1 ((h.matrixBlock p).pure2 S').1 ((h.matrixBlock p).pure2 (S ⊔ S')).1
    (sup_le ((h.matrixBlock p).placeImage.mono le_sup_left) ((h.matrixBlock p).placeImage.mono le_sup_right)) hfin (ν.n p).pt.2

theorem reduction_sup_defect_le (p : Place2 L) {S S' : h.W.M.Sub Unit} (hS : h.W.Generated S) (hS' : h.W.Generated S') :
    val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') ≤
      ((h.matrixBlock p).localJoinDefect S S').toReal := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hc := (h.res p).mapImage (toCoordPolynomial (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1)) (S.blockSum S')
  rw [JoinDefectFiniteness.toF_fromCols_one_one, JoinDefectFiniteness.blockSum_map_fromCols_eq_sup, (h.res p).red_add,
    JoinDefectFiniteness.map_fromCols_one_one, JoinDefectFiniteness.blockSum_map_fromCols_eq_sup, ← JoinDefectFiniteness.localJoinDefect_eq_tau_fromCols] at hc
  have ht := ENNReal.toReal_mono (JoinDefectFiniteness.localJoinDefect_ne_top h S S' hS hS' p) hc
  rw [FiniteRankModel.rel_toReal] at ht
  unfold ValuedLattice.rel at ht
  rw [inf_eq_right.2 hA1] at ht
  exact ht

theorem gram_sup_inf_sub_local_defect_le (p : Place2 L) (u : (h.A.res p.1.P).M.F) (lo : ℝ) (hlo : u.step lo = ⊤)
    (hhi : ∀ a, lo + 1 < a → u.step a = ⊥) {S S' : h.W.M.Sub Unit} (hS : h.W.Generated S) (hS' : h.W.Generated S') :
    pairing2 (Filtration2.indicator2 ((h.res p).red S)) u + pairing2 (Filtration2.indicator2 ((h.res p).red S')) u - ((h.matrixBlock p).localJoinDefect S S').toReal ≤
      pairing2 (Filtration2.indicator2 ((h.res p).red (S ⊔ S'))) u + pairing2 (Filtration2.indicator2 ((h.res p).red (S ⊓ S'))) u := by
  have hA1 : (h.res p).red S ⊔ (h.res p).red S' ≤ (h.res p).red (S ⊔ S') :=
    sup_le ((h.res p).red.mono le_sup_left) ((h.res p).red.mono le_sup_right)
  have hA2 : (h.res p).red (S ⊓ S') ≤ (h.res p).red S ⊓ (h.res p).red S' :=
    le_inf ((h.res p).red.mono inf_le_left) ((h.res p).red.mono inf_le_right)
  obtain ⟨hLowerEndpoint, -⟩ := gram_diff_bounds_of_step_range u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA1
  obtain ⟨-, hUpperEndpoint⟩ := gram_diff_bounds_of_step_range u (lo := lo) (hi := lo + 1) (by linarith) hlo hhi hA2
  have hReducedPairComparison := Filtration2.inner_indicator_supermodular u ((h.res p).red S) ((h.res p).red S')
  have m1 := ValuedLattice.val_sup_add_val_inf2 ((h.res p).red S) ((h.res p).red S')
  have hSupInfValSum : val ((h.res p).red (S ⊔ S')) + val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red S) + val ((h.res p).red S') := by
    simp only [FiniteRankModel.val_eq_dim, (h.res p).dim_red]
    exact FiniteRankModel.dim_sup_add_dim_inf S S'
  have hγ := reduction_sup_defect_le h p hS hS'
  have hd : val ((h.res p).red S ⊓ (h.res p).red S') - val ((h.res p).red (S ⊓ S')) =
      val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S') := by linarith
  rw [hd] at hUpperEndpoint
  have e : (lo + 1) * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) =
      lo * (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) +
        (val ((h.res p).red (S ⊔ S')) - val ((h.res p).red S ⊔ (h.res p).red S')) := by ring
  linarith

end Submodularity2

theorem ratIndicator_add_sub_four_le_sup_add_inf (ν : h.LocalPointData) (s : Finset (Place2 L)) (u : ∀ p : Place2 L, (h.A.res p.1.P).M.F)
    (hs : ∀ p ∈ s, ∀ q ∈ ν.supp, p.1.P ≠ q.1.P) (lo : Place2 L → ℝ)
    (hlo : ∀ p, (u p).step (lo p) = ⊤) (hhi : ∀ p a, lo p + 1 < a → (u p).step a = ⊥)
    (hFirstMomentZero9 : ∀ p, (u p).mean2 = 0) {S S' : h.W.M.Sub Unit} (hS : h.W.Generated S) (hS' : h.W.Generated S') :
    ratIndicator h ν s u S + ratIndicator h ν s u S' - 4 ≤ ratIndicator h ν s u (S ⊔ S') + ratIndicator h ν s u (S ⊓ S') := by
  classical
  have hw : ∀ p : Place2 L, 0 ≤ h.logPrimeWeight p := fun p => by
    show 0 ≤ Real.log (p.1.P : ℕ) / Fintype.card h.D
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hdisj : Disjoint ν.supp s := by
    rw [Finset.disjoint_left]
    intro p hp hps
    exact hs p hps p hp rfl
  have hSubmodSum := LocalExpansionData.score_join_meet_local_defect h S S' hS hS' (ν.supp ∪ s)
  rw [Finset.sum_union hdisj] at hSubmodSum
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at hSubmodSum
  have h1 : ∑ p ∈ ν.supp, (h.logPrimeWeight p * (h.stageFactor p).T.heightAt ((h.stageFactor p).placeImage S) (ν.n p).pt.1 +
        h.logPrimeWeight p * (h.stageFactor p).T.heightAt ((h.stageFactor p).placeImage S') (ν.n p).pt.1) ≤
      ∑ p ∈ ν.supp, (h.logPrimeWeight p * (h.stageFactor p).T.heightAt ((h.stageFactor p).placeImage (S ⊔ S')) (ν.n p).pt.1 +
        h.logPrimeWeight p * (h.stageFactor p).T.heightAt ((h.stageFactor p).placeImage (S ⊓ S')) (ν.n p).pt.1 +
        h.logPrimeWeight p * ((h.matrixBlock p).localJoinDefect S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (Submodularity2.heightAt_add_sub_localJoinDefect_le_sup_add_inf h ν p hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  have h2 : ∑ p ∈ s, (h.logPrimeWeight p * pairing2 (Filtration2.indicator2 ((h.res p).red S)) (u p) +
        h.logPrimeWeight p * pairing2 (Filtration2.indicator2 ((h.res p).red S')) (u p)) ≤
      ∑ p ∈ s, (h.logPrimeWeight p * pairing2 (Filtration2.indicator2 ((h.res p).red (S ⊔ S'))) (u p) +
        h.logPrimeWeight p * pairing2 (Filtration2.indicator2 ((h.res p).red (S ⊓ S'))) (u p) +
        h.logPrimeWeight p * ((h.matrixBlock p).localJoinDefect S S').toReal) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have k := mul_le_mul_of_nonneg_left (Submodularity2.gram_sup_inf_sub_local_defect_le h p (u p) (lo p) (hlo p) (hhi p) hS hS') (hw p)
    simp only [mul_add, mul_sub] at k
    linarith
  simp only [Finset.sum_add_distrib] at h1 h2
  unfold ratIndicator
  linarith

end ZeroEstimates.Field.HeightScores
