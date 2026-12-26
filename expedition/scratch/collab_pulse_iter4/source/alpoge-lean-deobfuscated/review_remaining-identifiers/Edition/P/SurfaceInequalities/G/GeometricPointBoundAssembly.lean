/- Reading edition
Assembles the geometric-point property from trace pairing with derivations, local drop
bounds, threshold characterizations, tangent data, row scheduling and the volume axioms.
The genus is at least two.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem geometric_point_of_estimates : GeometricPointStep := by
  intro k no selectByKeyOrder lc fb ce ta rowSchedule transferHeight S Ω F _ _ _ _ D hD L _ _ t n' p hB hn htan hs
  have hg : 2 ≤ genus2 Ω F := hD.genus2 ▸ hD.low.1
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  obtain ⟨h1, h2⟩ := selectByKeyOrder Ω F D.X S.s D.b hD.branch
  choose ξ hξ using fun a => h1 (D.u a)
  obtain ⟨d, hd, hd'⟩ := rowSchedule L Ω t hB
  obtain ⟨a, ⟨ha, -⟩, -⟩ := (k.pairing Ω F D.X).1 d 0
  obtain ⟨c, hc⟩ := (ta Ω S.s S.r n' p D.b D.u).1 htan d
  have hka : C.twelveLambdaSubMeanDelta ≤ mean2 fun β : NormalizedPlace L t => D.toAuxiliaryCoordinates.cappedLocalBound (valuationToAbsoluteValue β.1) := by
    refine fb L Ω F t hB hg C S.r ξ d a hd hd' ha ?_ _ hs ?_
    · rw [hC]
      intro η hη h0
      have : pair2 D.X D.b (fun i => d (D.b i)) η = ∑ a, c a * pair2 D.X D.b (D.u a) η := by
        simp only [pair2, hc, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h2 d a ha η hη, this, Finset.sum_eq_zero fun a _ => by rw [← hξ a η hη, h0, mul_zero], neg_zero]
    · rw [hC]
      intro β
      rcases min_choice ((2 * S.g - 2) * logSupDividedDifferenceDet (valuationToAbsoluteValue β.1) D.toAuxiliaryCoordinates.b D.toAuxiliaryCoordinates.u S.r) (⨅ ν, D.toAuxiliaryCoordinates.localBranchBound (valuationToAbsoluteValue β.1) ν) with h | h
      · have := lc L Ω F t hB D.X β hg S.s D.b hD.branch S.r D.u ξ hξ
        rw [hD.genus2] at this
        rw [AuxiliaryCoordinates2.cappedLocalBound, h]
        exact this
      · have : Nonempty (Fin S.g) := ⟨⟨0, by have := hD.low.1; omega⟩⟩
        obtain ⟨ν, hν⟩ := exists_eq_ciInf_of_finite (f := fun ν => D.toAuxiliaryCoordinates.localBranchBound (valuationToAbsoluteValue β.1) ν)
        have := hB.char
        have hu : valuationToAbsoluteValue β.1 (S.L.factorial : Ω) = 1 := by
          have := β.2.1 (S.L.factorial : L) (Nat.cast_ne_zero.mpr S.L.factorial_ne_zero)
          rw [map_natCast] at this
          simp [mollify_apply, this]
        obtain ⟨c1, c2, hC12, -⟩ := ce S Ω F D hD (valuationToAbsoluteValue β.1) (mollify_isNonarchimedean _) hu ν
        rw [AuxiliaryCoordinates2.cappedLocalBound, h, ← hν]
        exact hn L Ω F t hB D.X β hg S.s D.b hD.branch hD.genus2 S.r ν D.u ξ (D.G ν) (D.q ν) _ _ c1 c2 hξ hC12
  have hm : (2 : ℤ) ≤ S.m := by exact_mod_cast hD.low.2.2.2
  obtain ⟨v1, v2⟩ := transferHeight L Ω F t hB hg C S.s S.L' S.m S.M' _ D.b D.Q' D.f (hC ▸ hD.branch) (by omega)
    (hC ▸ hD.vanishing_weights.2.1) (hC ▸ hD.progressionPlaces.2.1) (hC ▸ hD.basis.1) (k.elimination4 L Ω F t hB hg C _ hm).1
    (fun β => D.toAuxiliaryCoordinates.determinantNorm (valuationToAbsoluteValue β.1)) fun β => by rw [hC]; rfl
  obtain ⟨n1, hn1, -⟩ := no L Ω F t hB hg C
  obtain ⟨hTransferFst, hTransferSnd⟩ := transferHeight L Ω F t hB hg C S.s S.L₁ 1 S.M₁ _ D.b D.Q₁ D.f₁ (hC ▸ hD.branch) one_pos
    (hC ▸ hD.vanishing_weights.2.2) (hC ▸ hD.progressionPlaces.2.2) (hC ▸ hD.basis.2) n1 (fun β => D.toAuxiliaryCoordinates.baseVolume (valuationToAbsoluteValue β.1)) fun β => by rw [hC]; rfl
  have mu := (k.extension10 L Ω F t hB hg C).2.2 _ hm
  have hMean := k.degreeSub.mean L Ω t hB
  set x : ℝ := S.m * (S.m - 1) / 2 with hx
  have s1 : IsAdmissiblePlaceFunction (x • fun β : NormalizedPlace L t => D.toAuxiliaryCoordinates.cappedLocalBound (valuationToAbsoluteValue β.1)) := hMean.map₂ (fun a _ => x * a) _ _ (by simp) hs hs
  have s2 : IsAdmissiblePlaceFunction ((-1 : ℝ) • fun β : NormalizedPlace L t => D.toAuxiliaryCoordinates.baseVolume (valuationToAbsoluteValue β.1)) :=
    hMean.map₂ (fun a _ => -1 * a) _ _ (by simp) hTransferFst hTransferFst
  have hAffineComb : IsAdmissiblePlaceFunction ((x • fun β : NormalizedPlace L t => D.toAuxiliaryCoordinates.cappedLocalBound (valuationToAbsoluteValue β.1)) + fun β => D.toAuxiliaryCoordinates.determinantNorm (valuationToAbsoluteValue β.1)) :=
    hMean.map₂ (fun a b => a + b) _ _ (by simp) s1 v1
  have e : (fun β : NormalizedPlace L t => D.toAuxiliaryCoordinates.localDetVolumeTerm (valuationToAbsoluteValue β.1)) = ((x • fun β : NormalizedPlace L t => D.toAuxiliaryCoordinates.cappedLocalBound (valuationToAbsoluteValue β.1)) +
      fun β => D.toAuxiliaryCoordinates.determinantNorm (valuationToAbsoluteValue β.1)) + (-1 : ℝ) • fun β : NormalizedPlace L t => D.toAuxiliaryCoordinates.baseVolume (valuationToAbsoluteValue β.1) := by
    funext β
    simp only [AuxiliaryCoordinates2.localDetVolumeTerm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hx0 : 0 ≤ x := by
    have : (2 : ℝ) ≤ S.m := by exact_mod_cast hm
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) two_pos.le
  rw [e, hMean.linear2.add _ _ hAffineComb s2, hMean.linear2.add _ _ s1 v1, hMean.linear2.smul _ _ hs, hMean.linear2.smul _ _ hTransferFst, v2, hTransferSnd, mu,
    Nat.cast_one, hn1]
  push_cast
  have := mul_le_mul_of_nonneg_left hka hx0
  rw [← hx]
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
