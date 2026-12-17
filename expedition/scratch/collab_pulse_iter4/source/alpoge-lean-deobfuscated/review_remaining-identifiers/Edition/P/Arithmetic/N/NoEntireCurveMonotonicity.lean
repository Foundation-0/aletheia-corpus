/- Reading edition
Pass the absence of nonconstant entire curves to subsets.
Apply the valuative and general transfer hypotheses to
the cone and its function field to obtain the height gap.
-/

import P.Arithmetic.P.ProjectiveHeightReductionCriteria
import P.Arithmetic.C.ConeVarietyHyperbolicGeneralCase

noncomputable section

namespace ArithmeticCore.ProjectiveHeights2

open MvPolynomial ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Hyperbolic2

theorem no_entire_curve_of_subset {N : ℕ} {S S' : Set (ComplexVec N)} (hS : S' ⊆ S) (h : NoEntireCurve2 S) :
    NoEntireCurve2 S' :=
  fun f hf hImageMem => h f hf fun z => hS (hImageMem z)

theorem height_gap_of_inputs : noEntireCurveSearchReduction := by
  intro hStage2 hEstimates k _ N S y b hS hb hy
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.pos; omega⟩
  obtain ⟨n, s, hs⟩ := SearchHeights2.HyperbolicGeneralCaseStep.exists_trdeg_adjoin k y
  have hV : HasTrdeg2 k (SearchHeights2.HyperbolicGeneralCaseStep.coneVariety k hb).functionField2 n :=
    ⟨_, (SearchHeights2.HyperbolicGeneralCaseStep.functionFieldEquivAdjoin hb).symm.isTranscendenceBasis hs⟩
  have hG : 0 < n → HasValuativeForms k (SearchHeights2.HyperbolicGeneralCaseStep.coneVariety k hb).functionField2 n :=
    fun hnPos => hStage2 k (SearchHeights2.HyperbolicGeneralCaseStep.coneVariety k hb) n hnPos hV
      (no_entire_curve_of_subset (fun x hx => hy x hx.1 fun _ f hf hfy =>
        hx.2 f (SearchHeights2.HyperbolicGeneralCaseStep.mem_ker_cone_of_homogeneous_root k y hf hfy)) hS)
  exact hEstimates.2 _ _ (SearchHeights2.HyperbolicGeneralCaseStep.functionFieldEquivAdjoin hb).toRingEquiv (hEstimates.1 k _ n hV hG)

end ArithmeticCore.ProjectiveHeights2
