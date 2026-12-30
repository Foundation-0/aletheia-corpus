import GaussianModel.AbcAndZeta.Model.Gaussian.Model.OfDegree
import GaussianModel.AbcAndZeta.Model.Gaussian.ProductFormula.LocalDegree

open Filter Discrete

namespace Gaussian

open GaussianRank RankFamily in
theorem exists_isLocalDegreeFamily (K : Type) [Field K] [NumberField K] :
    ∃ J Δ, IsLocalDegreeFamily (K := K) J Δ := by
  obtain ⟨μ, hμ, invariant, slack_nonneg⟩ := exists_isGeneralizedLimit_hadamardSlack_nonneg K
  refine ⟨meanDilationSlope μ scale rank, fun 𝔭 => meanDilationSlope μ scale (·.rankAt 𝔭), {
    toIsGaussianDegree := isGaussianDegree_meanDilationSlope hμ tendsto_comap
      (isConvexDegree_meanDilationSlope hμ tendsto_scale _ invariant fun _ _ => ⟨rfl, rfl⟩)
    isConvexDegree 𝔭 :=
      isConvexDegree_meanDilationSlope hμ tendsto_scale _ invariant fun _ _ => ⟨rfl, rfl⟩
    hasOrderGE 𝔭 a := congrArg μ (funext (·.hasOrderGE 𝔭 a))
    le 𝔭 _ _ _ _ v hv p :=
      hμ.mono (boundedAtFilter_defect 𝔭 p hv) (.of_forall (·.dilationSlope_le 𝔭 v p))
    sum_defect_le P _ _ _ _ v hv p := ?hadamard }⟩
  case hadamard => simpa [hadamardSlack, defect, hμ.map_const, mul_sub] using! slack_nonneg P hv p

end Gaussian
