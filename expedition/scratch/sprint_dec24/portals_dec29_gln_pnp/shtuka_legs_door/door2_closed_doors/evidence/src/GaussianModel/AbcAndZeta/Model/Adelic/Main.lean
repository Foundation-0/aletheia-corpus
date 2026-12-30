import GaussianModel.AbcAndZeta.Model.Adelic.Defs
import GaussianModel.AbcAndZeta.Model.Adelic.Lattices.Hadamard
import GaussianModel.AbcAndZeta.Model.Adelic.Degree.Existence

open Discrete
open scoped NNReal

variable {K : Type} [Field K] [NumberField K]

theorem Gaussian.IsLocalDegreeFamily.exists_isVarianceNormalized {J Δ}
    (h : IsLocalDegreeFamily (K := K) J Δ) :
    ∃ c : ℝ≥0, NeZero c ∧ (h.model.dilate c).IsVarianceNormalized := by
  let ξ : Site →₀ ℝ := .indicator {(2, 0)} fun _ _ => 1
  let x := PartitionProfile.ofCoeffs ξ
  have variance : siteVariance ξ = Real.log 2 := by
    simp [ξ, siteVariance, Finsupp.indicator_singleton]
  have pos : 0 < ‖h.model.filtration x‖ ^ 2 := by
    rw [← h.toRays.norm_mapFiltration, h.toRays_filtration, ← one_smul LocalPerm x]
    linarith [h.variance_le 1 ξ, Real.log_pos one_lt_two]
  have ratio : 0 < Real.log 2 / ‖h.model.filtration x‖ ^ 2 := by positivity
  refine ⟨.mk _ (Real.sqrt_nonneg _), ⟨NNReal.coe_ne_zero.1 (Real.sqrt_pos.2 ratio).ne'⟩, ⟨?_⟩⟩
  show ‖h.model.filtration (_ • x)‖ ^ 2 = _
  rw [h.model.filtration_nnreal_smul, EuclideanCone.norm_smul, mul_pow, NNReal.coe_mk,
    Real.sq_sqrt ratio.le, div_mul_cancel₀ _ pos.ne']

variable (K) in
theorem AdelicModel.nonempty : Nonempty (AdelicModel K) := by
  obtain ⟨J, Δ, h⟩ := Gaussian.exists_isLocalDegreeFamily K
  obtain ⟨c, _, _⟩ := h.exists_isVarianceNormalized
  let G := h.model.dilate c
  let L : GlobalLattices G.action := h.localLattices
  have hadamard : L.HadamardBound (Set.range G.step) :=
    h.model.range_step_dilate c ▸ h.hadamardBound
  obtain ⟨degree, invariant⟩ := hadamard.exists_invariant_subspaceHeight
  have steps (𝔭 ζ a) : (L 𝔭).lattice ((G.filtration (.ofCoeffs ζ)).step a) =
      (h.isConvexDegree 𝔭).stepLattice (Gaussian.frame 1 (c • ζ, -a)) := by
    simpa [GaussianModel.step, Gaussian.frame, PartitionProfile.ofCoeffs_smul] using!
      congrArg (·.1) (h.localLattices_step 𝔭 (c • .ofCoeffs ζ, -a))
  exact ⟨{
    toGaussianModel := G
    lattices := L
    lattice_step_mem_uIcc 𝔭 ξ η a b := by
      simp only [steps, smul_add, neg_add]
      exact (h.isConvexDegree 𝔭).stepLattice_add_mem_uIcc 1 (c • ξ, -a) (c • η, -b) 1
    degree
    deg_action := invariant }⟩
