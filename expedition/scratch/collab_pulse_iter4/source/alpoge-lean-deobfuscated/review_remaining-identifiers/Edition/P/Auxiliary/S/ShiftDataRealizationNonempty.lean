/- Reading edition
Proves nonnegativity of the rate function of shift data and constructs a realization by an
ultrafilter limit of finite approximate models.
-/

module
public import P.Auxiliary.S.ShiftDataAndRealizationsPart2
import P.Auxiliary.R.RealizingGradedRanksByDimensionModels

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace ShiftData
variable {T : Type} [Preorder T] (τ : ShiftData T)

theorem r_nonneg (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l :=
  GradedRankModels.r_nonneg τ φ v l

theorem realization_nonempty : Nonempty τ.Realization2 := by
  classical
  choose M U mono val using fun i : Finset T × ℝ => GradedRankModels.exists_model_realizing_rank τ i.1 i.2
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset T × ℝ))
  have hEventuallyGe : ∀ a, ∀ᶠ i in (𝒰 : Filter (Finset T × ℝ)), a ≤ i := fun a =>
    Ultrafilter.of_le _ (eventually_ge_atTop a)
  obtain ⟨N, ψ, -, lim⟩ := FiniteRankModel.exists_strict_limit_rel 𝒰 (fun i => (M i).toMeasuredSystem)
    ⟨fun k : ℕ => {i | (k : ℝ) ≤ i.2}, fun k => (hEventuallyGe (∅, k)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun i hi => (exists_nat_gt i.2).elim fun k hk =>
        absurd (Set.mem_iInter.1 hi k) (not_le.2 hk)⟩
  refine ⟨⟨N, fun t => ψ.app Unit (SubmoduleModel.piSub fun i => U i t),
    fun a b h => ψ.mono (SubmoduleModel.piSub_le_iff.2 fun i => mono i h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← GradedRankModels.app_span ψ v (fun k => SubmoduleModel.piSub fun i => U i (l k)), GradedRankModels.span_pi_sub, ← ψ.app_pow,
    GradedRankModels.pi_sub_pow]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  refine (hEventuallyGe (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), φ)).mono fun i h => ?_
  have hs : _ ⊆ i.1 := h.1
  refine (val i φ h.2 v l (hs (Finset.mem_insert_self _ _)) fun k => hs ?_).symm
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem l (Finset.mem_univ k))
end ShiftData

end AuxiliaryTheory
