module

public import AbcConjecture.Foundations.Places.LiftLimit.Laws

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.LiftLimit
open LeveledPartitionParty HCone

variable {N : Type} [Alphabet N] [DecidableEq N] (m : ModelOn N) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {I : Finset N} {s : Sys N ρ κ}

theorem joinDeg_up_le (hs : s.Valid LeveledPartitionParty.Chain) (on : s.IsSystemOn I) (η : ℝ≥0) :
    joinDeg m.F (up η I s) ≤ joinDeg m.F s := by
  have mean := (m.rep.mean_eq isLeveledPartitionPartyClass_chain m.isModel (chain_F (I := I) le_rfl)).1
  have fall := antitone_joinDegree_smul_box m.mass hs.2 mean (fun i => m.F (s.x i)) s.β (zero_le (a := η))
  simp only [HCone.zero_smul, zero_box, ← fun i => m.F_lift (hs.1 i) (on i)] at fall
  rwa [joinDeg_eq, joinDeg_eq]

structure From (ϱ₀ : ℝ) (I : Finset N) {κ : Type} (x : κ → LeveledPartitionParty N) : Prop where
  nonneg : 0 ≤ ϱ₀
  on : ∀ i, (x i).IsOn I
  chain : ∀ ϱ, ϱ₀ ≤ ϱ → ∀ i, ((x i).lift ϱ I).Chain

theorem exists_from {κ : Type} [Finite κ] {x : κ → LeveledPartitionParty N} (on : ∀ i, (x i).IsOn I) : ∃ ϱ₀, From ϱ₀ I x :=
  let ⟨ϱ₀, h⟩ := eventually_atTop.1
    ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (on i).eventually_chain_lift))
  ⟨ϱ₀, (h ϱ₀ le_rfl).1, on, fun ϱ hϱ => (h ϱ hϱ).2⟩

theorem antitoneOn_joinDeg {ϱ₀ : ℝ} (h : From ϱ₀ I s.x) (hv : HasUnits s.v) :
    AntitoneOn (fun ϱ => joinDeg m.F (up ϱ I s)) (Set.Ici ϱ₀) := fun ϱ hϱ σ _ le => by
  have fall := joinDeg_up_le m (s := up ϱ I s) ⟨h.chain ϱ hϱ, hv⟩ (fun i => (h.on i).lift (h.nonneg.trans hϱ))
    (σ - ϱ).toNNReal
  simpa only [Sys.mapLeveledPartitionParty, fun i => (h.on i).lift_lift, Real.coe_toNNReal _ (sub_nonneg.2 le), add_sub_cancel]
    using fall

variable {m} {f : SysFun N}

theorem exists_bounds (hf : Under LeveledPartitionParty.Chain (joinDeg m.F) f) {ϱ₀ : ℝ} (h : From ϱ₀ I s.x) (hv : HasUnits s.v) :
    ∃ a b, ∀ ϱ, ϱ₀ ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using id hv
  refine ⟨∑ j, s.β (c j), joinDeg m.F (up ϱ₀ I s), fun ϱ hϱ => ?_⟩
  have valid : (up ϱ I s).Valid LeveledPartitionParty.Chain := ⟨h.chain ϱ hϱ, hv⟩
  exact ⟨hf.laws.exists_sum_le _ c valid hc,
    (hf.le _ valid).trans (antitoneOn_joinDeg m h hv Set.self_mem_Ici hϱ hϱ)⟩

theorem liftLim_joinDeg (m : ModelOn N) : LiftLim atTop (joinDeg m.F) (liftLim atTop (joinDeg m.F)) := by
  refine liftLim_spec le_rfl m.isModel.laws fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨ϱ₀, h⟩ := exists_from on
  obtain ⟨a, b, bounds⟩ := exists_bounds m.isModel.under h hs.2
  have anti : Antitone fun ϱ => joinDeg m.F (up (max ϱ ϱ₀) I s) := fun ϱ σ le =>
    antitoneOn_joinDeg m h hs.2 (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ le)
  refine ⟨_, (tendsto_atTop_ciInf anti ⟨a, Set.forall_mem_range.2 fun ϱ => ?_⟩).congr' ?_⟩
  · exact (bounds _ (le_max_right _ _)).1
  · filter_upwards [eventually_ge_atTop ϱ₀] with ϱ hϱ
    rw [max_eq_left hϱ]

theorem liftLim_ultra (hf : Under LeveledPartitionParty.Chain (joinDeg m.F) f) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    LiftLim 𝒰 f (liftLim 𝒰 f) := by
  refine liftLim_spec h𝒰 hf.laws fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨ϱ₀, h⟩ := exists_from on
  obtain ⟨a, b, bounds⟩ := exists_bounds hf h hs.2
  exact ⟨_, tendsto_ultralimit_of_bounded 𝒰 (h𝒰 ((eventually_ge_atTop ϱ₀).mono fun ϱ hϱ =>
    abs_le_max_abs_abs (bounds ϱ hϱ).1 (bounds ϱ hϱ).2))⟩

namespace LiftLim
variable {J J' : SysFun N} {Δ : ℕ → SysFun N} (lim : LiftLim atTop J J') (h : IsModel LeveledPartitionParty.Chain J Δ)
include lim h

theorem scale {ξ : ℝ} (hξ : 0 < ξ) (hs : s.Valid Plus) : J' (s.scale ξ) = ξ * J' s := by
  obtain ⟨I, on⟩ := exists_on hs
  have far := (lim.tendsto (s := s.scale ξ) ⟨fun i => isLeveledPartitionPartyClass_plus.scale (hs.1 i) hξ, hs.2⟩
    fun i => (on i).scale hξ).comp (tendsto_id.const_mul_atTop hξ)
  refine tendsto_nhds_unique (far.congr' ((eventually_valid hs on).mono fun ϱ valid => ?_))
    ((lim.tendsto hs on).const_mul ξ)
  rw [← h.scale _ ξ hξ valid]
  simp only [Function.comp_apply, id, Sys.scale, Sys.mapLeveledPartitionParty, scale_lift hξ]

theorem convex (hs : s.Valid Plus) : ConvexOn ℝ Set.univ fun β => J' (s.withβ β) := by
  obtain ⟨I, on⟩ := exists_on hs
  have at' := fun β => lim.tendsto (s := s.withβ β) hs on
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (at' _) (((at' β).const_smul a).add ((at' β').const_smul b))
    ((eventually_valid hs on).mono fun _ valid => (h.convex _ valid).2 trivial trivial ha hb hab)

theorem pair {x x' : LeveledPartitionParty N} (hc : OneChain I x x') (ϑ : ℝ) :
    J' (Sys.pair x x' ϑ) = ϑ + normalExcess (entropyDist I x x') ϑ := by
  refine tendsto_nhds_unique ((lim.tendsto (valid_pair ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (on_pair hc.1 hc.2.1 ϑ)).congr' ?_)
    tendsto_const_nhds
  filter_upwards [hc.1.eventually_chain_lift, hc.2.1.eventually_chain_lift, eventually_ge_atTop 0] with ϱ ch ch' hϱ
  rw [up_pair, h.pair I _ _ ϑ ch ch' (hc.lift hϱ).1, (hc.lift hϱ).2]
end LiftLim

theorem isModel_liftLim (m : ModelOn N) {𝒰 : Ultrafilter ℝ} (h𝒰 : (𝒰 : Filter ℝ) ≤ atTop) :
    IsModel Plus (liftLim atTop (joinDeg m.F)) fun ℓ => liftLim 𝒰 (m.Δ ℓ) :=
  have lim := liftLim_joinDeg m
  have lim𝒰 : LiftLim 𝒰 (joinDeg m.F) (liftLim atTop (joinDeg m.F)) :=
    ⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩
  { laws := lim.laws le_rfl m.isModel.laws
    towers := lim𝒰.towers h𝒰 m.towers fun _ hℓ => liftLim_ultra (m.isModel.under_prime hℓ) h𝒰
    unit := fun _ i q hq => lim.mulCol le_rfl fun s => m.isModel.unit s i q hq
    scale := fun _ _ hξ hs => lim.scale m.isModel hξ hs
    convex := fun _ hs => lim.convex m.isModel hs
    pair := fun _ _ _ ϑ _ _ hc => lim.pair m.isModel hc ϑ }

end AbcFoundations.LiftLimit
