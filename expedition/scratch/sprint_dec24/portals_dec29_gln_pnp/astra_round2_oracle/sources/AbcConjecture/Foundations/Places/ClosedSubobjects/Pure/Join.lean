module

public import AbcConjecture.Foundations.Places.ClosedSubobjects.Pure.IndexFunction
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.ApproximateInclusion

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations.Purity
open Closed
variable {T : Closed} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem rel_eq_ofReal_vol (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toNormSys.vol S - T.toNormSys.vol S') := by
  have fin : T.rel S S' ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.rel_triangle _ _ _)
  rw [← idx_eq_vol hS hS', idx, T.rel_of_le le, ENNReal.toReal_zero, sub_zero, ENNReal.ofReal_toReal fin]

theorem vol_mono (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toNormSys.vol S' ≤ T.toNormSys.vol S :=
  (T.toNormSys.vol_strictMono ι).monotone (show (⟨S', hS'⟩ : T.L ι) ≤ ⟨S, hS⟩ from le)

theorem exists_isLUB_of_tendsto {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toNormSys.vol (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toNormSys.vol b = v := by
  obtain ⟨b, le, lim'⟩ := T.toNormSys.vol_up ι (fun n => ⟨a n, ha n⟩) mono lim.bddAbove_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.le_of_near (l := atTop) (.of_rel_le
    (by simpa using ENNReal.tendsto_ofReal (lim'.const_sub (T.toNormSys.vol b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.rel_anti_right _ (hU ⟨n, rfl⟩)).trans_eq (rel_eq_ofReal_vol b.2 (ha n) (le n))

theorem exists_isGLB_of_tendsto {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toNormSys.vol (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toNormSys.vol b = v := by
  obtain ⟨b, le, lim'⟩ := T.toNormSys.vol_down ι (fun n => ⟨a n, ha n⟩) anti lim.bddBelow_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.le_of_near (l := atTop) (.of_rel_le
    (by simpa using ENNReal.tendsto_ofReal (lim'.sub_const (T.toNormSys.vol b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.rel_mono_left (hU ⟨n, rfl⟩) _).trans_eq (rel_eq_ofReal_vol (ha n) b.2 (le n))

theorem exists_isLUB {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.pw φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let s : Set (T.L ι) := {J | J.1 ∈ lowerBounds (upperBounds G)}
  have win : ∀ g (hg : g ∈ G), (⟨_, T.window_mem φ g (hG g hg)⟩ : T.L ι) ∈ s :=
    fun g hg U hU => sup_le (hU hg) (hU hφ)
  obtain ⟨N, hN, hv⟩ := ValLat.exists_isLUB (s := s)
    (fun J hJ J' hJ' => ⟨J ⊔ J', fun U hU => sup_le (hJ hU) (hJ' hU), le_sup_left, le_sup_right⟩)
    ⟨_, win _ hφ⟩ ⟨_, Set.forall_mem_image.2 fun J hJ => vol_mono hS J.2 (hJ le)⟩
  refine ⟨N, N.2, fun g hg => le_sup_left.trans (show _ ≤ N.1 from hN.1 (win g hg)),
    fun U hU => T.le_of_forall_rel_le fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ₀ : 0 < δ := ENNReal.ofReal_pos.1 hδε.1
  obtain ⟨_, ⟨J, hJ, rfl⟩, lt, -⟩ := hv.exists_between (sub_lt_self _ hδ₀)
  refine (T.rel_anti_right _ (hJ hU)).trans ((rel_eq_ofReal_vol N.2 J.2 (hN.1 hJ)).trans_le ?_)
  exact (ENNReal.ofReal_le_ofReal (sub_le_comm.1 lt.le)).trans hδε.2.le

end AbcFoundations.Purity
