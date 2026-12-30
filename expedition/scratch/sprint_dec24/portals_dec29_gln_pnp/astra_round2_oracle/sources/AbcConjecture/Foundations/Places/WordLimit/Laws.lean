module

public import AbcConjecture.Foundations.Places.Folner.Defs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

namespace CopyWord
variable (W : CopyWord) {ρ κ ρ' κ' : Type}

theorem plus_ap {x : LeveledPartitionParty Name} (h : x.Plus) : (W.ap x).Plus := let ⟨_, h⟩ := h; ⟨_, W.isOn_ap h⟩

theorem valid_ap [DecidableEq ρ] {s : Sys Name ρ κ} (h : s.Valid LeveledPartitionParty.Plus) :
    (s.mapLeveledPartitionParty W.ap).Valid LeveledPartitionParty.Plus := ⟨fun i => W.plus_ap (h.1 i), h.2⟩

theorem ap_block (s : Sys Name ρ κ) (u : Matrix ρ κ' ℤ) (s' : Sys Name ρ' κ') :
    (s.block u s').mapLeveledPartitionParty W.ap = (s.mapLeveledPartitionParty W.ap).block u (s'.mapLeveledPartitionParty W.ap) := by
  simp only [Sys.block, Sys.mapLeveledPartitionParty, Sys.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

theorem ap_pair (x x' : LeveledPartitionParty Name) (ϑ : ℝ) :
    (Sys.pair x x' ϑ).mapLeveledPartitionParty W.ap = Sys.pair (W.ap x) (W.ap x') ϑ := by
  simp only [Sys.pair, Sys.mapLeveledPartitionParty, apply_ite W.ap]

theorem ap_sys_scale (s : Sys Name ρ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    (s.scale ξ).mapLeveledPartitionParty W.ap = (s.mapLeveledPartitionParty W.ap).scale ξ := by
  simp only [Sys.scale, Sys.mapLeveledPartitionParty, W.ap_scale hξ]

theorem exists_ap_move [DecidableEq ρ] [Fintype κ] {s : Sys Name ρ κ} (hs : s.Valid LeveledPartitionParty.Plus)
    {g : Equiv.Perm (Omega Name)} (hg : IsRenaming g) : ∃ g', IsRenaming g' ∧
      (s.mapLeveledPartitionParty (LeveledPartitionParty.move g)).mapLeveledPartitionParty W.ap = (s.mapLeveledPartitionParty W.ap).mapLeveledPartitionParty (LeveledPartitionParty.move g') := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', hI'⟩ := LeveledPartitionParty.exists_common s.x hs.1
  obtain ⟨g', hg', e⟩ := W.exists_move (hI.mono (Finset.subset_union_left (s₂ := I')))
  refine ⟨g', hg', ?_⟩
  simp only [Sys.mapLeveledPartitionParty, fun i => e _ ((hI' i).mono_set Finset.subset_union_right)]

theorem ap_context {s : Sys Name ρ κ} {I I' : Finset Name} {x' : LeveledPartitionParty Name} (hs : s.IsSystemOn I) (hx' : x'.IsOn I')
    (hd : Disjoint I I') :
    (s.mapLeveledPartitionParty fun x => x.add x').mapLeveledPartitionParty W.ap = (s.mapLeveledPartitionParty W.ap).mapLeveledPartitionParty fun x => x.add (W.ap x') := by
  simp only [Sys.mapLeveledPartitionParty, fun i => W.ap_add (hs i) hx' hd]
end CopyWord

section Valid
variable {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ'] {Q : LeveledPartitionParty Name → Prop}

private theorem valid_sum {s : Sys Name ρ κ} {s' : Sys Name ρ' κ'} (h : s.Valid Q) (h' : s'.Valid Q) :
    (s.sum s').Valid Q := by
  refine ⟨fun i => by cases i; exacts [h.1 _, h'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [Sys.sum, Sys.block, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [Sys.sum, Sys.block, hi]⟩

private theorem valid_diag {x : ρ → LeveledPartitionParty Name} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (Sys.diag x β).Valid Q :=
  ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
end Valid

structure WordLim {I : Type*} (l : Filter I) (W : I → CopyWord) (f f' : SysFun Name) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys Name ρ κ), s.Valid LeveledPartitionParty.Plus →
    Tendsto (fun i => f (s.mapLeveledPartitionParty (W i).ap)) l (𝓝 (f' s))

namespace WordLim
variable {I : Type*} {l : Filter I} [l.NeBot] {W : I → CopyWord} {f f' : SysFun Name} (lim : WordLim l W f f')
  {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include lim

theorem eq {s : Sys Name ρ κ} {s' : Sys Name ρ' κ'} (hs : s.Valid LeveledPartitionParty.Plus) (hs' : s'.Valid LeveledPartitionParty.Plus)
    (h : ∀ i, f (s.mapLeveledPartitionParty (W i).ap) = f (s'.mapLeveledPartitionParty (W i).ap)) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : Sys Name ρ κ} {s' : Sys Name ρ' κ'} (hs : s.Valid LeveledPartitionParty.Plus) (hs' : s'.Valid LeveledPartitionParty.Plus)
    (h : ∀ i, f (s.mapLeveledPartitionParty (W i).ap) ≤ f (s'.mapLeveledPartitionParty (W i).ap)) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem laws (h : Laws LeveledPartitionParty.Plus f) : Laws LeveledPartitionParty.Plus f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (valid_sum hs hs')).congr fun i => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [Sys.sum, CopyWord.ap_block]
    exact h.add _ _ ((W i).valid_ap hs) ((W i).valid_ap hs')
  diag x β hx := tendsto_nhds_unique
    ((lim.tendsto _ (valid_diag hx β)).congr fun i => h.diag _ β fun j => (W i).plus_ap (hx j)) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hv hq := lim.le hs' hs fun i =>
    h.mono _ _ p p' q ((W i).valid_ap hs) ((W i).valid_ap hs') e e' hv fun k k' hk =>
      ⟨congrArg (W i).ap (hq k k' hk).1, (hq k k' hk).2⟩
  tri s u s' hs hs' hb := lim.le (valid_sum hs hs') hb fun i => by
    have valid := (W i).valid_ap hb
    rw [CopyWord.ap_block] at valid
    rw [Sys.sum, CopyWord.ap_block, CopyWord.ap_block]
    exact h.tri _ u _ ((W i).valid_ap hs) ((W i).valid_ap hs') valid
  move s g hs hg := lim.eq ⟨fun k => (hs.1 k).move hg, hs.2⟩ hs fun i => by
    obtain ⟨g', hg', e⟩ := (W i).exists_ap_move hs hg
    rw [e, h.move _ g' ((W i).valid_ap hs) hg']
  context s A A' x' hs on hx' on' hd := lim.eq ⟨fun k => ⟨_, (on k).add on' hd⟩, hs.2⟩ hs fun i => by
    rw [(W i).ap_context on on' hd]
    exact h.context _ _ _ _ ((W i).valid_ap hs) (fun k => (W i).isOn_ap (on k)) ((W i).plus_ap hx')
      ((W i).isOn_ap on') ((W i).disjoint_names_of_disjoint₂ hd)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.withβ fun k => s.β k + c) hs).congr fun i => h.raise _ c ((W i).valid_ap hs))
    ((lim.tendsto s hs).add_const _)

theorem scale {Δ : ℕ → SysFun Name} (h : IsModel LeveledPartitionParty.Plus f Δ) (s : Sys Name ρ κ) {ξ : ℝ} (hξ : 0 < ξ)
    (hs : s.Valid LeveledPartitionParty.Plus) : f' (s.scale ξ) = ξ * f' s := by
  have valid : (s.scale ξ).Valid LeveledPartitionParty.Plus := ⟨fun k => isLeveledPartitionPartyClass_plus.scale (hs.1 k) hξ, hs.2⟩
  refine tendsto_nhds_unique ((lim.tendsto _ valid).congr fun i => ?_) ((lim.tendsto s hs).const_mul ξ)
  rw [(W i).ap_sys_scale s hξ]
  exact h.scale _ ξ hξ ((W i).valid_ap hs)

theorem convex {Δ : ℕ → SysFun Name} (h : IsModel LeveledPartitionParty.Plus f Δ) (s : Sys Name ρ κ) (hs : s.Valid LeveledPartitionParty.Plus) :
    ConvexOn ℝ Set.univ fun β => f' (s.withβ β) := by
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto' (lim.tendsto (s.withβ _) hs)
    (((lim.tendsto (s.withβ β) hs).const_smul a).add ((lim.tendsto (s.withβ β') hs).const_smul b))
    fun i => (h.convex _ ((W i).valid_ap hs)).2 trivial trivial ha hb hab

theorem towers {Δ Δ' : ℕ → SysFun Name} (h : Towers LeveledPartitionParty.Plus f Δ)
    (limΔ : ∀ ℓ : ℕ, ℓ.Prime → WordLim l W (Δ ℓ) (Δ' ℓ)) : Towers LeveledPartitionParty.Plus f' Δ' where
  laws ℓ hℓ := (limΔ ℓ hℓ).laws (h.laws ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ s k hs hs' := (limΔ ℓ hℓ).eq hs' hs fun i =>
    h.prime ℓ hℓ _ k ((W i).valid_ap hs) ((W i).valid_ap hs')
  le ℓ hℓ _ _ _ _ _ s hs :=
    le_of_tendsto_of_tendsto' ((limΔ ℓ hℓ).tendsto s hs) (lim.tendsto s hs) fun i => h.le ℓ hℓ _ ((W i).valid_ap hs)
  star s hs P hP ε hε := by
    obtain ⟨sh, w, share, plan, cost⟩ := star_of_tendsto l s.v s.β
      (fun i β => f ((s.withβ β).mapLeveledPartitionParty (W i).ap)) (fun β => f' (s.withβ β))
      (fun i => ∑ ℓ ∈ P, Real.log ℓ * (f (s.mapLeveledPartitionParty (W i).ap) - Δ ℓ (s.mapLeveledPartitionParty (W i).ap)))
      (∑ ℓ ∈ P, Real.log ℓ * (f' s - Δ' ℓ s)) (fun β => lim.tendsto (s.withβ β) hs)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((limΔ ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
      (.of_forall fun i => h.star _ ((W i).valid_ap hs) P hP)
    exact ⟨sh, w, share, plan, cost.trans (le_add_of_nonneg_right hε.le)⟩
end WordLim

namespace PModel
variable (P : PModel) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem exists_ap_le {s : Sys Name ρ κ} (hs : s.Valid LeveledPartitionParty.Plus) :
    ∃ C, ∀ W : CopyWord, P.J (s.mapLeveledPartitionParty W.ap) ≤ C := by
  refine ⟨jd s.v (fun _ => (0 : P.M.F)) s.β + ∑ i, (s.x i).norm, fun W => ?_⟩
  have lip := abs_joinDegree_sub_le P.rep.mass hs.2 (fun i => P.F (W.ap (s.x i))) (fun _ => 0) s.β
  have norm : ∀ i, dist (P.F (W.ap (s.x i))) 0 = (s.x i).norm := fun i =>
    (P.rep.mean_eq isLeveledPartitionPartyClass_plus P.model (W.plus_ap (hs.1 i))).2.trans (W.norm_ap (hs.1 i))
  rw [← P.rep.deg _ (W.valid_ap hs), joinDeg_eq]
  simp only [norm] at lip
  exact sub_le_iff_le_add'.1 (le_of_abs_le lip)

theorem exists_abs_ap_le {f : SysFun Name} (hf : Under LeveledPartitionParty.Plus P.J f) {s : Sys Name ρ κ}
    (hs : s.Valid LeveledPartitionParty.Plus) : ∃ C, ∀ W : CopyWord, |f (s.mapLeveledPartitionParty W.ap)| ≤ C := by
  obtain ⟨C, hC⟩ := P.exists_ap_le hs
  choose c hc using hs.2
  exact ⟨max |∑ j, s.β (c j)| |C|, fun W => abs_le_max_abs_abs (hf.laws.exists_sum_le _ c (W.valid_ap hs) hc)
    ((hf.le _ (W.valid_ap hs)).trans (hC W))⟩

theorem wordLim_ultralimit {f : SysFun Name} (hf : Under LeveledPartitionParty.Plus P.J f) {I : Type*} (𝒰 : Ultrafilter I)
    (W : I → CopyWord) : WordLim 𝒰 W f fun s => ulim 𝒰 fun i => f (s.mapLeveledPartitionParty (W i).ap) where
  tendsto _ hs :=
    let ⟨_, hC⟩ := P.exists_abs_ap_le hf hs
    tendsto_ultralimit_of_bounded 𝒰 (.of_forall fun i => hC (W i))
end PModel

end AbcFoundations
