module

public import AbcConjecture.Foundations.Places.VariableCalculus.Variables

@[expose] public section

open Filter Topology
noncomputable section
namespace AbcFoundations.VarCalculus
open Supp LeveledPartitionParty

structure Stair {α : Type*} (f : ℝ → α) : Prop where
  finite : (Set.range f).Finite
  left : ∀ t, ∀ᶠ s in 𝓝[≤] t, f s = f t

namespace Stair
variable {α β γ : Type*} {f : ℝ → α} {g : ℝ → β}

theorem const (a : α) : Stair fun _ : ℝ => a :=
  ⟨(Set.finite_singleton a).subset (by rintro _ ⟨_, rfl⟩; rfl), fun _ => .of_forall fun _ => rfl⟩

theorem map₂ (hf : Stair f) (hg : Stair g) (φ : α → β → γ) : Stair fun t => φ (f t) (g t) where
  finite := (hf.finite.image2 φ hg.finite).subset (by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, rfl⟩)
  left t := by
    filter_upwards [hf.left t, hg.left t] with s h₁ h₂
    rw [h₁, h₂]

theorem map (hf : Stair f) (φ : α → γ) : Stair fun t => φ (f t) := hf.map₂ hf fun a _ => φ a

theorem cut (c : ℝ) : Stair fun t : ℝ => t ≤ c where
  finite := Set.toFinite _
  left t := by
    rcases le_or_gt t c with h | h
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t)
      exact propext (iff_of_true (hs.trans h) h)
    · filter_upwards [Ioc_mem_nhdsLE h] with s hs
      exact propext (iff_of_false hs.1.not_ge h.not_ge)

theorem ite {f' : ℝ → α} (hf : Stair f) (hf' : Stair f') (c : ℝ) : Stair fun t => if t ≤ c then f t else f' t := by
  classical
  convert (cut c).map₂ (hf.map₂ hf' Prod.mk) fun p z => if p then z.1 else z.2

theorem comp (hf : Stair f) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) : Stair fun t => f (φ t) where
  finite := hf.finite.subset (Set.range_comp_subset_range φ f)
  left t :=
    have maps : Set.MapsTo φ (Set.Iic t) (Set.Iic (φ t)) := fun _ hs => hm hs
    (hc.continuousWithinAt.tendsto_nhdsWithin maps).eventually (hf.left (φ t))

theorem exists_Ioc (hf : Stair f) (t : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t - l, sub_pos.2 hl, fun s hs => h (by simpa using hs)⟩

end Stair

set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
variable {N : Type} [Alphabet N] [DecidableEq N] {I I' : Finset N} {x x' : LeveledPartitionParty N} {Y Y' : ℝ → Var N}

theorem stair_of_isOn (h : x.IsOn I) : Stair x where
  finite := h.finite
  left t := by
    obtain ⟨ε, hε, h⟩ := h.left t
    filter_upwards [Ioc_mem_nhdsLE (sub_lt_self t hε)] with s hs using h s hs

structure Shows (I : Finset N) (Y : ℝ → Var N) : Prop where
  stair : Stair Y
  mono : Monotone Y
  on : ∀ t, (Y t).IsVariableOn I
  low : ∃ t, Y t ≤ fine I
  high : ∃ t, Y t = ⊤

def ofRead (I : Finset N) (Y : ℝ → Var N) : LeveledPartitionParty N := fun t => if t ≤ 0 then Y t ⊓ off I else Y t

theorem read_on (x : LeveledPartitionParty N) (I : Finset N) (t : ℝ) : (x.read I t).IsVariableOn I := le_sup_right

theorem read_ofRead (h : ∀ t, (Y t).IsVariableOn I) : (ofRead I Y).read I = Y := by
  funext t
  rw [LeveledPartitionParty.read, ofRead]
  split_ifs
  exacts [inf_off_sup_fine (h t), sup_eq_left.2 (h t)]

theorem ofRead_read (h : x.IsOn I) : ofRead I (x.read I) = x := by
  funext t
  rw [ofRead]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]

theorem shows_read (h : x.IsOn I) : Shows I (x.read I) where
  stair := (stair_of_isOn h).map (· ⊔ fine I)
  mono _ _ st := sup_le_sup_right (h.mono st) _
  on := read_on x I
  low := h.low.imp fun t ht => by rw [LeveledPartitionParty.read, ht, bot_sup_eq]
  high := h.high.imp fun t ht => by rw [LeveledPartitionParty.read, ht, top_sup_eq]

theorem Shows.isOn (h : Shows I Y) : (ofRead I Y).IsOn I := by
  have stair : Stair (ofRead I Y) := (h.stair.map (· ⊓ off I)).ite h.stair 0
  refine ⟨fun s t st => ?_, stair.finite, stair.exists_Ioc, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [ofRead, ofRead]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono st), inf_le_left.trans (h.mono st), absurd (st.trans ht) hs, h.mono st]
  · obtain ⟨t, ht⟩ := h.low
    exact ⟨min t 0, (ite_eq_left (min_le_right _ _)).trans (inf_off_eq_bot ((h.mono (min_le_left _ _)).trans ht))⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨max t 1, (ite_eq_right (zero_lt_one.trans_le (le_max_right _ _)).not_ge).trans
      (top_le_iff.1 (ht.ge.trans (h.mono (le_max_left _ _))))⟩
  · rw [ofRead, ite_eq_right ht.not_ge]
    exact h.on t
  · rw [read_ofRead h.on, ofRead, ite_eq_left ht]

theorem Shows.comp (h : Shows I Y) {φ : ℝ → ℝ} (hc : Continuous φ) (hm : Monotone φ) (hs : φ.Surjective) :
    Shows I fun t => Y (φ t) :=
  ⟨h.stair.comp hc hm, h.mono.comp hm, fun _ => h.on _, hs.exists.1 h.low, hs.exists.1 h.high⟩

theorem Shows.inf (h : Shows I Y) (h' : Shows I' Y') : Shows (I ∪ I') fun t => Y t ⊓ Y' t where
  stair := h.stair.map₂ h'.stair (· ⊓ ·)
  mono := h.mono.inf h'.mono
  on t := on_inf (h.on t) (h'.on t)
  low := by
    obtain ⟨t, ht⟩ := h.low
    obtain ⟨t', ht'⟩ := h'.low
    refine ⟨min t t', fun a b e => fine_iff.2 fun n hn => ?_⟩
    rcases Finset.mem_union.1 hn with hn | hn
    exacts [fine_iff.1 (ht (h.mono (min_le_left _ _) e.1)) n hn,
      fine_iff.1 (ht' (h'.mono (min_le_right _ _) e.2)) n hn]
  high := by
    obtain ⟨t, ht⟩ := h.high
    obtain ⟨t', ht'⟩ := h'.high
    exact ⟨max t t', top_le_iff.1 (le_inf (ht.ge.trans (h.mono (le_max_left _ _)))
      (ht'.ge.trans (h'.mono (le_max_right _ _))))⟩

theorem shows_two {Z : Var N} (h : Z.IsVariableOn I) (a b : ℝ) (hab : a ≤ b) :
    Shows I fun t => if t ≤ a then fine I else if t ≤ b then Z else ⊤ where
  stair := (Stair.const _).ite ((Stair.const _).ite (Stair.const _) b) a
  mono s t st := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact h | (exfalso; linarith)
  on t := by
    split_ifs
    exacts [le_rfl, h, le_top]
  low := ⟨a, (ite_eq_left le_rfl).le⟩
  high := ⟨b + 1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩

theorem F_eq (Z : Var N) (I : Finset N) :
    F Z = ofRead I fun t => if t ≤ 0 then fine I else if t ≤ 1 then Z else ⊤ := by
  funext t
  rw [F, ofRead]
  split_ifs
  exacts [fine_inf_off.symm, rfl, rfl]

theorem FT_eq_ofRead_step (Z : Var N) (I : Finset N) :
    FT Z I = ofRead I fun t => if t ≤ -1 then fine I else if t ≤ 0 then Z else ⊤ := by
  funext t
  rw [FT, ofRead]
  split_ifs
  exacts [fine_inf_off.symm, by exfalso; linarith, rfl, rfl]

theorem lift_eq (ϱ : ℝ) (I : Finset N) (x : LeveledPartitionParty N) : x.lift ϱ I = ofRead I fun t => x.read I (t - ϱ) := rfl

theorem div_nonpos_iff_of_pos {ξ t : ℝ} (hξ : 0 < ξ) : t / ξ ≤ 0 ↔ t ≤ 0 := by rw [div_le_iff₀ hξ, zero_mul]

theorem scale_ofRead {ξ : ℝ} (hξ : 0 < ξ) : (ofRead I Y).scale ξ = ofRead I fun t => Y (t / ξ) := by
  funext t
  simp only [scale, ofRead, div_nonpos_iff_of_pos hξ]

theorem ofRead_add (h : ∀ t, (Y t).IsVariableOn I) (h' : ∀ t, (Y' t).IsVariableOn I') (hd : Disjoint I I') :
    (ofRead I Y).add (ofRead I' Y') = ofRead (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [add, ofRead]
  split_ifs
  exacts [inf_off_sup_inf_off (h t) (h' t) hd, rfl]

theorem move_ofRead {g : Equiv.Perm (Omega N)} (h : (off I).move g = off I') :
    (ofRead I Y).move g = ofRead I' fun t => (Y t).move g := by
  funext t
  simp only [LeveledPartitionParty.move, ofRead]
  split_ifs
  exacts [by rw [Var.move_inf, h], rfl]

theorem Shows.move (h : Shows I Y) {g : Equiv.Perm (Omega N)} (hg : (fine I).move g = fine I') :
    Shows I' fun t => (Y t).move g where
  stair := h.stair.map _
  mono := (move_mono g).comp h.mono
  on t := hg.ge.trans (move_mono g (h.on t))
  low := h.low.imp fun _ ht => (move_mono g ht).trans hg.le
  high := h.high.imp fun _ ht => by rw [ht, move_top]

theorem add_eq (h : x.IsOn I) (h' : x'.IsOn I') (hd : Disjoint I I') :
    x.add x' = ofRead (I ∪ I') fun t => x.read I t ⊓ x'.read I' t := by
  rw [← ofRead_add (read_on x I) (read_on x' I') hd, ofRead_read h, ofRead_read h']

theorem isOn_inter (h : x.IsOn I) (h' : x.IsOn I') : x.IsOn (I ∩ I') := by
  refine ⟨h.mono, h.finite, h.left, h.low, h.high, fun t ht => on_inter (h.pos t ht) (h'.pos t ht), fun t ht => ?_⟩
  have blind : ∀ {J}, x.IsOn J → BlindIgnoresSharedLettersOff J (x t) := fun hJ => hJ.neg t ht ▸ blind_inf_off_of_on (read_on x _ t)
  exact ((blind h).inter (blind h')).eq_read
    (le_off_inter ((h.neg t ht).le.trans inf_le_right) ((h'.neg t ht).le.trans inf_le_right))

end AbcFoundations.VarCalculus
