module

public import AbcConjecture.Foundations.Models.FiltrationModel

@[expose] public section

noncomputable section
namespace AbcFoundations
namespace Supp
variable {N : Type} [Alphabet N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem fine_iff {ω ω' : Omega N} : fine I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem off_iff {ω ω' : Omega N} : off I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem fine_anti (h : I ⊆ I') : fine I' ≤ fine I :=
  fun _ _ e => fine_iff.2 fun n hn => fine_iff.1 e n (h hn)

omit [DecidableEq N] in
theorem off_mono (h : I ⊆ I') : off I ≤ off I' :=
  fun _ _ e => off_iff.2 fun n hn => off_iff.1 e n fun hn' => hn (h hn')

theorem off_le_fine_sdiff : off I ≤ fine (I' \ I) :=
  fun _ _ e => fine_iff.2 fun n hn => off_iff.1 e n (Finset.mem_sdiff.1 hn).2

theorem fine_sdiff_inf_off_le : fine (I' \ I) ⊓ off I' ≤ off I := by
  intro ω ω' e
  refine off_iff.2 fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact fine_iff.1 e.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
  · exact off_iff.1 e.2 n hn'

theorem isOn_mono {x : LeveledPartitionParty N} (hx : x.IsOn I) (h : I ⊆ I') : x.IsOn I' where
  mono := hx.mono
  finite := hx.finite
  left := hx.left
  low := hx.low
  high := hx.high
  pos t ht := (fine_anti h).trans (hx.pos t ht)
  neg t ht := by
    have hoff : x t ≤ off I := (hx.neg t ht).le.trans inf_le_right
    refine le_antisymm (le_inf le_sup_left (hoff.trans (off_mono h))) ?_
    have h₁ : x.read I' t ≤ x.read I t := sup_le_sup_left (fine_anti h) _
    have h₂ : x.read I' t ≤ fine (I' \ I) :=
      sup_le (hoff.trans off_le_fine_sdiff) (fine_anti Finset.sdiff_subset)
    refine le_trans ?_ (hx.neg t ht).ge
    exact le_inf (inf_le_left.trans h₁) ((inf_le_inf_right _ h₂).trans fine_sdiff_inf_off_le)

omit [DecidableEq N] in
theorem renaming_mono {g : Equiv.Perm (Omega N)} (hg : Renaming g I) (h : I ⊆ I') : Renaming g I' := by
  refine ⟨fun ω => off_mono h (hg.1 ω), fun ω ω' e => fine_iff.2 fun n hn => ?_⟩
  by_cases hn' : n ∈ I
  · exact fine_iff.1 (hg.2 ω ω' (fine_anti h e)) n hn'
  · rw [off_iff.1 (hg.1 ω) n hn', off_iff.1 (hg.1 ω') n hn', fine_iff.1 e n hn]

omit [DecidableEq N] in
theorem move_iff {g : Equiv.Perm (Omega N)} {Y : Var N} {a b : Omega N} :
    Var.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem move_symm_move (g : Equiv.Perm (Omega N)) (Y : Var N) : Var.move g.symm (Var.move g Y) = Y := by
  ext a b
  rw [move_iff, move_iff, Equiv.symm_symm, g.symm_apply_apply, g.symm_apply_apply]

omit [DecidableEq N] in
theorem move_mono (g : Equiv.Perm (Omega N)) : Monotone (Var.move g) := fun _ _ h _ _ e => h e

def moveIso (g : Equiv.Perm (Omega N)) : Var N ≃o Var N :=
  Equiv.toOrderIso ⟨Var.move g, Var.move g.symm, move_symm_move g, move_symm_move g.symm⟩
    (move_mono g) (move_mono g.symm)

omit [DecidableEq N] in
theorem moveIso_fine {g : Equiv.Perm (Omega N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    moveIso g (fine I) = fine I := by
  ext a b
  exact ⟨fun e => by simpa using hg.2 _ _ e, fun e => hg'.2 a b e⟩

omit [DecidableEq N] in
theorem moveIso_off {g : Equiv.Perm (Omega N)} (hg' : Renaming g.symm I) : moveIso g (off I) = off I := by
  ext a b
  exact ⟨fun e => (off I).trans ((off I).symm (hg'.1 a)) ((off I).trans e (hg'.1 b)),
    fun e => (off I).trans (hg'.1 a) ((off I).trans e ((off I).symm (hg'.1 b)))⟩

omit [DecidableEq N] in
theorem isOn_move {x : LeveledPartitionParty N} (hx : x.IsOn I) {g : Equiv.Perm (Omega N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).IsOn I where
  mono := (moveIso g).monotone.comp hx.mono
  finite := by
    have := hx.finite.image (moveIso g)
    rwa [← Set.range_comp] at this
  left t := by
    obtain ⟨ε, hε, h⟩ := hx.left t
    exact ⟨ε, hε, fun s hs => congrArg (Var.move g) (h s hs)⟩
  low := hx.low.imp fun _ h => (congrArg (moveIso g) h).trans (moveIso g).map_bot
  high := hx.high.imp fun _ h => (congrArg (moveIso g) h).trans (moveIso g).map_top
  pos t ht := (moveIso_fine hg hg').ge.trans ((moveIso g).monotone (hx.pos t ht))
  neg t ht := by
    have := congrArg (moveIso g) (hx.neg t ht)
    rwa [LeveledPartitionParty.read, map_inf, map_sup, moveIso_fine hg hg', moveIso_off hg'] at this

theorem plus_move {x : LeveledPartitionParty N} (hx : x.Plus) {g : Equiv.Perm (Omega N)} (hg : IsRenaming g)
    (hg' : IsRenaming g.symm) : (x.move g).Plus := by
  obtain ⟨I, hx⟩ := hx
  obtain ⟨J, hg⟩ := hg
  obtain ⟨J', hg'⟩ := hg'
  refine ⟨I ∪ J ∪ J', isOn_move (isOn_mono hx ?_) (renaming_mono hg ?_) (renaming_mono hg' ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem fine_empty : fine (∅ : Finset N) = ⊤ := top_le_iff.1 fun _ _ _ => fine_iff.2 (by simp)

omit [DecidableEq N] in
theorem off_empty : off (∅ : Finset N) = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n => off_iff.1 e n (by simp)

omit [DecidableEq N] in
theorem zero_apply (t : ℝ) : (LeveledPartitionParty.zero : LeveledPartitionParty N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [LeveledPartitionParty.zero, LeveledPartitionParty.F]

omit [DecidableEq N] in
theorem isOn_zero : (LeveledPartitionParty.zero : LeveledPartitionParty N).IsOn ∅ where
  mono s t h := by
    rw [zero_apply, zero_apply]
    split_ifs with hs ht ht
    exacts [le_rfl, bot_le, absurd (h.trans ht) hs, le_rfl]
  finite := (Set.toFinite {⊥, ⊤}).subset (by rintro _ ⟨t, rfl⟩; rw [zero_apply]; split_ifs <;> simp)
  left t := by
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [zero_apply, zero_apply, ite_eq_left ht, ite_eq_left (hs.2.trans ht)]⟩
    · exact ⟨t, ht, fun s hs => by
        rw [zero_apply, zero_apply, ite_eq_right ht.not_ge, ite_eq_right (by simpa using hs.1)]⟩
  low := ⟨0, by simp [zero_apply]⟩
  high := ⟨1, by simp [zero_apply]⟩
  pos t ht := by rw [Var.IsVariableOn, zero_apply, ite_eq_right ht.not_ge]; exact le_top
  neg t ht := by rw [off_empty, zero_apply, ite_eq_left ht, inf_bot_eq]

end Supp
end AbcFoundations
