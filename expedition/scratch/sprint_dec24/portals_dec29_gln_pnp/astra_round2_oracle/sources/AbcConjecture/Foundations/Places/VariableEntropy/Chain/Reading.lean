module

public import AbcConjecture.Foundations.Places.VariableEntropy.Basic
public import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

noncomputable section
namespace AbcFoundations.LeveledPartitionPartyLevels
open Supp LeveledPartitionParty
set_option linter.unusedSectionVars false
variable {N : Type} [Alphabet N] [DecidableEq N] {I I' D : Finset N} {x x' : LeveledPartitionParty N} {Y Y' Z : Var N}

private def mix (I : Finset N) (a b : Omega N) : Omega N := fun n => if n ∈ I then b n else a n

private theorem fine_mix (a b : Omega N) : fine I (mix I a b) b := fine_iff.2 fun _ hn => ite_eq_left hn
private theorem off_mix (a b : Omega N) : off I a (mix I a b) := off_iff.2 fun _ hn => (ite_eq_right hn).symm

theorem off_le_fine (hd : Disjoint I D) : off I ≤ fine D :=
  fun _ _ e => fine_iff.2 fun n hn => off_iff.1 e n (Finset.disjoint_right.1 hd hn)

theorem fine_inf_off : fine I ⊓ off I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [fine_iff.1 e.1 n hn, off_iff.1 e.2 n hn]

theorem inf_off_sup_fine (h : Y.IsVariableOn I) : Y ⊓ off I ⊔ fine I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ off I) a (mix I a b) := ⟨Y.trans e (Y.symm (h (fine_mix a b))), off_mix a b⟩
  exact (Y ⊓ off I ⊔ fine I).trans (le_sup_left (a := Y ⊓ off I) h₁) (le_sup_right (b := fine I) (fine_mix a b))

theorem le_of_inf_fine_le (hY : Y.IsVariableOn I) (hZ : Z.IsVariableOn I) (hd : Disjoint I D) (h : Y ⊓ fine D ≤ Z) : Y ≤ Z :=
  fun a b e => Z.trans (h ⟨Y.trans e (Y.symm (hY (fine_mix a b))), off_le_fine hd (off_mix a b)⟩) (hZ (fine_mix a b))

theorem read_on (x : LeveledPartitionParty N) (I : Finset N) (t : ℝ) : (x.read I t).IsVariableOn I := le_sup_right

theorem read_mono (h : x.IsOn I) : Monotone (x.read I) := fun _ _ st => sup_le_sup_right (h.mono st) _

theorem read_pos (h : x.IsOn I) {t : ℝ} (ht : 0 < t) : x.read I t = x t := sup_eq_left.2 (h.pos t ht)

theorem read_lift (ϱ t : ℝ) : (x.lift ϱ I).read I t = x.read I (t - ϱ) := by
  rw [LeveledPartitionParty.read, LeveledPartitionParty.lift]
  split_ifs
  exacts [inf_off_sup_fine (read_on x I _), sup_eq_left.2 (read_on x I _)]

theorem read_F (h : Y.IsVariableOn I) (t : ℝ) : (F Y).read I t = if t ≤ 0 then fine I else if t ≤ 1 then Y else ⊤ := by
  rw [LeveledPartitionParty.read, F]
  split_ifs
  exacts [bot_sup_eq _, sup_eq_left.2 h, top_sup_eq _]

theorem read_zero (t : ℝ) : (zero : LeveledPartitionParty N).read I t = if t ≤ 0 then fine I else ⊤ := by
  rw [zero, read_F le_top, ite_self]

theorem read_F_fine (t : ℝ) : (F (fine I)).read I t = if t ≤ 1 then fine I else ⊤ := by
  rw [read_F le_rfl]
  split_ifs with h₀ h₁
  exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]

theorem read_topPartition (t : ℝ) : (FT ⊤ I).read I t = if t ≤ -1 then fine I else ⊤ := by
  rw [LeveledPartitionParty.read, FT]
  split_ifs
  exacts [bot_sup_eq _, inf_off_sup_fine le_top, top_sup_eq _]

theorem read_move {g : Equiv.Perm (Omega N)} (hg : Renaming g I) (t : ℝ) :
    (x.move g).read I t = (x.read I t).move g := by
  rw [LeveledPartitionParty.read, LeveledPartitionParty.read, Var.move_sup, hg.move_fine.1]
  rfl

theorem read_add (h : x.IsOn I) (h' : x'.IsOn I') (hd : Disjoint I I') (t : ℝ) :
    (x.add x').read (I ∪ I') t = x.read I t ⊓ x'.read I' t := by
  have le : fine (I ∪ I') ≤ x.read I t ⊓ x'.read I' t :=
    le_inf ((fine_anti Finset.subset_union_left).trans (read_on x I t))
      ((fine_anti Finset.subset_union_right).trans (read_on x' I' t))
  rw [LeveledPartitionParty.read, LeveledPartitionParty.add]
  split_ifs with ht
  · rw [h.neg t ht, h'.neg t ht]
    refine le_antisymm (sup_le (sup_le (le_inf inf_le_left ?_) (le_inf ?_ inf_le_left)) le) fun a b e => ?_
    · exact inf_le_right.trans ((off_le_fine hd).trans (read_on x' I' t))
    · exact inf_le_right.trans ((off_le_fine hd.symm).trans (read_on x I t))
    ·
      have h₁ : (x.read I t ⊓ off I) a (mix I a b) :=
        ⟨(x.read I t).trans e.1 ((x.read I t).symm (read_on x I t (fine_mix a b))), off_mix a b⟩
      have h₂ : (x'.read I' t ⊓ off I') (mix I a b) (mix I' (mix I a b) b) :=
        ⟨(x'.read I' t).trans ((x'.read I' t).symm (read_on x' I' t (off_le_fine hd (off_mix a b))))
          ((x'.read I' t).trans e.2 ((x'.read I' t).symm (read_on x' I' t (fine_mix _ b)))), off_mix _ b⟩
      have h₃ : fine (I ∪ I') (mix I' (mix I a b) b) b := fine_iff.2 fun n hn => by
        rcases Finset.mem_union.1 hn with hn | hn <;> simp [mix, hn]
      exact Setoid.trans' _ (le_sup_left (b := fine (I ∪ I')) (Setoid.trans' _
        (le_sup_left (b := x'.read I' t ⊓ off I') h₁) (le_sup_right (a := x.read I t ⊓ off I) h₂)))
        (le_sup_right (b := fine (I ∪ I')) h₃)
  · rw [← read_pos h (not_le.1 ht), ← read_pos h' (not_le.1 ht), sup_eq_left.2 le]

theorem read_union (h : x.IsOn I) (hd : Disjoint I D) (t : ℝ) :
    x.read (I ∪ D) t = x.read I t ⊓ (zero : LeveledPartitionParty N).read D t := by
  rw [← read_add h LeveledPartitionParty.isOn_zero hd, add_zero']

theorem comparable_ite (hY : Y.IsVariableOn I) (p : Prop) [Decidable p] :
    Y ≤ (if p then fine I else ⊤) ∨ (if p then fine I else ⊤) ≤ Y := by
  split_ifs
  exacts [.inr hY, .inl le_top]

end AbcFoundations.LeveledPartitionPartyLevels
