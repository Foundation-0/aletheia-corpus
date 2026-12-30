module

public import AbcConjecture.Foundations.JetTheory.Lifts.Variables.Conditioning
public import AbcConjecture.Foundations.JetTheory.Lifts.Variables.Counting

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Vars

variable {q q' : ℕ}

theorem dependsOn_coord (q l : ℕ) : DependsOn (coord q l) (({nm q l} : Finset Name) : Set Name) :=
  fun ω ω' h => by simp only [coord, h (nm q l) (by simp)]

def letter [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (Alphabet.size (nm q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (finEquivZMod q)
theorem coord_eq [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : NameSampleSpace) : coord q l ω = letter h l (ω (nm q l)) := rfl

theorem unif_coord_one [NeZero q] (h : 2 ≤ q) (l : ℕ) : Unif (coord q l) :=
  (unif_coord h (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (balanced_equiv (Equiv.funUnique Unit _))

theorem indep_coord {l l' : ℕ} (ne : nm q l ≠ nm q' l') : Indep (coord q l) (coord q' l') :=
  indep_of_disjoint (dependsOn_coord q l) (dependsOn_coord q' l') (by simpa using ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (lX : ℕ) (q' lY : ℕ)

def shiftFun (v : ℤ) (ω : NameSampleSpace) : NameSampleSpace :=
  Function.update ω (nm q lX) ((letter h lX).symm (coord q lX ω - (v * (coord q' lY ω).val : ℤ)))

theorem shiftFun_X (v : ℤ) (ω : NameSampleSpace) :
    coord q lX (shiftFun h lX q' lY v ω) = coord q lX ω - (v * (coord q' lY ω).val : ℤ) := by
  rw [coord_eq h, shiftFun, Function.update_self, Equiv.apply_symm_apply]
theorem shiftFun_off (v : ℤ) (ω : NameSampleSpace) {n : Name} (hn : n ≠ nm q lX) : shiftFun h lX q' lY v ω n = ω n :=
  Function.update_of_ne hn _ _
theorem shiftFun_zero (ω : NameSampleSpace) : shiftFun h lX q' lY 0 ω = ω := by
  simp [shiftFun, coord_eq h]

variable {lX q' lY} (ne : nm q lX ≠ nm q' lY)
include ne
theorem shiftFun_Y (v : ℤ) (ω : NameSampleSpace) : coord q' lY (shiftFun h lX q' lY v ω) = coord q' lY ω := by
  rw [coord, shiftFun_off _ _ _ _ _ _ ne.symm, coord]
theorem shiftFun_add (v v' : ℤ) (ω : NameSampleSpace) :
    shiftFun h lX q' lY v (shiftFun h lX q' lY v' ω) = shiftFun h lX q' lY (v + v') ω := by
  rw [shiftFun, shiftFun_X, shiftFun_Y h ne, shiftFun, Function.update_idem, shiftFun]
  congr 2
  push_cast
  ring

def shiftPerm (v : ℤ) : Equiv.Perm NameSampleSpace where
  toFun := shiftFun h lX q' lY v
  invFun := shiftFun h lX q' lY (-v)
  left_inv ω := by rw [shiftFun_add h ne, neg_add_cancel, shiftFun_zero]
  right_inv ω := by rw [shiftFun_add h ne, add_neg_cancel, shiftFun_zero]

theorem shiftPerm_renaming (v : ℤ) : Renaming (shiftPerm h ne v) {nm q lX, nm q' lY} := by
  refine ⟨fun ω => funext fun n => shiftFun_off _ _ _ _ _ _ fun e => n.2 (by simp [e]),
    fun ω ω' e => funext fun n => ?_⟩
  have eX : ω (nm q lX) = ω' (nm q lX) := congrFun e ⟨nm q lX, by simp⟩
  have eY : ω (nm q' lY) = ω' (nm q' lY) := congrFun e ⟨nm q' lY, by simp⟩
  change shiftFun h lX q' lY v ω n = shiftFun h lX q' lY v ω' n
  by_cases hn : n.1 = nm q lX
  · obtain ⟨n, hI⟩ := n
    subst hn
    simp only [shiftFun, Function.update_self, coord, eX, eY]
  · rw [shiftFun_off _ _ _ _ _ _ hn, shiftFun_off _ _ _ _ _ _ hn]
    exact congrFun e n

def shiftRenaming (v : ℤ) : Ren := ⟨shiftPerm h ne v, _, shiftPerm_renaming h ne v⟩
theorem shiftRenaming_add (v v' : ℤ) : shiftRenaming h ne (v + v') = shiftRenaming h ne v * shiftRenaming h ne v' :=
  Subtype.ext (Equiv.ext fun ω => (shiftFun_add h ne v v' ω).symm)
theorem renameVar_shiftRenaming_left (v : ℤ) :
    variableMap₂ (shiftRenaming h ne v) (coord q lX) = fun ω => coord q lX ω + (v * (coord q' lY ω).val : ℤ) :=
  funext fun ω => (shiftFun_X h lX q' lY (-v) ω).trans (by push_cast; ring)
theorem renameVar_shiftRenaming_right (v : ℤ) : variableMap₂ (shiftRenaming h ne v) (coord q' lY) = coord q' lY :=
  funext fun ω => shiftFun_Y h ne (-v) ω
end Shift

end AbcFoundations.JetTheory.Vars
