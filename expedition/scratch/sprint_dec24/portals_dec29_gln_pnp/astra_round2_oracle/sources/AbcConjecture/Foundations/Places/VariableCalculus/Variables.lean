module

public import AbcConjecture.Foundations.Places.Groups
public import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

noncomputable section
namespace AbcFoundations.VarCalculus
open Supp
set_option linter.unusedSectionVars false
variable {N : Type} [Alphabet N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : Var N}

def mix (I : Finset N) (a b : Omega N) : Omega N := fun n => if n ∈ I then b n else a n

theorem fine_mix (a b : Omega N) : fine I (mix I a b) b := fine_iff.2 fun _ hn => ite_eq_left hn
theorem off_mix (a b : Omega N) : off I a (mix I a b) := off_iff.2 fun _ hn => (ite_eq_right hn).symm

theorem mix_eq_right {a b : Omega N} (h : off I a b) : mix I a b = b := by
  funext n
  by_cases hn : n ∈ I
  exacts [ite_eq_left hn, (ite_eq_right hn).trans (off_iff.1 h n hn)]

theorem mix_congr (c : Omega N) {a b : Omega N} (h : fine I a b) : mix I c a = mix I c b := by
  funext n
  by_cases hn : n ∈ I
  · simp only [mix, hn, ite_true, fine_iff.1 h n hn]
  · simp only [mix, hn, ite_false]

theorem mix_mix_inter (c a : Omega N) : mix I' c (mix I c a) = mix (I ∩ I') c a := by
  funext n
  by_cases hn : n ∈ I <;> by_cases hn' : n ∈ I' <;> simp [mix, hn, hn']

theorem off_le_fine (hd : Disjoint I I') : off I ≤ fine I' :=
  fun _ _ e => fine_iff.2 fun n hn => off_iff.1 e n (Finset.disjoint_right.1 hd hn)

theorem fine_inf_off : fine I ⊓ off I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [fine_iff.1 e.1 n hn, off_iff.1 e.2 n hn]

theorem inf_off_eq_bot (h : Y ≤ fine I) : Y ⊓ off I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans fine_inf_off.le)

theorem on_mono (h : Y.IsVariableOn I) (le : I ⊆ I') : Y.IsVariableOn I' := (fine_anti le).trans h

theorem on_inf (h : Y.IsVariableOn I) (h' : Y'.IsVariableOn I') : (Y ⊓ Y').IsVariableOn (I ∪ I') :=
  le_inf (on_mono h Finset.subset_union_left) (on_mono h' Finset.subset_union_right)

theorem on_inter (h : Y.IsVariableOn I) (h' : Y.IsVariableOn I') : Y.IsVariableOn (I ∩ I') := fun a b e =>
  Y.trans (h' (fine_iff.2 fun n hn => by
    by_cases hI : n ∈ I
    · rw [mix, ite_eq_left hI, fine_iff.1 e n (Finset.mem_inter.2 ⟨hI, hn⟩)]
    · rw [mix, ite_eq_right hI])) (h (fine_mix a b))

theorem inf_off_sup_fine (h : Y.IsVariableOn I) : Y ⊓ off I ⊔ fine I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ off I) a (mix I a b) := ⟨Y.trans e (Y.symm (h (fine_mix a b))), off_mix a b⟩
  exact (Y ⊓ off I ⊔ fine I).trans (le_sup_left (a := Y ⊓ off I) h₁) (le_sup_right (b := fine I) (fine_mix a b))

theorem inf_off_sup_inf_off (h : Y.IsVariableOn I) (h' : Y'.IsVariableOn I') (hd : Disjoint I I') :
    Y ⊓ off I ⊔ Y' ⊓ off I' = Y ⊓ Y' ⊓ off (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left ?_) ?_) (le_inf (le_inf ?_ inf_le_left) ?_))
    fun a b e => ?_
  · exact inf_le_right.trans ((off_le_fine hd).trans h')
  · exact inf_le_right.trans (off_mono Finset.subset_union_left)
  · exact inf_le_right.trans ((off_le_fine hd.symm).trans h)
  · exact inf_le_right.trans (off_mono Finset.subset_union_right)
  have h₁ : (Y ⊓ off I) a (mix I a b) := ⟨Y.trans e.1.1 (Y.symm (h (fine_mix a b))), off_mix a b⟩
  have h₂ : (Y' ⊓ off I') (mix I a b) b := by
    refine ⟨Y'.trans (Y'.symm (h' (off_le_fine hd (off_mix a b)))) e.1.2, off_iff.2 fun n hn => ?_⟩
    by_cases hI : n ∈ I
    · exact ite_eq_left hI
    · exact (ite_eq_right hI).trans (off_iff.1 e.2 n (by simp [hI, hn]))
  exact Setoid.trans' _ (le_sup_left (b := Y' ⊓ off I') h₁) (le_sup_right (a := Y ⊓ off I) h₂)

def BlindIgnoresSharedLettersOff (I : Finset N) (Z : Var N) : Prop := ∀ c a b, Z a b → Z (mix I c a) (mix I c b)

theorem blind_inf_off_of_on (h : Y.IsVariableOn I) : BlindIgnoresSharedLettersOff I (Y ⊓ off I) := fun c a b e =>
  ⟨Y.trans (h (fine_mix c a)) (Y.trans e.1 (Y.symm (h (fine_mix c b)))),
    (off I).trans ((off I).symm (off_mix c a)) (off_mix c b)⟩

theorem BlindIgnoresSharedLettersOff.inter (h : BlindIgnoresSharedLettersOff I Z) (h' : BlindIgnoresSharedLettersOff I' Z) : BlindIgnoresSharedLettersOff (I ∩ I') Z := fun c a b e => by
  simpa only [mix_mix_inter] using h' c _ _ (h c a b e)

theorem BlindIgnoresSharedLettersOff.eq_read (h : BlindIgnoresSharedLettersOff I Z) (le : Z ≤ off I) : Z = (Z ⊔ fine I) ⊓ off I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have hle : Z ⊔ fine I ≤ Setoid.comap (mix I a) Z :=
    sup_le (h a) fun u v huv => by
      change Z (mix I a u) (mix I a v)
      rw [mix_congr a huv]
  have := hle e.1
  change Z (mix I a a) (mix I a b) at this
  rwa [mix_eq_right ((off I).refl' a), mix_eq_right e.2] at this

theorem le_off_inter (h : Z ≤ off I) (h' : Z ≤ off I') : Z ≤ off (I ∩ I') := fun a b e =>
  off_iff.2 fun n hn => by
    by_cases hI : n ∈ I
    exacts [off_iff.1 (h' e) n fun hI' => hn (Finset.mem_inter.2 ⟨hI, hI'⟩), off_iff.1 (h e) n hI]

theorem move_bot (g : Equiv.Perm (Omega N)) : (⊥ : Var N).move g = ⊥ := (moveIso g).map_bot
theorem move_top (g : Equiv.Perm (Omega N)) : (⊤ : Var N).move g = ⊤ := (moveIso g).map_top

theorem move_off_of_disjoint {g : Equiv.Perm (Omega N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (off I').move g = off I' := by
  have split : off I' = fine I ⊓ off (I ∪ I') := by
    refine le_antisymm (le_inf (off_le_fine hd.symm) (off_mono Finset.subset_union_right)) fun a b e => ?_
    refine off_iff.2 fun n hn => ?_
    by_cases hI : n ∈ I
    exacts [fine_iff.1 e.1 n hI, off_iff.1 e.2 n (by simp [hI, hn])]
  rw [split, Var.move_inf, hg.move_fine.1, (hg.mono Finset.subset_union_left).move_fine.2]

theorem renaming_conj {g r : Equiv.Perm (Omega N)} (hg : Renaming g I) (h₁ : (fine I).move r = fine I')
    (h₂ : (off I).move r = off I') : Renaming (r * g * r⁻¹) I' := by
  rw [Renaming, ← h₁, ← h₂]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · simpa [move_iff, Equiv.Perm.inv_def] using hg.1 (r.symm ω)
  · simpa [move_iff, Equiv.Perm.inv_def] using hg.2 _ _ (move_iff.1 e)

end AbcFoundations.VarCalculus
