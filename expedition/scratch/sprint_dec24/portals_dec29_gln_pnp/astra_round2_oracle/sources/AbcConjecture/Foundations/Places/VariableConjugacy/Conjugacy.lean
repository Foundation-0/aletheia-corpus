module

public import AbcConjecture.Foundations.Places.VariableEntropy.Basic
import AbcConjecture.Foundations.Preliminaries.Entropy.Independence
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

noncomputable section
namespace AbcFoundations.VarConjugacy

theorem exists_move_off (I : Finset Name) : ∃ (I' : Finset Name) (g : GG Name), Disjoint I I' ∧
    Renaming g.1 (I ∪ I') ∧ (fine I).move g.1 = fine I' ∧ (off I).move g.1 = off I' := by
  obtain ⟨σ, size, -, fresh, fix⟩ := exists_swap I ∅
  obtain ⟨g, hg, -, move⟩ := exists_renaming_of_perm σ (fun n => congrArg (· + 2) (size n)) _ fix
  exact ⟨_, ⟨g, _, hg⟩, fresh.symm.mono_left Finset.subset_union_right, hg, move I⟩

variable {N : Type} [Alphabet N] [DecidableEq N] {I : Finset N}

private theorem prob_comp_renaming {g : Equiv.Perm (Omega N)} (hg : Renaming g I) (p : Omega N → Prop) :
    FiniteEntropy₂.pr (fun a => p (g (extend I a))) = FiniteEntropy₂.pr fun a => p (extend I a) := by
  classical
  let e : ((n : I) → Fin (Alphabet.size (n : N))) → (n : I) → Fin (Alphabet.size (n : N)) :=
    fun a n => g (extend I a) n
  have comm : ∀ a, extend I (e a) = g (extend I a) := fun a => funext fun n => by
    by_cases hn : n ∈ I
    · simp [extend, hn, e]
    · rw [Supp.off_iff.1 (hg.1 _) n hn]
      simp [extend, hn]
  have inj : Function.Injective e := fun a b h => funext fun n => by
    have := congrFun (g.injective ((comm a).symm.trans (h ▸ comm b))) n
    simpa [extend] using this
  unfold FiniteEntropy₂.pr
  congr 2
  exact Finset.card_bijective e inj.bijective_of_finite fun a => by simp [comm]

private theorem prob_pair_eq_mul {α β : Type} (f : Omega N → α) (f' : Omega N → β)
    (h : ent I (Setoid.ker f ⊓ Setoid.ker f') = ent I (Setoid.ker f) + ent I (Setoid.ker f')) (a : α) (b : β) :
    FiniteEntropy₂.pr (fun c => (f (extend I c), f' (extend I c)) = (a, b)) =
      FiniteEntropy₂.pr (fun c => f (extend I c) = a) * FiniteEntropy₂.pr fun c => f' (extend I c) = b := by
  have ker : ∀ {γ : Type} (k : Omega N → γ), ent I (Setoid.ker k) = FiniteEntropy₂.H fun c => k (extend I c) := fun k =>
    (ent_eq_H I _).trans (FiniteEntropy₂.H_congr fun _ _ => (Quotient.eq (r := Setoid.ker k)).symm)
  have pair : Setoid.ker f ⊓ Setoid.ker f' = Setoid.ker fun ω => (f ω, f' ω) :=
    Setoid.ext fun _ _ => Prod.mk_inj.symm
  rw [pair, ker, ker, ker] at h
  simpa only [Prod.mk_inj] using FiniteEntropy₂.indep_of_H_pair h a b

theorem exists_conj_of_indep {Y Y' : Var N} (hY : Y.IsVariableOn I) (hY' : Y'.IsVariableOn I) {g : Equiv.Perm (Omega N)}
    (hg : Renaming g I) (h : ent I (Y ⊓ Y') = ent I Y + ent I Y')
    (h' : ent I (Y ⊓ Y'.move g) = ent I Y + ent I (Y'.move g)) :
    ∃ k, Renaming k I ∧ Y.move k = Y ∧ Y'.move k = Y'.move g := by
  classical
  have ker : Setoid.ker (fun ω => Quotient.mk Y' (g.symm ω)) = Y'.move g := Setoid.ext fun _ _ => Quotient.eq
  have on := (hg.ent_move hY').1
  obtain ⟨k, hk, e⟩ := exists_conj I (fun ω => (Quotient.mk Y ω, Quotient.mk Y' ω))
    (fun ω => (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (hY' e)))
    (fun _ _ e => Prod.ext (Quotient.sound (hY e)) (Quotient.sound (on e))) fun ⟨a, b⟩ => by
      have law := prob_pair_eq_mul (I := I) (Quotient.mk Y) (Quotient.mk Y') (by simpa only [Setoid.ker_mk_eq] using h) a b
      have law' := prob_pair_eq_mul (I := I) (Quotient.mk Y) (fun ω => Quotient.mk Y' (g.symm ω))
        (by simpa only [Setoid.ker_mk_eq, ker] using h') a b
      rw [show FiniteEntropy₂.pr (fun c => Quotient.mk Y' (g.symm (extend I c)) = b) = _ from
        prob_comp_renaming hg.inv fun ω => Quotient.mk Y' ω = b, ← law, FiniteEntropy₂.pr, FiniteEntropy₂.pr,
        div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at law'
      unfold fibCard
      convert law'.symm
  have back : ∀ ω, (Quotient.mk Y (k.symm ω), Quotient.mk Y' (k.symm ω)) =
      (Quotient.mk Y ω, Quotient.mk Y' (g.symm ω)) := fun ω => by simpa using (e (k.symm ω)).symm
  refine ⟨k, hk, Setoid.ext fun ω ω' => ?_, Setoid.ext fun ω ω' => ?_⟩
  · rw [Supp.move_iff, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).1, (Prod.mk.inj (back ω')).1]
  · rw [Supp.move_iff, Supp.move_iff, ← Quotient.eq, ← Quotient.eq, (Prod.mk.inj (back ω)).2,
      (Prod.mk.inj (back ω')).2]

theorem exists_disjoint_of_indep {I : Finset Name} {Y Y' : Var Name} (hY : Y.IsVariableOn I) (hY' : Y'.IsVariableOn I)
    (h : ent I (Y ⊓ Y') = ent I Y + ent I Y') :
    ∃ (k : GG Name) (I' : Finset Name), Disjoint I I' ∧ Y.move k.1 = Y ∧ (Y'.move k.1).IsVariableOn I' := by
  obtain ⟨I', g, hd, hg, fine', -⟩ := exists_move_off I
  have left : I ⊆ I ∪ I' := Finset.subset_union_left
  have on : (Y'.move g.1).IsVariableOn I' := fine'.ge.trans ((Var.move_le_move _).2 hY')
  obtain ⟨k, hk, keep, move⟩ := exists_conj_of_indep ((Supp.fine_anti left).trans hY)
    ((Supp.fine_anti left).trans hY') hg
    (by rw [ent_of_subset left (le_inf hY hY'), ent_of_subset left hY, ent_of_subset left hY', h])
    (by rw [ent_inf_of_disjoint hd hY on, ent_of_subset left hY, ent_of_subset Finset.subset_union_right on])
  exact ⟨⟨k, _, hk⟩, I', hd, keep, move ▸ on⟩

end AbcFoundations.VarConjugacy
