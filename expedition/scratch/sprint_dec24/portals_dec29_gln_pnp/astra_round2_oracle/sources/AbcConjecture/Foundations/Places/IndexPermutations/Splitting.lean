module

public import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

noncomputable section
namespace AbcFoundations.NamePerm
open Supp
set_option linter.unusedSectionVars false
variable {N : Type} [Alphabet N] [DecidableEq N] {I I' : Finset N} {g : Equiv.Perm (Omega N)}

abbrev OmegaOn (I : Finset N) : Type := (n : I) → Fin (Alphabet.size (n : N))

def restrict (I : Finset N) (ω : Omega N) : OmegaOn I := fun n => ω n

def patch (I : Finset N) (ω : Omega N) (a : OmegaOn I) : Omega N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else ω n

theorem fine_iff_restrict {ω ω' : Omega N} : fine I ω ω' ↔ restrict I ω = restrict I ω' := Iff.rfl

theorem restrict_patch (ω : Omega N) (a : OmegaOn I) : restrict I (patch I ω a) = a :=
  funext fun n => by simp [restrict, patch]

theorem off_patch (ω : Omega N) (a : OmegaOn I) : off I (patch I ω a) ω :=
  off_iff.2 fun n hn => by simp [patch, hn]

theorem restrict_extend (a : OmegaOn I) : restrict I (extend I a) = a :=
  funext fun n => by simp [restrict, extend]

theorem off_extend (a b : OmegaOn I) : off I (extend I a) (extend I b) :=
  off_iff.2 fun n hn => by simp [extend, hn]

theorem fine_extend_restrict (ω : Omega N) : fine I (extend I (restrict I ω)) ω :=
  fine_iff_restrict.2 (restrict_extend _)

theorem eq_of_fine_of_off {ω ω' : Omega N} (h : fine I ω ω') (h' : off I ω ω') : ω = ω' := by
  funext n
  by_cases hn : n ∈ I
  exacts [fine_iff.1 h n hn, off_iff.1 h' n hn]

theorem off_le_fine (hd : Disjoint I I') : off I ≤ fine I' :=
  fun _ _ e => fine_iff.2 fun n hn => off_iff.1 e n (Finset.disjoint_right.1 hd hn)

def induced (I : Finset N) (g : Equiv.Perm (Omega N)) (a : OmegaOn I) : OmegaOn I :=
  restrict I (g (extend I a))

theorem restrict_apply (hg : Renaming g I) (ω : Omega N) : restrict I (g ω) = induced I g (restrict I ω) :=
  (hg.2 _ _ (fine_extend_restrict ω)).symm

theorem induced_injective (hg : Renaming g I) : Function.Injective (induced I g) := by
  intro a b e
  have hoff : off I (g (extend I a)) (g (extend I b)) :=
    (off I).trans (hg.1 _) ((off I).trans (off_extend a b) ((off I).symm (hg.1 _)))
  have := g.injective (eq_of_fine_of_off (fine_iff_restrict.2 e) hoff)
  rw [← restrict_extend a, this, restrict_extend]

theorem eq_of_induced_eq {g' : Equiv.Perm (Omega N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : induced I g = induced I g') : g = g' := by
  ext1 ω
  refine eq_of_fine_of_off (fine_iff_restrict.2 ?_) ((off I).trans (hg.1 ω) ((off I).symm (hg'.1 ω)))
  rw [restrict_apply hg, restrict_apply hg', e]

theorem renaming_symm (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω => ?_, fun ω ω' e => induced_injective hg ?_⟩
  · simpa using (off I).symm (hg.1 (g.symm ω))
  · change induced I g (restrict I _) = induced I g (restrict I _)
    rw [← restrict_apply hg, ← restrict_apply hg, g.apply_symm_apply, g.apply_symm_apply]
    exact e

def inducedPerm (hg : Renaming g I) : Equiv.Perm (OmegaOn I) :=
  Equiv.ofBijective (induced I g) (induced_injective hg).bijective_of_finite

theorem fine_extend_inducedPerm (hg : Renaming g I) (a : OmegaOn I) :
    fine I (extend I (inducedPerm hg a)) (g (extend I a)) := fine_extend_restrict _

theorem patch_perm_symm (e : Equiv.Perm (OmegaOn I)) (ω : Omega N) :
    patch I (patch I ω (e (restrict I ω))) (e.symm (restrict I (patch I ω (e (restrict I ω))))) = ω := by
  refine eq_of_fine_of_off (I := I) (fine_iff_restrict.2 ?_) ((off I).trans (off_patch _ _) (off_patch _ _))
  rw [restrict_patch, restrict_patch, e.symm_apply_apply]

def ofPerm (I : Finset N) (e : Equiv.Perm (OmegaOn I)) : Equiv.Perm (Omega N) where
  toFun ω := patch I ω (e (restrict I ω))
  invFun ω := patch I ω (e.symm (restrict I ω))
  left_inv := patch_perm_symm e
  right_inv := patch_perm_symm e.symm

theorem restrict_ofPerm (e : Equiv.Perm (OmegaOn I)) (ω : Omega N) :
    restrict I (ofPerm I e ω) = e (restrict I ω) := restrict_patch _ _

theorem renaming_ofPerm (e : Equiv.Perm (OmegaOn I)) : Renaming (ofPerm I e) I := by
  refine ⟨fun ω => off_patch _ _, fun ω ω' h => fine_iff_restrict.2 ?_⟩
  rw [restrict_ofPerm, restrict_ofPerm, fine_iff_restrict.1 h]

theorem on_congr {Y : Var N} (hY : Y.IsVariableOn I) {a a' b b' : Omega N} (ha : fine I a a') (hb : fine I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun e => Y.trans (Y.symm (hY ha)) (Y.trans e (hY hb)), fun e => Y.trans (hY ha) (Y.trans e (Y.symm (hY hb)))⟩

theorem ent_move (hg : Renaming g I) {Y : Var N} (hY : Y.IsVariableOn I) : ent I (Y.move g) = ent I Y := by
  classical
  have hg' := renaming_symm hg
  unfold ent
  refine Fintype.expect_equiv (inducedPerm hg') _ _ fun a => ?_
  simp only [Finset.dens]
  congr 5
  refine Finset.card_equiv (inducedPerm hg') fun b => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (on_congr hY (fine_extend_inducedPerm hg' a) (fine_extend_inducedPerm hg' b)).symm

theorem exists_perm_of_card_fiber {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have fib (a : α) : {b // f b = a} ≃ {b // f' b = a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨Equiv.ofFiberEquiv fib, Equiv.ofFiberEquiv_map fib⟩

end AbcFoundations.NamePerm
