module

public import AbcConjecture.Foundations.Models.PartiesVariablesAndSystems
import AbcConjecture.Foundations.Places.IndexPermutations.Splitting
import AbcConjecture.Foundations.Places.IndexPermutations.Swaps

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false

section General
variable {N : Type} [Alphabet N] [DecidableEq N]

theorem Renaming.mono {g : Equiv.Perm (Omega N)} {I I' : Finset N} (h : Renaming g I) (le : I ⊆ I') :
    Renaming g I' := Supp.renaming_mono h le
theorem Renaming.mul {g h : Equiv.Perm (Omega N)} {I : Finset N} (hg : Renaming g I) (hh : Renaming h I) :
    Renaming (g * h) I :=
  ⟨fun ω => (off I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩
theorem Renaming.inv {g : Equiv.Perm (Omega N)} {I : Finset N} (hg : Renaming g I) : Renaming g⁻¹ I :=
  NamePerm.renaming_symm hg
theorem Renaming.one (I : Finset N) : Renaming (1 : Equiv.Perm (Omega N)) I :=
  ⟨fun _ => (off I).refl' _, fun _ _ h => h⟩
theorem IsRenaming.mul {g h : Equiv.Perm (Omega N)} (hg : IsRenaming g) (hh : IsRenaming h) :
    IsRenaming (g * h) :=
  let ⟨I, hI⟩ := hg
  let ⟨J, hJ⟩ := hh
  ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (hJ.mono Finset.subset_union_right)⟩

def symOn (I : Finset N) : Subgroup (Equiv.Perm (Omega N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.one I
  inv_mem' := Renaming.inv

def GG (N : Type) [Alphabet N] [DecidableEq N] : Subgroup (Equiv.Perm (Omega N)) where
  carrier := {g | IsRenaming g}
  mul_mem' := IsRenaming.mul
  one_mem' := ⟨∅, Renaming.one ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.inv⟩

theorem finite_symOn (I : Finset N) : Finite (symOn I) :=
  Finite.of_injective (fun g : symOn I => NamePerm.induced I g.1) fun g g' e =>
    Subtype.ext (NamePerm.eq_of_induced_eq g.2 g'.2 e)
theorem GG.finite_closure (s : Finset (GG N)) : Finite (Subgroup.closure (s : Set (GG N))) := by
  choose I hI using fun g : GG N => (g.2 : IsRenaming g.1)
  have le : Subgroup.closure (s : Set (GG N)) ≤ (symOn (s.sup I)).subgroupOf (GG N) :=
    (Subgroup.closure_le _).2 fun g hg => (hI g).mono (Finset.le_sup (f := I) hg)
  have := finite_symOn (s.sup I)
  exact Finite.of_injective (fun g : Subgroup.closure (s : Set (GG N)) => (⟨g.1.1, le g.2⟩ : symOn (s.sup I)))
    fun g g' e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
theorem exists_renaming (I : Finset N) (e : Equiv.Perm ((n : I) → Fin (Alphabet.size (n : N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n : I), g ω n = e (fun m => ω m) n :=
  ⟨NamePerm.ofPerm I e, NamePerm.renaming_ofPerm e, fun ω n => congrFun (NamePerm.restrict_ofPerm e ω) n⟩

theorem Var.move_one (Y : Var N) : Y.move 1 = Y := rfl
theorem Var.move_mul (g h : Equiv.Perm (Omega N)) (Y : Var N) : Y.move (g * h) = (Y.move h).move g := rfl
theorem Var.move_inf (g : Equiv.Perm (Omega N)) (Y Y' : Var N) : (Y ⊓ Y').move g = Y.move g ⊓ Y'.move g := rfl
theorem Var.move_sup (g : Equiv.Perm (Omega N)) (Y Y' : Var N) : (Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (Supp.moveIso g).map_sup Y Y'
theorem Var.move_le_move (g : Equiv.Perm (Omega N)) {Y Y' : Var N} : Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (Supp.moveIso g).le_iff_le
theorem Renaming.move_fine {g : Equiv.Perm (Omega N)} {I : Finset N} (h : Renaming g I) :
    (fine I).move g = fine I ∧ (off I).move g = off I :=
  ⟨Supp.moveIso_fine h h.inv, Supp.moveIso_off h.inv⟩
theorem Renaming.move_of_disjoint {g : Equiv.Perm (Omega N)} {I I' : Finset N} (h : Renaming g I)
    (hd : Disjoint I I') {Y : Var N} (hY : Y.IsVariableOn I') : Y.move g = Y := by
  ext a b
  exact NamePerm.on_congr hY (NamePerm.off_le_fine hd (h.inv.1 a)) (NamePerm.off_le_fine hd (h.inv.1 b))
theorem Renaming.ent_move {g : Equiv.Perm (Omega N)} {I : Finset N} (h : Renaming g I) {Y : Var N}
    (hY : Y.IsVariableOn I) : (Y.move g).IsVariableOn I ∧ ent I (Y.move g) = ent I Y :=
  ⟨h.move_fine.1.ge.trans ((Var.move_le_move g).2 hY), NamePerm.ent_move h hY⟩
theorem LeveledPartitionParty.move_one (x : LeveledPartitionParty N) : x.move 1 = x := rfl
theorem LeveledPartitionParty.move_mul (g h : Equiv.Perm (Omega N)) (x : LeveledPartitionParty N) : x.move (g * h) = (x.move h).move g := rfl

open Classical in
def fibCard {α : Type} (I : Finset N) (f : Omega N → α) (a : α) : ℕ :=
  (Finset.univ.filter fun b : (n : I) → Fin (Alphabet.size (n : N)) => f (extend I b) = a).card
theorem exists_conj {α : Type} (I : Finset N) (f f' : Omega N → α) (hf : Var.IsVariableOn (Setoid.ker f) I)
    (hf' : Var.IsVariableOn (Setoid.ker f') I) (h : ∀ a, fibCard I f a = fibCard I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  obtain ⟨e, he⟩ := NamePerm.exists_perm_of_card_fiber (fun b => f (extend I b)) (fun b => f' (extend I b)) h
  refine ⟨NamePerm.ofPerm I e, NamePerm.renaming_ofPerm e, fun ω => ?_⟩
  have h₁ : f' (extend I (NamePerm.restrict I (NamePerm.ofPerm I e ω))) = f' (NamePerm.ofPerm I e ω) :=
    hf' (NamePerm.fine_extend_restrict _)
  have h₂ : f (extend I (NamePerm.restrict I ω)) = f ω := hf (NamePerm.fine_extend_restrict _)
  rw [← h₁, NamePerm.restrict_ofPerm, he, h₂]
theorem exists_renaming_of_perm (σ : Equiv.Perm N) (hσ : ∀ n, Alphabet.size (σ n) = Alphabet.size n)
    (S : Finset N) (hS : ∀ n ∉ S, σ n = n) : ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n) : ℕ) = ω n) ∧
      ∀ I : Finset N, (fine I).move g = fine (I.image σ) ∧ (off I).move g = off (I.image σ) :=
  ⟨NamePerm.nameAct σ hσ, NamePerm.renaming_nameAct hσ hS, NamePerm.nameAct_apply hσ,
    fun I => ⟨NamePerm.move_fine_nameAct hσ I, NamePerm.move_off_nameAct hσ I⟩⟩
end General

theorem stab_mul (Z : Var Name) {g h : GG Name} (hg : ∀ ω, Z (g.1 ω) ω) (hh : ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g * h).1 ω) ω := Z.trans' (hg _) (hh ω)
theorem stab_inv (Z : Var Name) {g : GG Name} (hg : ∀ ω, Z (g.1 ω) ω) (ω) : Z ((g⁻¹).1 ω) ω := by
  simpa using Z.symm' (hg (g.1⁻¹ ω))
def stab (Z : Var Name) : Subgroup (GG Name) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => stab_mul Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => stab_inv Z hg

theorem exists_swap (J A : Finset Name) : ∃ σ : Equiv.Perm Name, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := NamePerm.exists_swap J A

def Name.emb (c : ℕ) (n : Name) : Name := (n.1, Nat.pair c n.2)
theorem Name.emb_inj {c c' : ℕ} {n n' : Name} (h : Name.emb c n = Name.emb c' n') : c = c' ∧ n = n' := by
  obtain ⟨hc, h₂⟩ := Nat.pair_eq_pair.1 (congrArg Prod.snd h :)
  exact ⟨hc, Prod.ext (congrArg Prod.fst h :) h₂⟩
def Name.res (c : ℕ) (ω : Omega Name) : Omega Name := fun n => ω (Name.emb c n)
def Name.offCopy (c : ℕ) : Var Name := Setoid.ker fun (ω : Omega Name) (n : {n // ∀ m, Name.emb c m ≠ n}) => ω n
def LeveledPartitionParty.copy (c : ℕ) (x : LeveledPartitionParty Name) : LeveledPartitionParty Name := fun t =>
  if t ≤ 0 then Setoid.comap (Name.res c) (x t) ⊓ Name.offCopy c else Setoid.comap (Name.res c) (x t)
private theorem comap_res_off_inf_offCopy (c : ℕ) (I : Finset Name) :
    Setoid.comap (Name.res c) (off I) ⊓ Name.offCopy c = off (I.image (Name.emb c)) := by
  ext a b
  constructor
  · rintro ⟨h₁, h₂⟩
    refine Supp.off_iff.2 fun n hn => ?_
    by_cases copy : ∃ m, Name.emb c m = n
    · obtain ⟨m, rfl⟩ := copy
      exact Supp.off_iff.1 h₁ m fun hm => hn (Finset.mem_image_of_mem _ hm)
    · exact congrFun h₂ ⟨n, fun m hm => copy ⟨m, hm⟩⟩
  · intro h
    refine ⟨Supp.off_iff.2 fun m hm => Supp.off_iff.1 h (Name.emb c m) fun mem => ?_,
      funext fun n => Supp.off_iff.1 h n fun mem => ?_⟩
    · obtain ⟨m', hm', e⟩ := Finset.mem_image.1 mem
      exact hm ((Name.emb_inj e).2 ▸ hm')
    · obtain ⟨m, -, e⟩ := Finset.mem_image.1 mem
      exact n.2 m e

theorem exists_renaming_copy (c : ℕ) (I : Finset Name) : ∃ g : GG Name,
    (fine I).move g.1 = fine (I.image (Name.emb c)) ∧ (off I).move g.1 = off (I.image (Name.emb c)) ∧
      ∀ x : LeveledPartitionParty Name, x.IsOn I → x.copy c = x.move g.1 := by
  obtain ⟨σ, S, keep, onI, fix⟩ :=
    NamePerm.exists_perm_extending I (Name.emb c) (fun _ _ _ _ e => (Name.emb_inj e).2) fun _ _ => rfl
  obtain ⟨g, hg, letters, moves⟩ := exists_renaming_of_perm σ (fun n => congrArg (· + 2) (keep n)) S fix
  have image : I.image σ = I.image (Name.emb c) := Finset.image_congr onI
  have agree (ω : Omega Name) : fine I (Name.res c ω) (g.symm ω) :=
    Supp.fine_iff.2 fun n hn => Fin.ext <| by
      rw [← letters (g.symm ω) n, g.apply_symm_apply]
      exact NamePerm.val_congr ω (onI n hn).symm
  have comap_eq {Y : Var Name} (hY : Y.IsVariableOn I) : Setoid.comap (Name.res c) Y = Y.move g := by
    ext a b
    exact NamePerm.on_congr hY (agree a) (agree b)
  refine ⟨⟨g, S, hg⟩, image ▸ (moves I).1, image ▸ (moves I).2, fun x hx => funext fun t => ?_⟩
  change LeveledPartitionParty.copy c x t = Var.move g (x t)
  rcases le_or_gt t 0 with ht | ht
  · rw [LeveledPartitionParty.copy, ite_eq_left ht, hx.neg t ht, Var.move_inf, (moves I).2, image, ← comap_res_off_inf_offCopy,
      ← comap_eq (Y := x.read I t) le_sup_right, ← inf_assoc]
    rfl
  · rw [LeveledPartitionParty.copy, ite_eq_right ht.not_ge, comap_eq (hx.pos t ht)]

end AbcFoundations
