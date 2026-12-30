module

public import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

noncomputable section
namespace AbcFoundations.NamePerm
open Supp
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

def swapFun (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem swapFun_of_mem {n : α} (hn : n ∈ J) : swapFun J f n = f n := ite_eq_left hn

theorem swapFun_of_not_mem {n : α} (hn : n ∉ J ∪ J.image f) : swapFun J f n = n := by
  rw [Finset.notMem_union] at hn
  rw [swapFun, ite_eq_right hn.1, ite_eq_right hn.2]

theorem swapFun_apply (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    swapFun J f (f n) = n := by
  have mem := Finset.mem_image_of_mem f hn
  rw [swapFun, ite_eq_right (Finset.disjoint_left.1 hd mem), ite_eq_left mem]
  exact hf.leftInvOn_invFunOn hn

theorem swapFun_involutive (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (swapFun J f) := by
  intro n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [swapFun_of_mem hn, swapFun_apply hf hd hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [swapFun_apply hf hd hm, swapFun_of_mem hm]
  · rw [swapFun_of_not_mem hn, swapFun_of_not_mem hn]

theorem exists_involution {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  refine ⟨(swapFun_involutive hf hd).toPerm, fun n => ?_, Equiv.ext (swapFun_involutive hf hd),
    fun n hn => swapFun_of_mem hn, fun n hn => swapFun_of_not_mem hn⟩
  change label (swapFun J f n) = label n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [swapFun_of_mem hn, hl n hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [swapFun_apply hf hd hm, hl m hm]
  · rw [swapFun_of_not_mem hn]

end Swap

section Act
variable {N : Type} [Alphabet N] [DecidableEq N] {σ : Equiv.Perm N}

theorem size_symm (hσ : ∀ n, Alphabet.size (σ n) = Alphabet.size n) (n : N) :
    Alphabet.size (σ.symm n) = Alphabet.size n := by
  rw [← hσ, σ.apply_symm_apply]

theorem val_congr (ω : Omega N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by rw [h]

def nameAct (σ : Equiv.Perm N) (hσ : ∀ n, Alphabet.size (σ n) = Alphabet.size n) : Equiv.Perm (Omega N) where
  toFun ω n := (ω (σ.symm n)).cast (size_symm hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (val_congr ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (val_congr ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, Alphabet.size (σ n) = Alphabet.size n)

theorem nameAct_apply (ω : Omega N) (n : N) : (nameAct σ hσ ω (σ n) : ℕ) = ω n :=
  val_congr ω (σ.symm_apply_apply n)

theorem nameAct_symm_eq_iff {a b : Omega N} {n : N} :
    (nameAct σ hσ).symm a n = (nameAct σ hσ).symm b n ↔ a (σ n) = b (σ n) :=
  (Fin.cast_injective (hσ n)).eq_iff

theorem renaming_nameAct {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (nameAct σ hσ) S := by
  refine ⟨fun ω => off_iff.2 fun n hn => Fin.ext ?_, fun ω ω' e => fine_iff.2 fun n hn => ?_⟩
  · exact val_congr ω (σ.symm_apply_eq.2 (hS n hn).symm)
  · have mem : σ.symm n ∈ S := by
      by_contra out
      have := hS _ out
      rw [σ.apply_symm_apply] at this
      exact out (this ▸ hn)
    exact congrArg (Fin.cast (size_symm hσ n)) (fine_iff.1 e _ mem)

theorem move_fine_nameAct (I : Finset N) : (fine I).move (nameAct σ hσ) = fine (I.image σ) := by
  ext a b
  simp only [move_iff, fine_iff, nameAct_symm_eq_iff, Finset.forall_mem_image]

theorem move_off_nameAct (I : Finset N) : (off I).move (nameAct σ hσ) = off (I.image σ) := by
  ext a b
  simp only [move_iff, off_iff, nameAct_symm_eq_iff]
  rw [σ.surjective.forall (p := fun n => n ∉ I.image σ → a n = b n)]
  simp only [σ.injective.mem_finset_image]

end Act

instance : Nonempty Name := ⟨(0, 0)⟩

theorem exists_swap (J A : Finset Name) : ∃ σ : Equiv.Perm Name, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  let B := (A ∪ J).sup (fun n => n.2) + 1
  let f : Name → Name := fun n => (n.1, n.2 + B)
  have fresh : Disjoint (J.image f) (A ∪ J) := by
    refine Finset.disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    have : m.2 + B ≤ (A ∪ J).sup fun n => n.2 := Finset.le_sup (f := fun n : Name => n.2) hn'
    omega
  have inj : Set.InjOn f J := fun m _ n _ e =>
    Prod.ext (congrArg Prod.fst e :) (Nat.add_right_cancel (congrArg Prod.snd e :))
  obtain ⟨σ, keep, invol, onJ, fix⟩ := exists_involution (fun n : Name => n.1) inj
    (fresh.mono_right Finset.subset_union_right) fun _ _ => rfl
  have image : J.image σ = J.image f := Finset.image_congr onJ
  exact ⟨σ, keep, invol, image ▸ fresh, image ▸ fix⟩

theorem exists_perm_extending (I : Finset Name) (f : Name → Name) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm Name) (S : Finset Name), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, keep, invol, fresh, fix⟩ := exists_swap I (I.image f)
  have back (n) : σ (σ n) = n := congrArg (fun e : Equiv.Perm Name => e n) invol
  have image : (I.image σ).image (f ∘ σ) = I.image f := by
    rw [Finset.image_image]
    exact Finset.image_congr fun n _ => congrArg f (back n)
  have inj : Set.InjOn (f ∘ σ) (I.image σ : Finset Name) := by
    intro m hm n hn e
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
    simp only [Function.comp_apply, back] at e
    rw [hf hm' hn' e]
  obtain ⟨τ, keep', -, onJ, fix'⟩ := exists_involution (fun n : Name => n.1) inj
    (image ▸ (fresh.mono_right Finset.subset_union_left).symm) fun n hn => by
      obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
      rw [Function.comp_apply, back, hl n hn', keep]
  refine ⟨τ * σ, (I ∪ I.image σ) ∪ (I.image σ ∪ (I.image σ).image (f ∘ σ)), fun n => ?_, fun n hn => ?_,
    fun n hn => ?_⟩
  · exact (keep' _).trans (keep n)
  · rw [Equiv.Perm.mul_apply, onJ _ (Finset.mem_image_of_mem σ hn), Function.comp_apply, back]
  · rw [Finset.notMem_union] at hn
    rw [Equiv.Perm.mul_apply, fix n hn.1, fix' n hn.2]

end AbcFoundations.NamePerm
