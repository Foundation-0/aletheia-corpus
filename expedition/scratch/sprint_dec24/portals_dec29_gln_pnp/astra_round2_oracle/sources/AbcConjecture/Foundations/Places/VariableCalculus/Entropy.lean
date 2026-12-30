module

public import AbcConjecture.Foundations.Places.VariableCalculus.Variables
public import AbcConjecture.Foundations.HadamardValuedLattices.Entropy

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.VarCalculus
open Supp

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem prob_pos₃ {p : A → Prop} {a : A} (h : p a) : 0 < FiniteEntropy₂.pr p := by
  unfold FiniteEntropy₂.pr
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simpa using h⟩)) ?_
  exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)

private theorem prob_self_pos (f : A → α) (a : A) : 0 < FiniteEntropy₂.pr fun u => f u = f a := prob_pos₃ (a := a) rfl

private theorem prob_prod (p : A → Prop) (q : B → Prop) :
    FiniteEntropy₂.pr (fun z : A × B => p z.1 ∧ q z.2) = FiniteEntropy₂.pr p * FiniteEntropy₂.pr q := by
  classical
  unfold FiniteEntropy₂.pr
  rw [div_mul_div_comm, Fintype.card_prod, ← Nat.cast_mul, ← Nat.cast_mul, ← Finset.card_product]
  congr 3
  ext z
  simp

theorem H_prod [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    FiniteEntropy₂.H (fun z : A × B => (f z.1, g z.2)) = FiniteEntropy₂.H f + FiniteEntropy₂.H g := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hpt : ∀ z : A × B, -Real.log (FiniteEntropy₂.pr fun z' : A × B => (f z'.1, g z'.2) = (f z.1, g z.2)) =
      -Real.log (FiniteEntropy₂.pr fun a => f a = f z.1) + -Real.log (FiniteEntropy₂.pr fun b => g b = g z.2) := fun z => by
    simp only [Prod.mk.injEq]
    rw [prob_prod (fun a => f a = f z.1) fun b => g b = g z.2,
      Real.log_mul (prob_self_pos f _).ne' (prob_self_pos g _).ne', neg_add]
  rw [FiniteEntropy₂.H_eq_mean, FiniteEntropy₂.H_eq_mean f, FiniteEntropy₂.H_eq_mean g]
  simp only [hpt, Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  field_simp

theorem eq_of_H_le {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a') (e : FiniteEntropy₂.H f ≤ FiniteEntropy₂.H g)
    {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  have hsub : ∀ b, (Finset.univ.filter fun u => f u = f b) ⊆ Finset.univ.filter fun u => g u = g b :=
    fun b u hu => by simpa using h u b (by simpa using hu)
  have hpr : ∀ b, (FiniteEntropy₂.pr fun u => f u = f b) ≤ FiniteEntropy₂.pr fun u => g u = g b := fun b => by
    unfold FiniteEntropy₂.pr
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) hA.le
    convert Finset.card_le_card (hsub b)
  have hle : ∀ b ∈ Finset.univ, -Real.log (FiniteEntropy₂.pr fun u => g u = g b) ≤ -Real.log (FiniteEntropy₂.pr fun u => f u = f b) :=
    fun b _ => neg_le_neg (Real.log_le_log (prob_self_pos f b) (hpr b))
  rw [FiniteEntropy₂.H_eq_mean, FiniteEntropy₂.H_eq_mean, div_le_div_iff_of_pos_right hA] at e
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) e) a' (Finset.mem_univ _)
  have hcard := Real.log_injOn_pos (prob_self_pos g a') (prob_self_pos f a') (neg_injective heq)
  unfold FiniteEntropy₂.pr at hcard
  rw [div_left_inj' hA.ne', Nat.cast_inj] at hcard
  have hset := Finset.eq_of_subset_of_card_le (hsub a') (by convert hcard.le)
  have : a ∈ Finset.univ.filter fun u => f u = f a' := by rw [hset]; simpa using hg
  simpa using this

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [Alphabet N] [DecidableEq N] {I I' : Finset N} {Y Y' : Var N}

theorem fine_extend (I : Finset N) (ω : Omega N) : fine I (extend I fun n => ω n) ω :=
  fine_iff.2 fun n hn => by simp [extend, hn]

theorem ent_eq_H (I : Finset N) (Y : Var N) :
    ent I Y = FiniteEntropy₂.H fun a : (n : I) → Fin (Alphabet.size (n : N)) => Quotient.mk Y (extend I a) := by
  rw [ent, FiniteEntropy₂.H_eq_mean, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.nnratCast_dens, FiniteEntropy₂.pr]
  congr 5
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
  exact ⟨Y.symm', Y.symm'⟩

theorem ent_anti (I : Finset N) (h : Y ≤ Y') : ent I Y' ≤ ent I Y := by
  rw [ent_eq_H, ent_eq_H]
  exact FiniteEntropy₂.H_le_of_fun fun _ _ e => Quotient.sound (h (Quotient.exact e))

theorem ent_top (I : Finset N) : ent I (⊤ : Var N) = 0 := by
  rw [ent]
  exact Finset.expect_eq_zero fun a _ => by simp

theorem ent_eq_imp (hY : Y.IsVariableOn I) (h : Y ≤ Y') (e : ent I Y ≤ ent I Y') : Y = Y' := by
  rw [ent_eq_H, ent_eq_H] at e
  refine le_antisymm h fun a b hab => ?_
  have ha := hY (fine_extend I a)
  have hb := hY (fine_extend I b)
  have key := eq_of_H_le (fun _ _ e => Quotient.sound (h (Quotient.exact e))) e
    (a := fun n => a n) (a' := fun n => b n) (Quotient.sound (Y'.trans (h ha) (Y'.trans hab (Y'.symm (h hb)))))
  exact Y.trans (Y.symm ha) (Y.trans (Quotient.exact key) hb)

theorem ent_inf_of_disjoint (hd : Disjoint I I') (hY : Y.IsVariableOn I) (hY' : Y'.IsVariableOn I') :
    ent (I ∪ I') (Y ⊓ Y') = ent I Y + ent I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (Alphabet.size n)) hd
  have left : ∀ z, Y (extend (I ∪ I') (e z)) (extend I z.1) := fun z => hY (fine_iff.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_left _ hn
    rw [extend, extend, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_left _ hd hn hn')
  have right : ∀ z, Y' (extend (I ∪ I') (e z)) (extend I' z.2) := fun z => hY' (fine_iff.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_right _ hn
    rw [extend, extend, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_right _ hd hn hn')
  rw [ent_eq_H, ent_eq_H, ent_eq_H, ← H_prod, ← FiniteEntropy₂.H_comp_equiv e]
  refine FiniteEntropy₂.H_congr fun z z' => ?_
  simp only [Prod.mk.injEq, Function.comp_apply, Quotient.eq]
  exact ⟨fun h => ⟨Y.trans (left z) (Y.trans h.1 (Y.symm (left z'))),
      Y'.trans (right z) (Y'.trans h.2 (Y'.symm (right z')))⟩,
    fun h => ⟨Y.trans (Y.symm (left z)) (Y.trans h.1 (left z')),
      Y'.trans (Y'.symm (right z)) (Y'.trans h.2 (right z'))⟩⟩

theorem ent_of_subset (h : I ⊆ I') (hY : Y.IsVariableOn I) : ent I' Y = ent I Y := by
  have := ent_inf_of_disjoint (I' := I' \ I) (Y' := ⊤) Finset.disjoint_sdiff hY le_top
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, ent_top, add_zero] at this

end AbcFoundations.VarCalculus
