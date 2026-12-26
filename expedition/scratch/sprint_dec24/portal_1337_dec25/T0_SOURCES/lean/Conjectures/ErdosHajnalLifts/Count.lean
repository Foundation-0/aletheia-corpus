import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Action.Defs

/-!
# A union bound for transversals
-/

namespace EHLifts

open Finset

section
variable {X α : Type} [Fintype X] [Fintype α] [DecidableEq α] [DecidableEq X]

theorem card_pair_le (a b : α) (hab : a ≠ b) (P : Finset (X × X)) :
    (Finset.univ.filter (fun τ : α → X => (τ a, τ b) ∈ P)).card ≤
      P.card * (Fintype.card X) ^ (Fintype.card α - 2) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · have : (Finset.univ.filter (fun τ : α → X => (τ a, τ b) ∈ P)) = ∅ := by
      ext τ; exact (hX.false (τ a)).elim
    rw [this]; simp
  have hpos : 0 < Fintype.card X := Fintype.card_pos
  have hinj : Set.InjOn
      (fun τ : α → X => ((τ a, τ b), fun c : {c // c ≠ a ∧ c ≠ b} => τ c.1))
      (Finset.univ.filter (fun τ : α → X => (τ a, τ b) ∈ P) : Set (α → X)) := by
    intro τ _ σ _ h
    have h1 := (Prod.ext_iff.mp h).1
    have h2 := (Prod.ext_iff.mp h).2
    have ha : τ a = σ a := (Prod.ext_iff.mp h1).1
    have hb : τ b = σ b := (Prod.ext_iff.mp h1).2
    funext c
    by_cases hca : c = a
    · subst hca; exact ha
    by_cases hcb : c = b
    · subst hcb; exact hb
    exact congrFun h2 ⟨c, hca, hcb⟩
  have hmap : ∀ τ ∈ (Finset.univ.filter (fun τ : α → X => (τ a, τ b) ∈ P)),
      ((τ a, τ b), fun c : {c // c ≠ a ∧ c ≠ b} => τ c.1) ∈
        P ×ˢ (Finset.univ : Finset ({c // c ≠ a ∧ c ≠ b} → X)) := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    simp [hτ]
  have h1 := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun] at h1
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  have hcard : Fintype.card {c // c ≠ a ∧ c ≠ b} ≤ Fintype.card α - 2 := by
    have h2 : Fintype.card {c // c ≠ a ∧ c ≠ b} + 2 ≤ Fintype.card α := by
      rw [Fintype.card_subtype]
      have hsub : (Finset.univ.filter (fun c : α => c ≠ a ∧ c ≠ b)) ∪ {a, b} = Finset.univ := by
        ext c; by_cases hca : c = a <;> by_cases hcb : c = b <;> simp [hca, hcb]
      have hdisj : Disjoint (Finset.univ.filter (fun c : α => c ≠ a ∧ c ≠ b)) {a, b} := by
        rw [Finset.disjoint_left]
        intro c hc hc'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
        rcases hc' with h | h
        · exact hc.1 h
        · exact hc.2 h
      have := Finset.card_union_of_disjoint hdisj
      rw [hsub, Finset.card_univ, Finset.card_pair hab] at this
      omega
    omega
  exact Nat.pow_le_pow_right hpos hcard


theorem card_fiber_eq {A B' : Type} [Fintype B'] [DecidableEq A] [DecidableEq B'] (S : Finset (A × B'))
    (a : A) :
    (S.filter (fun p => p.1 = a)).card = (Finset.univ.filter (fun y => (a, y) ∈ S)).card := by
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have : (a, p.2) = p := by rw [← hp.2]
    rw [this]; exact hp.1
  · intro p hp q hq h
    simp only [Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨(a, y), by simp [hy], rfl⟩

open scoped Classical in
/-- Union bound: if every transversal has a bad pair, some vertex has more than `B` bad
neighbors in another fiber. -/
theorem exists_dense_pair (E : α → α → X → X → Prop) (B : ℕ)
    (hB : Fintype.card α * (Fintype.card α - 1) * B < Fintype.card X)
    (hbad : ∀ τ : α → X, ∃ a b, a ≠ b ∧ E a b (τ a) (τ b)) :
    ∃ a b x, a ≠ b ∧ B < (Finset.univ.filter (fun y => E a b x y)).card := by
  by_contra hcon
  have hdeg : ∀ a b x, a ≠ b → (Finset.univ.filter (fun y => E a b x y)).card ≤ B := by
    intro a b x hab
    by_contra hh
    exact hcon ⟨a, b, x, hab, not_le.mp hh⟩
  set N := Fintype.card X with hN
  set f := Fintype.card α with hf
  let P : α → α → Finset (X × X) := fun a b => Finset.univ.filter (fun p => E a b p.1 p.2)
  have hP : ∀ a b, a ≠ b → (P a b).card ≤ N * B := by
    intro a b hab
    have := Finset.card_le_mul_card_image (f := Prod.fst) (P a b) B (by
      intro x _
      rw [card_fiber_eq]
      refine le_trans (le_of_eq ?_) (hdeg a b x hab)
      congr 1
      ext y
      simp [P])
    calc (P a b).card ≤ B * ((P a b).image Prod.fst).card := this
      _ ≤ B * N := Nat.mul_le_mul_left _ (Finset.card_le_univ _)
      _ = N * B := mul_comm _ _
  have hcover : (Finset.univ : Finset (α → X)) ⊆
      ((Finset.univ : Finset α).offDiag).biUnion
        (fun p => Finset.univ.filter (fun τ : α → X => (τ p.1, τ p.2) ∈ P p.1 p.2)) := by
    intro τ _
    obtain ⟨a, b, hab, h⟩ := hbad τ
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_filter]
    exact ⟨(a, b), hab, by simp [P, h]⟩
  have h1 : N ^ f ≤ ∑ p ∈ (Finset.univ : Finset α).offDiag,
      (N * B) * N ^ (f - 2) := by
    calc N ^ f = (Finset.univ : Finset (α → X)).card := by
          rw [Finset.card_univ, Fintype.card_fun]
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ ∑ p ∈ (Finset.univ : Finset α).offDiag,
          (Finset.univ.filter (fun τ : α → X => (τ p.1, τ p.2) ∈ P p.1 p.2)).card :=
          Finset.card_biUnion_le
      _ ≤ _ := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Finset.mem_offDiag] at hp
          exact (card_pair_le p.1 p.2 hp.2.2 (P p.1 p.2)).trans
            (Nat.mul_le_mul_right _ (hP p.1 p.2 hp.2.2))
  rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, smul_eq_mul, ← hf] at h1
  have hNpos : 0 < N := by omega
  have hXne : Nonempty X := Fintype.card_pos_iff.mp hNpos
  obtain ⟨a0, b0, hab0, _⟩ := hbad (fun _ => Classical.choice hXne)
  have hex : 2 ≤ f := by
    have : 1 < Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨a0, b0, hab0⟩
    omega
  obtain ⟨e, he⟩ : ∃ e, f = e + 2 := ⟨f - 2, by omega⟩
  have h2 : f * f - f = f * (f - 1) := by
    rw [Nat.mul_sub_one]
  have he2 : f - 2 = e := by omega
  rw [h2, he2] at h1
  have hpow : N ^ f = N * (N * N ^ e) := by
    rw [he]; ring
  have h3 : N * (N * N ^ e) ≤ (f * (f - 1) * B) * (N * N ^ e) := by
    rw [hpow] at h1
    calc N * (N * N ^ e) ≤ f * (f - 1) * (N * B * N ^ e) := h1
      _ = (f * (f - 1) * B) * (N * N ^ e) := by ring
  have h4 : 0 < N * N ^ e := Nat.mul_pos hNpos (pow_pos hNpos _)
  have h5 : N ≤ f * (f - 1) * B := by
    exact Nat.le_of_mul_le_mul_right h3 h4
  omega

end

end EHLifts
