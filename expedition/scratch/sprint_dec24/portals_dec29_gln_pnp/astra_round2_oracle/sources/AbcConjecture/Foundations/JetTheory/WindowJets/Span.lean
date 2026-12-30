module

public import AbcConjecture.Foundations.Preliminaries.ConeSums.NearEquivalence
public import AbcConjecture.Foundations.Preliminaries.ConeSums.FiniteSums

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

inductive Span (S : M.F → M.F → Prop) : M.F → M.F → Prop
  | gen {x y} : S x y → Span S x y
  | zero : Span S 0 0
  | smul (c : ℝ≥0) {x y} : Span S x y → Span S (c • x) (c • y)
  | box {x y x' y'} : Span S x y → Span S x' y' → Span S (x ⊞₂ x') (y ⊞₂ y')

structure Gens (Ξ Ξ' : M.F) (ℬ : Set M.F) (S : M.F → M.F → Prop) : Prop where
  opp : Fil.Opp Ξ Ξ'
  flat : FlatCone ℬ
  keeps : ∀ y ∈ ℬ, Fil.Keeps Ξ Ξ' y
  mem : ∀ x y, S x y → y ∈ ℬ
  near : ∀ x y, S x y → Near Ξ x y
  ge : ∀ x y x' y', S x y → S x' y' → ip y y' ≤ ip x x'

variable {Ξ Ξ' : M.F} {ℬ : Set M.F} {S : M.F → M.F → Prop} {x y x' y' : M.F}

theorem Span.finsetBoxSum₃ {σ : Type} {s : Finset σ} {u v : σ → M.F} (h : ∀ i ∈ s, Span S (u i) (v i)) :
    Span S (finsetBoxSum s u) (finsetBoxSum s v) := by
  have list : ∀ l : List σ, (∀ i ∈ l, Span S (u i) (v i)) →
      Span S ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) := fun l hl => by
    induction l with
    | nil => exact .zero
    | cons a l ih => exact .box (hl a List.mem_cons_self) (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
  exact list _ fun i hi => h i (Finset.mem_toList.1 hi)

theorem Span.mem_cone {𝒦 : Set M.F} (h𝒦 : IsCone 𝒦) (hS : ∀ x y, S x y → x ∈ 𝒦) (h : Span S x y) : x ∈ 𝒦 := by
  induction h with
  | gen h => exact hS _ _ h
  | zero => exact h𝒦.zero
  | smul c _ ih => exact h𝒦.smul c _ ih
  | box _ _ ih ih' => exact h𝒦.box _ ih _ ih'

namespace Gens
variable (G : Gens Ξ Ξ' ℬ S)
include G

theorem span_mem (h : Span S x y) : y ∈ ℬ := by
  induction h with
  | gen h => exact G.mem _ _ h
  | zero => exact G.flat.zero
  | smul c _ ih => exact G.flat.smul c _ ih
  | box _ _ ih ih' => exact G.flat.box _ ih _ ih'

private theorem ge_of_gens {u v : M.F} (hv : v ∈ ℬ) (huv : ∀ x y, S x y → ip v y ≤ ip u x) (h : Span S x y) :
    ip v y ≤ ip u x := by
  induction h with
  | gen h => exact huv _ _ h
  | zero => simp
  | smul c _ ih => rw [coneInner_smul_right, coneInner_smul_right]; exact mul_le_mul_of_nonneg_left ih c.2
  | box h h' ih ih' =>
    rw [G.flat.add _ (G.span_mem h) _ (G.span_mem h') v hv]
    exact (add_le_add ih ih').trans (coneInner_box_superadditive _ _ _)

theorem span_ge (h : Span S x y) (h' : Span S x' y') : ip y y' ≤ ip x x' :=
  G.ge_of_gens (G.span_mem h) (fun a b hab => by
    rw [coneInner_comm y, coneInner_comm x]
    exact G.ge_of_gens (G.mem a b hab) (fun c d hcd => G.ge a b c d hab hcd) h) h'

theorem span_near (h : Span S x y) : Near Ξ x y := by
  induction h with
  | gen h => exact G.near _ _ h
  | zero => exact Near.refl Ξ 0
  | smul c _ ih => exact ih.smul c
  | box h h' ih ih' =>
    exact (near_inner_le_and_near_box G.opp (G.keeps _ (G.span_mem h)) (G.keeps _ (G.span_mem h')) ih ih').2 (G.span_ge h h')

theorem inner_eq_of_span (h : Span S x y) (h' : Span S x' y') : ip x x' = ip y y' :=
  le_antisymm (near_inner_le_and_near_box G.opp (G.keeps _ (G.span_mem h)) (G.keeps _ (G.span_mem h')) (G.span_near h) (G.span_near h')).1
    (G.span_ge h h')

theorem span_unique (h : Span S x y) (h' : Span S x' y) : x = x' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, G.inner_eq_of_span h h, G.inner_eq_of_span h' h', G.inner_eq_of_span h h']
  ring

theorem flatCone_span : FlatCone {x | ∃ y, Span S x y} where
  zero := ⟨0, .zero⟩
  smul := fun c _ ⟨_, h⟩ => ⟨_, h.smul c⟩
  box := fun _ ⟨_, h⟩ _ ⟨_, h'⟩ => ⟨_, h.box h'⟩
  add := fun _ ⟨_, h⟩ _ ⟨_, h'⟩ _ ⟨_, hz⟩ => by
    rw [G.inner_eq_of_span hz (h.box h'), G.inner_eq_of_span hz h, G.inner_eq_of_span hz h',
      G.flat.add _ (G.span_mem h) _ (G.span_mem h') _ (G.span_mem hz)]
end Gens

end AbcFoundations.JetTheory
