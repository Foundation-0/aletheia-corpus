module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

open Lean Elab Command in
local elab "if_missing " name:ident " => " command:command : command => do
  unless (← getEnv).contains name.getId do elabCommand command

open Finset

variable {ι α N : Type*} [AddCommMonoid N] [Preorder N] {f : ι → N} [DecidableEq α] [AddLeftMono N]
  {g : α → N} {s : Finset ι} {t : Finset α}

private theorem injOn_aux (e : ι → α) (he : Set.InjOn e s) (ht : image e s ⊆ t)
    (h : ∀ i ∈ s, f i ≤ g (e i)) (hg : ∀ a ∈ t, a ∉ image e s → 0 ≤ g a) :
    ∑ i ∈ s, f i ≤ ∑ a ∈ t, g a := by
  refine le_trans ?_ <| sum_le_sum_of_subset_of_nonneg ht hg
  rw [sum_image he]
  exact sum_le_sum h

if_missing Finset.sum_le_sum_of_injOn =>
  theorem Finset.sum_le_sum_of_injOn (e : ι → α) (he : Set.InjOn e s) (ht : image e s ⊆ t)
      (h : ∀ i ∈ s, f i ≤ g (e i)) (hg : ∀ a ∈ t, a ∉ image e s → 0 ≤ g a) :
      ∑ i ∈ s, f i ≤ ∑ a ∈ t, g a :=
    injOn_aux e he ht h hg
