import Erdos1183.BarrierTarget

/-! Choosing one position of each distinct key loses at most its
maximum multiplicity. The choice is independent of the score. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
namespace Barrier
variable {A B D U V g x y : ℕ} {S' L H I : Finset ℕ}
    {ι Y Ξ : Type*} {v : ι} {a : Y} {p : Pins ι Y} {r s : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {α : Type} [Fintype α] {R : α → Record} {μ : Law α}
    {c d' : ℝ} {w o q : Bool} {z : Cut}
variable {τ β : Type*} [DecidableEq τ] [DecidableEq β] {T' : Finset τ} {f : τ → ℕ}

theorem choose_sites (T : Finset τ) (f : τ → ℕ) (p : ℕ → β)
    (hh : ∀ a ∈ T, (T.filter (fun b => p (f b) = p (f a))).card ≤ 2) :
    ∃ H ⊆ T.image f, Set.InjOn p ↑H ∧
      ∀ w : ℕ → ℝ, (∀ x ∈ T.image f, 0 ≤ w x) →
        (∀ x ∈ T.image f, ∀ y ∈ T.image f, p x = p y → w x = w y) →
        (∑ a ∈ T, w (f a)) ≤ 2 * ∑ x ∈ H, w x := by
  obtain ⟨R,hr,hu,he⟩ := ((↑(T.image f) : Set ℕ).surjOn_image p).exists_subset_injOn_image_eq
  lift R to Finset ℕ using (T.image f).finite_toSet.subset hr
  have hv : R.image p = (T.image f).image p := coe_injective (by simpa using he)
  refine ⟨R,coe_subset.mp hr,hu,?_⟩
  intro w hw hp
  have hm (a : τ) (ha : a ∈ T) : p (f a) ∈ R.image p :=
    hv.symm ▸ mem_image_of_mem p (mem_image_of_mem f ha)
  rw [← sum_fiberwise_of_maps_to hm (fun a => w (f a)),sum_image hu,mul_sum]
  apply sum_le_sum
  intro x hx
  have hx' : x ∈ T.image f := hr hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx'
  have hs := sum_congr (s₁ := T.filter (fun b => p (f b) = p (f a))) rfl
    (f := fun b => w (f b)) (g := fun _ => w (f a))
    (fun b hb => hp _ (mem_image_of_mem _ (mem_filter.mp hb).1) _ hx' (mem_filter.mp hb).2)
  rw [hs,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hh _ ha)) (hw _ hx')
end Barrier
end World
end
end Erdos1183
