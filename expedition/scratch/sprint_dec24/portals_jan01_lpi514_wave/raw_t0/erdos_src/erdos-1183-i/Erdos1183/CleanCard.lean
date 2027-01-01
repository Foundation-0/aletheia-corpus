import Erdos1183.CleanRecover
import Mathlib.Data.Fintype.BigOperators

/-!
Reusable finite counting rules. The weighted version leaves denominators
untouched, avoiding a roundoff error for each class or observation tag.
-/
namespace Erdos1183.Fast
open Finset
open scoped Classical

section
variable {α β γ : Type*}

theorem card_by_tag (T : Finset α) (tags : Finset β) (f : α → β)
    (h : ∀ x ∈ T, f x ∈ tags) {a b : ℕ}
    (hc : ∀ S : Finset α, S ⊆ T → (∀ x ∈ S, ∀ y ∈ S, f x = f y) → a*S.card ≤ b) :
    a*T.card ≤ tags.card*b := by
  have hm : Set.MapsTo f ↑T ↑tags := h
  rw [card_eq_sum_card_fiberwise hm, mul_sum]
  calc
    _ ≤ ∑ _ ∈ tags, b := by
      apply sum_le_sum
      intro i _
      apply hc _ (filter_subset _ _)
      intro x hx y hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    _ = _ := by simp

theorem card_image_by_tag [DecidableEq γ] (T : Finset α) (tags : Finset β)
    (g : α → γ) (f : α → β) (h : ∀ x ∈ T, f x ∈ tags)
    (hc : ∀ x ∈ T, ∀ y ∈ T, f x = f y → g x = g y) :
    (T.image g).card ≤ tags.card := by
  have hs : ∀ z : T.image g, ∃ x ∈ T, g x = z.val :=
    fun z => mem_image.mp z.property
  let rep (z : T.image g) := (hs z).choose
  let tag (z : T.image g) : tags := ⟨f (rep z), h _ (hs z).choose_spec.1⟩
  apply card_le_card_of_injective (f := tag)
  intro x y he
  apply Subtype.ext
  exact (hs x).choose_spec.2.symm.trans ((hc _ (hs x).choose_spec.1 _
    (hs y).choose_spec.1 (congrArg Subtype.val he)).trans (hs y).choose_spec.2)

end

theorem interval_factor {a m H : ℕ} (T : Finset ℕ)
    (h : ∀ n ∈ T, a ≤ n ∧ n < a+m) :
    T.card ≤ (T.image (· % H)).card * (m/H+1) := by
  rw [← card_range (m/H+1), ← card_product]
  apply card_le_card_of_injOn (fun n => (n%H, (n-a)/H))
  · intro n hn
    obtain ⟨_,hu⟩ := h n hn
    exact mem_product.mpr ⟨mem_image_of_mem _ hn,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n-a ≤ m)))⟩
  · intro n hn l hl he
    obtain ⟨hr,hq⟩ := Prod.mk.inj he
    have hn' := (h n hn).1
    have hl' := (h l hl).1
    have hmod : (n-a)%H = (l-a)%H := by
      apply Nat.ModEq.add_left_cancel' a
      rw [Nat.add_sub_of_le hn', Nat.add_sub_of_le hl']
      exact hr
    have hd : n-a = l-a := by
      rw [← Nat.div_add_mod (n-a) H, ← Nat.div_add_mod (l-a) H, hq, hmod]
    omega

theorem interval_transfer {a m H U C : ℕ} (hm : H ≤ m) (T : Finset ℕ)
    (h : ∀ n ∈ T, a ≤ n ∧ n < a+m) (hc : U*(T.image (· % H)).card ≤ C*H) :
    U*T.card ≤ 2*C*m := by
  calc
    _ ≤ U*((T.image (· % H)).card * (m/H+1)) := Nat.mul_le_mul_left _ (interval_factor T h)
    _ = U*(T.image (· % H)).card * (m/H+1) := (Nat.mul_assoc _ _ _).symm
    _ ≤ C*H*(m/H+1) := Nat.mul_le_mul_right _ hc
    _ = C*(H*(m/H)+H) := by ring
    _ ≤ C*(m+m) := Nat.mul_le_mul_left C (Nat.add_le_add (Nat.mul_div_le m H) hm)
    _ = _ := by ring

end Erdos1183.Fast
