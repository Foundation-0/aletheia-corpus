import Erdos1183.Ideal
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! An exact uniform coupling of ordered intervals in the lower-set lattice.
Switch every comparability component of the symmetric difference consisting
only of elements whose membership is free in both intervals. -/

namespace Erdos1183.Tree

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α]

noncomputable def box (C U : Finset α) : Finset (Finset α) :=
  (ideals α).filter fun X => C ⊆ X ∧ X ⊆ U

@[simp] theorem mem_box {C U X : Finset α} :
    X ∈ box C U ↔ IsIdeal X ∧ C ⊆ X ∧ X ⊆ U := by
  simp [box]

def differs (X Y : Finset α) (x : α) : Prop := ¬(x ∈ X ↔ x ∈ Y)

def moves (U C' : Finset α) (d : α → Prop) (x : α) : Prop :=
  ∃ S : α → Prop, S x ∧ ∀ y, S y →
    d y ∧ y ∈ U ∧ y ∉ C' ∧ ∀ z, d z → (y ≤ z ∨ z ≤ y) → S z

variable {C U C' U' X Y : Finset α} {x y : α} {d : α → Prop}

omit [Fintype α] in
theorem moves.data (h : moves U C' d x) : d x ∧ x ∈ U ∧ x ∉ C' := by
  obtain ⟨S, hx, hS⟩ := h
  obtain ⟨hd, hu, hc, _⟩ := hS x hx
  exact ⟨hd, hu, hc⟩

omit [Fintype α] in
theorem moves.step (h : moves U C' d x) (hy : d y) (hxy : x ≤ y ∨ y ≤ x) :
    moves U C' d y := by
  obtain ⟨S, hx, hS⟩ := h
  exact ⟨S, (hS x hx).2.2.2 _ hy hxy, hS⟩

theorem moves.of_diff (hX : X ∈ box C U) (hY : Y ∈ box C' U')
    (hx : x ∈ X) (hy : x ∉ Y) : moves U C' (differs X Y) x := by
  obtain ⟨iX, _, u⟩ := mem_box.mp hX
  obtain ⟨iY, c, _⟩ := mem_box.mp hY
  refine ⟨fun z => z ∈ X ∧ z ∉ Y, ⟨hx,hy⟩, ?_⟩
  intro a ha
  refine ⟨fun h => ha.2 (h.mp ha.1), u ha.1, fun h => ha.2 (c h), ?_⟩
  intro b hd hcmp
  rcases hcmp with hab | hba
  · have hnb : b ∉ Y := fun hb => ha.2 (iY hab hb)
    exact ⟨by_contra fun hn => hd ⟨fun h => False.elim (hn h), fun h => False.elim (hnb h)⟩, hnb⟩
  · have hb : b ∈ X := iX hba ha.1
    exact ⟨hb, fun hb' => hd ⟨fun _ => hb', fun _ => hb⟩⟩



noncomputable def choose (s : α → Prop) (X Y : Finset α) : Finset α :=
  Finset.univ.filter fun x => if s x then x ∈ Y else x ∈ X

omit [PartialOrder α] in
@[simp] theorem mem_choose {s : α → Prop} :
    x ∈ choose s X Y ↔ if s x then x ∈ Y else x ∈ X := by
  simp [choose]

omit [PartialOrder α] in
@[simp] theorem choose_twice (s : α → Prop) (X Y : Finset α) :
    choose s (choose s X Y) (choose s Y X) = X := by
  ext x
  by_cases h : s x <;> simp [h]

omit [PartialOrder α] in
@[simp] theorem differs_choose (s : α → Prop) (X Y : Finset α) :
    differs (choose s X Y) (choose s Y X) = differs X Y := by
  funext a
  by_cases h : s a <;> simp [differs,h,iff_comm]

theorem choose_ideal {s : α → Prop} (iX : IsIdeal X) (iY : IsIdeal Y)
    (h : ∀ a b, s a → differs X Y b → (a ≤ b ∨ b ≤ a) → s b) :
    IsIdeal (choose s X Y) := by
  intro a b hab hb
  rw [mem_choose] at hb ⊢
  by_cases hsb : s b
  · rw [ite_eq_left hsb] at hb
    have ha := iY hab hb
    by_cases hsa : s a
    · exact (ite_eq_left hsa).symm ▸ ha
    · rw [ite_eq_right hsa]
      by_contra hn
      exact hsa (h b a hsb (fun e => hn (e.mpr ha)) (Or.inr hab))
  · rw [ite_eq_right hsb] at hb
    by_cases hsa : s a
    · rw [ite_eq_left hsa]
      apply iY hab
      by_contra hn
      exact hsb (h a b hsa (fun e => hn (e.mp hb)) (Or.inl hab))
    · rw [ite_eq_right hsa]
      exact iX hab hb

noncomputable def couple (U C' : Finset α) (p : Finset α × Finset α) :
    Finset α × Finset α :=
  (choose (moves U C' (differs p.1 p.2)) p.1 p.2,
   choose (moves U C' (differs p.1 p.2)) p.2 p.1)

theorem couple_involutive (U C' : Finset α) : Function.Involutive (couple U C') := by
  rintro ⟨X,Y⟩
  simp [couple]

theorem couple_injective (U C' : Finset α) : Function.Injective (couple U C') :=
  (couple_involutive U C').injective


theorem couple_spec (hc : C ⊆ C') (hu : U ⊆ U')
    (hX : X ∈ box C U) (hY : Y ∈ box C' U') :
    (couple U C' (X,Y)).1 ∈ box C U ∧ (couple U C' (X,Y)).2 ∈ box C' U' ∧
    (couple U C' (X,Y)).1 ⊆ Y ∧ X ⊆ (couple U C' (X,Y)).2 := by
  let s := moves U C' (differs X Y)
  have iX := mem_box.mp hX
  have iY := mem_box.mp hY
  have step : ∀ a b, s a → differs X Y b → (a ≤ b ∨ b ≤ a) → s b :=
    fun _ _ h hd hc => moves.step h hd hc
  have step' : ∀ a b, s a → differs Y X b → (a ≤ b ∨ b ≤ a) → s b :=
    fun a b h hd hc => step a b h (fun he => hd he.symm) hc
  have ha : choose s X Y ⊆ Y := by
    intro a h
    rw [mem_choose] at h
    by_cases he : s a
    · rwa [ite_eq_left he] at h
    · rw [ite_eq_right he] at h
      exact by_contra fun hn => he (moves.of_diff hX hY h hn)
  have hb : X ⊆ choose s Y X := by
    intro a h
    rw [mem_choose]
    by_cases he : s a
    · rwa [ite_eq_left he]
    · rw [ite_eq_right he]
      exact by_contra fun hn => he (moves.of_diff hX hY h hn)
  refine ⟨mem_box.mpr ⟨choose_ideal iX.1 iY.1 step, ?_, ?_⟩,
    mem_box.mpr ⟨choose_ideal iY.1 iX.1 step', ?_, ?_⟩, ha, hb⟩
  · intro a h
    change a ∈ choose s X Y
    have hn : ¬ s a := fun he => (moves.data he).2.2 (hc h)
    rw [mem_choose,ite_eq_right hn]
    exact iX.2.1 h
  · intro a h
    change a ∈ choose s X Y at h
    rw [mem_choose] at h
    by_cases he : s a
    · exact (moves.data he).2.1
    rw [ite_eq_right he] at h
    exact iX.2.2 h
  · intro a h
    change a ∈ choose s Y X
    have hn : ¬ s a := fun he => (moves.data he).2.2 h
    rw [mem_choose,ite_eq_right hn]
    exact iY.2.1 h
  · intro a h
    change a ∈ choose s Y X at h
    rw [mem_choose] at h
    by_cases he : s a
    · exact hu (moves.data he).2.1
    rw [ite_eq_right he] at h
    exact iY.2.2 h

end Erdos1183.Tree

