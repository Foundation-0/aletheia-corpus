module

public import AbcConjecture.Foundations.Tiling.HolderBound.Defs

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.HolderBound
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section pfun
variable (F : PFun P) (y : V → P) (q p : P)

theorem le_withHolder_self : F.val (at' T y) ≤ F.val (at' (withHolder T u c) (place₁ (y u) y)) := by
  have hy : place₁ (y u) y = y ∘ fun o : Option V => o.getD u := by
    ext (_ | v) <;> rfl
  rw [hy]
  exact F.le_of_reads (X := fun _ => X × I) (fun o : Option V => o.getD u) _ _ (fun _ _ => 1)
    (fun _ a => (a, c a)) (fun z => by simp [withHolder]) y

theorem two_comm : F.val (at' (two T u c) (place₂ q p y)) ≤ F.val (at' (two T u c) (place₂ p q y)) := by
  let h : Option (Option V) → Option (Option V) := fun o => o.elim (some none) fun o' => o'.elim none (some ∘ some)
  have hy : place₂ p q y = place₂ q p y ∘ h := by
    ext (_ | _ | v) <;> rfl
  rw [hy]
  exact F.le_of_reads (X := fun _ => X × I) h _ _ (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem two_le_at_leg :
    F.val (at' (two T u c) (place₂ (y u) p y)) ≤ F.val (at' (withHolder T u c) (place₁ p y)) := by
  have hy : place₂ (y u) p y = place₁ p y ∘ fun o => o.getD (some u) := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.res (Res.sub (fun o a => if o = some u ∧ c (a (some (some u))).1 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single (some u) (fun v _ hv => by simp [hv]) (by simp)]
  simp only [push, two, withHolder, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  split_ifs <;> simp_all

theorem two_le_at_holder :
    F.val (at' (two T u c) (place₂ p p y)) ≤ F.val (at' (withHolder T u c) (place₁ p y)) := by
  have hy : place₂ p p y = place₁ p y ∘ fun o => o.getD none := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.res (Res.sub (fun o a => if o = none ∧ (a (some none)).2 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single none (fun v _ hv => by simp [hv]) (by simp)]
  simp only [push, two, withHolder, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  by_cases h : c (z (some u) (some (some u))).1 = (z none (some none)).2
  · simp [h]
  · simp [h]
end pfun

variable (F : Flat)

theorem convexOn_place {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W] [∀ o, Fintype (Y o)]
    (S : (∀ o, Y o) → ℚ) (y : W → E2) : ConvexOn ℝ Set.univ fun q => F.val (at' S (place₁ q y)) := by
  refine ⟨convex_univ, fun q _ q' _ a b ha hb hab => ?_⟩
  have : place₁ (a • q + b • q') y = a • place₁ q y + b • place₁ q' y := by
    funext o
    rcases o with _ | v
    · rfl
    · exact (Convex.combo_self hab (y v)).symm
  simp only [this]
  exact (F.convexOn S).2 trivial trivial ha hb hab

theorem two_le {y : V → E2} {a b : E2} (ha : a ∈ segment ℝ (y u) b) :
    F.val (at' (two T u c) (place₂ a b y)) ≤ F.val (at' (withHolder T u c) (place₁ b y)) :=
  ((convexOn_place F (two T u c) (place₁ b y)).le_on_segment trivial trivial ha).trans
    (max_le (two_le_at_leg T u c F.toPFun y b) (two_le_at_holder T u c F.toPFun y b))

end AbcFoundations.Tiling.HolderBound
