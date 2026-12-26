/- Reading edition
Compares valuations of copied and doubly copied labeled tensors under placements,
including order swapping, collapsing duplicates, segment monotonicity, and convexity of
the valuation in the new vertex position.
-/

module

public import P.Auxiliary.L.LabelCopyTensorConstructionsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorLabelExtension
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section TensorValuation2
variable (F : TensorValuation P) (y : V → P) (q p : P)

theorem val_le_copy_label_at_source :
    F.val (mkLabeled T y) ≤ F.val (mkLabeled (copyLabel T u c) (extendLabels (y u) y)) := by
  have e : extendLabels (y u) y = y ∘ fun o => o.getD u := by funext o; cases o <;> rfl
  rw [e]
  exact F.val_le_of_factorization _ T _ (fun _ _ => 1) (fun _ x => (x, c x)) (fun z => by simp [copyLabel]) y

theorem val_extend_twice_swap_le :
    F.val (mkLabeled (copyColorTwiceTensor T u c) (extendLabelsTwice q p y)) ≤ F.val (mkLabeled (copyColorTwiceTensor T u c) (extendLabelsTwice p q y)) := by
  have e :
      extendLabelsTwice p q y = extendLabelsTwice q p y ∘ fun o => o.elim (some none) (·.elim none (some ∘ some)) := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e]
  exact F.val_le_of_factorization _ _ _ (fun _ _ => 1) (fun _ x => x) (fun z => by
    simp only [copyColorTwiceTensor, prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem val_double_copy_at_source_le :
    F.val (mkLabeled (copyColorTwiceTensor T u c) (extendLabelsTwice (y u) p y)) ≤ F.val (mkLabeled (copyLabel T u c) (extendLabels p y)) := by
  have e : extendLabelsTwice (y u) p y = extendLabels p y ∘ fun o => o.elim (some u) id := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e, ← F.push']
  refine F.val_le_of_factorization id _ _ (fun o w => if o = some u ∧ c (w (some (some u))).1 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single (some u) (fun o h => by simp [h])]
  simp only [push, copyColorTwiceTensor, copyLabel, id]
  split_ifs <;> simp_all

theorem val_double_copy_same_point_le :
    F.val (mkLabeled (copyColorTwiceTensor T u c) (extendLabelsTwice p p y)) ≤ F.val (mkLabeled (copyLabel T u c) (extendLabels p y)) := by
  have e : extendLabelsTwice p p y = extendLabels p y ∘ fun o => o.elim none id := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e, ← F.push']
  refine F.val_le_of_factorization id _ _ (fun o w => if o = none ∧ (w (some none)).2 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single none (fun o h => by simp [h])]
  simp only [push, copyColorTwiceTensor, copyLabel, id]
  split_ifs <;> simp_all
end TensorValuation2

variable (F : Flat)

theorem convexOn_val_extend_labels {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W]
    [∀ o, Fintype (Y o)] (S : (∀ o, Y o) → ℚ) (y : W → EuclideanPlane) :
    ConvexOn ℝ Set.univ fun q => F.val (mkLabeled S (extendLabels q y)) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have e : extendLabels (s • a + t • b) y = s • extendLabels a y + t • extendLabels b y := by
    funext o; cases o <;> simp [Convex.combo_self hst]
  simpa only [e] using (F.convexOn_val S).2 trivial trivial hs ht hst

theorem val_extend_twice_le_of_mem_segment {y : V → EuclideanPlane} {a b : EuclideanPlane} (ha : a ∈ segment ℝ (y u) b) :
    F.val (mkLabeled (copyColorTwiceTensor T u c) (extendLabelsTwice a b y)) ≤ F.val (mkLabeled (copyLabel T u c) (extendLabels b y)) :=
  ((convexOn_val_extend_labels F (copyColorTwiceTensor T u c) (extendLabels b y)).le_on_segment trivial trivial ha).trans
    (max_le (val_double_copy_at_source_le T u c F.toTensorValuation y b) (val_double_copy_same_point_le T u c F.toTensorValuation y b))

end AuxiliaryTheory.PlanarValuation.TensorLabelExtension
