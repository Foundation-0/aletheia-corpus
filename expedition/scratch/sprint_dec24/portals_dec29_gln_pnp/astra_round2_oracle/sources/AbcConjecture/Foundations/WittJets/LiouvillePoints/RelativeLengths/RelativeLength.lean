module

public import AbcConjecture.Foundations.Places.ClosedSubobjects.Pure
public import AbcConjecture.Foundations.Places.ClosedSubobjects.Pure.IndexFunction

@[expose] public section

open scoped ENNReal

noncomputable section

namespace AbcFoundations.WindowLength
open Closed Purity

variable {T : Closed} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem rel_window_ne_top₂ (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) : T.rel S (T.win φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (rel_uniformizerPow_integers_ne_top ho hφ) (T.rel_anti_right S le_sup_right)

theorem relLength_win_triangle (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.win φ Z) ≤ T.rel X (T.win φ Y) + T.rel Y (T.win φ Z) := by
  refine (T.rel_triangle X (T.win φ Y) _).trans_eq (congrArg _ ?_)
  rw [win, sup_comm]
  exact T.rel_sup_of_le le_sup_right Y

theorem rel_le_add_defect (B S S' X : T.Sub ι) : T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') := by
  rw [add_comm]
  exact (T.rel_triangle B (S ⊔ S') X).trans
    (add_le_add le_rfl (le_self_add.trans (T.rel_sup_add_rel_inf_le S S' X)))

private theorem rel_inf_right_le (X Y Y' : T.Sub ι) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.rel_triangle X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf, add_comm]
  exact add_le_add (T.rel_inf_le X Y Y') le_rfl

private theorem rel_pow_eq_mul_rank (h : T.Pure S) (hφ : 0 ≤ φ) :
    T.rel S (T.pw φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.rk S) := by
  rw [← ofReal_ell h.2.1 hφ, (pure_iff_ell h.1 h.2.1).1 h φ hφ]

private theorem rk_nonneg (S : T.Sub ι) : 0 ≤ T.rk S := ENNReal.toReal_nonneg

private theorem rel_pow_modular (h : T.Pure S) (h' : T.Pure S') (hB : T.Pure B)
    (rk : T.rk B + T.rk (S ⊓ S') = T.rk S + T.rk S') (hφ : 0 ≤ φ) :
    T.rel B (T.pw φ (T.o.pow ι)) + T.rel (S ⊓ S') (T.pw φ (T.o.pow ι)) =
      T.rel S (T.pw φ (T.o.pow ι)) + T.rel S' (T.pw φ (T.o.pow ι)) := by
  have nonneg := fun X : T.Sub ι => mul_nonneg hφ (rk_nonneg X)
  rw [rel_pow_eq_mul_rank h hφ, rel_pow_eq_mul_rank h' hφ, rel_pow_eq_mul_rank hB hφ, rel_pow_eq_mul_rank (h.inf h') hφ,
    ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, rk, mul_add]

private theorem rel_inf_window_le (h : T.Pure S) (h' : T.Pure S') (hB : T.Pure B)
    (rk : T.rk B + T.rk (S ⊓ S') = T.rk S + T.rk S') (hφ : 0 ≤ φ) :
    T.rel (T.win φ S ⊓ T.win φ S') (T.win φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  have split := rel_piPow_o_eq_rel_window_add (S := T.win φ S ⊓ T.win φ S') (inf_le_inf le_sup_left le_sup_left) φ
  have modular := T.rel_modular (A := T.win φ S) (B := T.win φ S') le_sup_right le_sup_right
  rw [sup_idem, inf_idem, split, win, win, T.rel_sup_left, T.rel_sup_left, ← sup_sup_distrib_right, T.rel_sup_left,
    ← rel_pow_modular h h' hB rk hφ, ← add_assoc,
    ENNReal.add_left_inj (rel_uniformizerPow_integers_ne_top (h.inf h').2.1 hφ)] at modular
  have triangle := T.rel_triangle B (S ⊔ S') (T.pw φ (T.o.pow ι))
  rw [modular, add_comm] at triangle
  exact (ENNReal.add_le_add_iff_right (rel_uniformizerPow_integers_ne_top (sup_le h.2.1 h'.2.1) hφ)).1 triangle

theorem relLength_win_inf_le (h : T.Pure S) (h' : T.Pure S') (hB : T.Pure B)
    (rk : T.rk B + T.rk (S ⊓ S') = T.rk S + T.rk S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.win φ (S ⊓ S')) ≤ T.rel X (T.win φ S) + T.rel X (T.win φ S') + T.rel B (S ⊔ S') :=
  (T.rel_triangle X (T.win φ S ⊓ T.win φ S') _).trans
    (add_le_add (rel_inf_right_le X _ _) (rel_inf_window_le h h' hB rk hφ))

theorem mul_rk_le (h' : T.Pure S') (hB : T.Pure B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.rk B - T.rk S')) ≤ T.rel S (T.win φ S') + T.rel B (S ⊔ S') := by
  have split := rel_piPow_o_eq_rel_window_add le φ
  rw [rel_pow_eq_mul_rank hB hφ, rel_pow_eq_mul_rank h' hφ] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (rk_nonneg S')), split,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (T.win φ S') = 0 := T.rel_of_le le_sup_left
  simpa only [zero, add_zero] using rel_le_add_defect B S S' (T.win φ S')

end AbcFoundations.WindowLength
