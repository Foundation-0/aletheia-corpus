module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Symbols
namespace NearestCritical
open Polynomial

variable {L : Type} [Field L]

theorem comp_affine_eq_taylor (g : L[X]) (a t : L) :
    g.comp (C a + C t * X) = (taylor a g).comp (C t * X) := by
  rw [taylor_apply, comp_assoc]
  congr 1
  simp only [add_comp, X_comp, C_comp]
  ring

theorem coeff_comp_affine (g : L[X]) (a t : L) (k : ℕ) :
    (g.comp (C a + C t * X)).coeff k = (hasseDeriv k g).eval a * t ^ k := by
  rw [comp_affine_eq_taylor, comp_C_mul_X_coeff, taylor_coeff]

theorem eval_derivative_comp_affine (g : L[X]) (a t b : L) :
    (derivative (g.comp (C a + C t * X))).eval b = t * (derivative g).eval (a + t * b) := by
  simp [derivative_comp, eval_comp]

theorem eval_one_comp_affine (g : L[X]) (x a : L) :
    (g.comp (C a + C (x - a) * X)).eval 1 = g.eval x := by
  simp [eval_comp]

end NearestCritical

open Polynomial NearestCritical in
theorem nearestCritical : NearestCritical := by
  intro L _ w g x a hx hax hnear
  have ht : x - a ≠ 0 := sub_ne_zero.mpr hax.symm
  have hwt : 0 < w (x - a) := w.pos ht
  refine ⟨by rw [eval_one_comp_affine, hx], ?_, ?_, ?_, coeff_comp_affine g a (x - a)⟩
  · rw [eval_derivative_comp_affine]
    congr 2
    ring
  · intro h
    have := hnear x h
    rw [sub_self, map_zero] at this
    exact absurd this (not_le.mpr hwt)
  · intro b hb
    rw [eval_derivative_comp_affine] at hb
    have hcrit : (derivative g).eval (a + (x - a) * b) = 0 := (mul_eq_zero.mp hb).resolve_left ht
    have h := hnear _ hcrit
    have hx' : x - (a + (x - a) * b) = (x - a) * (1 - b) := by ring
    rw [hx', map_mul, w.map_sub 1 b] at h
    exact (le_mul_iff_one_le_right hwt).mp (by simpa using h)

end AbcNumberFields.Extra.Towers.Symbols
