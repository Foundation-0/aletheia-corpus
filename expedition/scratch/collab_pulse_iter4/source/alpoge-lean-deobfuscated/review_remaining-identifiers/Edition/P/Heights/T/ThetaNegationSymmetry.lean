/- Reading edition
Shows that negating a quarter-integer fraction gives another quarter-integer modulo
integers and that theta values at negated arguments equal phase-twisted values at shifted
characteristics. Derives a symmetric linear relation for negation.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
set_option autoImplicit false

namespace CanonicalHeights2.P.ThetaNegationSymmetry
open Transcendence.K
open Matrix hiding vec
theorem neg_quarter_eq_quarter_add_int (x : Fin 4) : ∃ (y : Fin 4) (z : ℤ), -(((x : ℕ) : ℝ) / (4 : ℕ)) = ((y : ℕ) : ℝ) / (4 : ℕ) + z := by
  fin_cases x
  exacts [⟨0, 0, by norm_num⟩, ⟨3, -1, by norm_num⟩, ⟨2, -1, by norm_num⟩, ⟨1, -1, by norm_num⟩]
theorem neg2 {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} (s : CellAssignment W) (b : LayeredIndex (Fin h) 4) :
    ∃ (b' : LayeredIndex (Fin h) 4) (t : ℚ), ∀ a, scaledTranslatedThetaChar 4 W (-a) b = ex t * scaledTranslatedThetaChar 4 W a b' := by
  choose y z c using neg_quarter_eq_quarter_add_int
  let b' : LayeredIndex (Fin h) 4 := (y ∘ b.1, y ∘ b.2)
  let l : (Fin h → ℤ) × (Fin h → ℤ) := (z ∘ b.1, z ∘ b.2)
  have q : -point2 b = point2 b' + localShiftPoint l := Prod.ext (funext fun i => c _) (funext fun i => c _)
  obtain ⟨t, ht⟩ : ∃ t : ℚ, sym (localShiftPoint l) (point2 b') = t :=
    ⟨(fun i => (l.1 i : ℚ)) ⬝ᵥ (Torsion5.hpq2 b').2 - (fun i => (l.2 i : ℚ)) ⬝ᵥ (Torsion5.hpq2 b').1, by simp [sym, localShiftPoint, point2, Torsion5.hpq2, dotProduct]⟩
  refine ⟨b', (l.1 ⬝ᵥ l.2 : ℤ) - t, fun a => ?_⟩
  have k := congrFun (translate_translate2 1 (point2 b') (localShiftPoint l) (Transcendence.K.thetaChar W)) (((4 : ℕ) : ℝ) • a)
  rw [s.translate_lattice_thetaChar, ← q, ht] at k
  have e1 : scaledTranslatedThetaChar 4 W (-a) b = translateWitt 1 (-point2 b) (Transcendence.K.thetaChar W) (((4 : ℕ) : ℝ) • a) := by
    have : sym (point2 b) (-(((4 : ℕ) : ℝ) • a)) = sym (-point2 b) (((4 : ℕ) : ℝ) • a) := by simp [sym]
    unfold scaledTranslatedThetaChar translateWitt
    rw [smul_neg, this, ← thetaChar_neg, neg_add, neg_neg]
  refine mul_left_cancel₀ (ex_ne_zero2 ((1 : ℝ) * ((t : ℝ) : ℂ))) ?_
  rw [e1, ← mul_assoc, ← ex_add2, show ((1 : ℝ) * ((t : ℝ) : ℂ) + (((l.1 ⬝ᵥ l.2 : ℤ) - t : ℚ) : ℂ)) = ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) by
    rw [Rat.cast_sub, Rat.cast_intCast, Complex.ofReal_ratCast, Complex.ofReal_one]; ring, ex_intCast2]
  refine k.symm.trans ?_
  simp only [scaledTranslatedThetaChar, translateWitt, Pi.smul_apply, smul_eq_mul]
  ring
theorem forAllThetaCoordinateModels_exists_negation_matrix : ForAllThetaCoordinateModels fun x _ _ => ∃ J : Matrix _ _ Q, (∀ a, NonzeroScalarProportional (x (-a)) (J *ᵥ x a)) ∧ ∀ a, 2 • a = 0 → J *ᵥ x a = x a := by
  intro h e W c ε θ hPeriodModel T _ x τ ρ P
  choose σ t ht using ThetaNegationSymmetry.neg2 hPeriodModel.sg
  let J : Matrix (LayeredIndex (Fin h) 4) (LayeredIndex (Fin h) 4) Q := of fun b j => if j = σ b then ε (t b) else 0
  have hMulVecEq : ∀ y b, (J *ᵥ y) b = ε (t b) * y (σ b) := fun y b => by simp [J, mulVec, dotProduct]
  have ne : ∀ {v} {s : ℂ} {y}, scaledTranslatedThetaChar 4 W v = s • y → s ≠ 0 := fun {v s y} k z =>
    hPeriodModel.sg.thetaTorsion_ne_zero (m := 4) (by decide) (by norm_num) v (by rw [k, z, zero_smul])
  have key : ∀ a v (s : ℂ), scaledTranslatedThetaChar 4 W v = s • (e ∘ x a) → ∀ b, scaledTranslatedThetaChar 4 W (-v) b = s * e ((J *ᵥ x a) b) := fun a v s k b => by
    rw [ht, k, hMulVecEq, map_mul, hPeriodModel.ex]
    simp only [Pi.smul_apply, Function.comp, smul_eq_mul]
    ring
  refine ⟨J, fun a => ?_, fun a a2 => ?_⟩ <;> obtain ⟨v, hvEq⟩ := QuotientAddGroup.mk_surjective (ρ a) <;>
    obtain ⟨s, k⟩ := P.val a v hvEq.symm
  · obtain ⟨s', k'⟩ := P.val (-a) (-v) (by rw [map_neg, ← hvEq]; rfl)
    have w : ∀ b, s' * e (x (-a) b) = s * e ((J *ᵥ x a) b) := fun b => (congrFun k' b).symm.trans (key a v s k b)
    obtain ⟨b, hbNeZero⟩ := Function.ne_iff.1 (hPeriodModel.sg.thetaTorsion_ne_zero (m := 4) (by decide) (by norm_num) (-v))
    have hProdNeZero : s' * e (x (-a) b) ≠ 0 := fun z => hbNeZero ((congrFun k' b).trans z)
    have hJxNeZero : (J *ᵥ x a) b ≠ 0 := fun z => hProdNeZero (by rw [w, z, map_zero, mul_zero])
    refine ⟨x (-a) b / (J *ᵥ x a) b, div_ne_zero (fun z => hProdNeZero (by rw [z, map_zero, mul_zero])) hJxNeZero, funext fun i => e.injective
      (mul_left_cancel₀ (ne k') ?_)⟩
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, ← mul_assoc, ← mul_div_assoc, w, w, mul_div_cancel_right₀ _ ((map_ne_zero e).2 hJxNeZero)]
  · have m : v + v ∈ ThetaArithmetic.T.standardLattice2 h := (QuotientAddGroup.eq_zero_iff _).1 (by
      rw [QuotientAddGroup.mk_add, hvEq, ← map_add, ← two_nsmul, a2, map_zero])
    obtain ⟨l, hl⟩ : ∃ l, localShiftPoint l = v + v := AddSubgroup.closure_induction (fun _ m => m) ⟨0, by ext <;> simp [localShiftPoint]⟩
      (by rintro _ _ - - ⟨l, rfl⟩ ⟨l', rfl⟩; exact ⟨l + l', by ext <;> simp [localShiftPoint]⟩)
      (by rintro _ - ⟨l, rfl⟩; exact ⟨-l, by ext <;> simp [localShiftPoint]⟩) m
    have w := hPeriodModel.sg.thetaTorsion_add_lattice (m := 4) (by decide) (-v) l
    have z : sym (-v) (v + v) = 0 := by simp [sym, dotProduct_comm v.1 v.2]
    rw [hl, neg_add_cancel_left, z, Complex.ofReal_zero, mul_zero, ex_zero2, one_smul] at w
    exact funext fun b => e.injective (mul_left_cancel₀ (ne k) ((key a v s k b).symm.trans (congrFun (w.symm.trans k) b)))
end CanonicalHeights2.P.ThetaNegationSymmetry
