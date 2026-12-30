import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I

open scoped MatrixGroups

namespace LieBracketBasis

theorem bracket_basis_zero_two : br ![1, 0, 0] ![0, 0, 1] = (2 : ℚ) • ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [br]

theorem bracket_basis_zero_one : br ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [br]

theorem five_a (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (hbr : ∀ p r, θ (br p r) = br (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • sq a c) (h2 : θ ![0, 0, 1] = mu • sq a' c') :
    lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
      θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • mulLin a c a' c' := by
  have hZ : θ ![0, 1, 0] = (lam * mu * (c * a' - a * c')) • mulLin a c a' c' := by
    have h2Z : (2 : ℚ) • θ ![0, 1, 0] = br (lam • sq a c) (mu • sq a' c') := by
      rw [← map_smul, ← bracket_basis_zero_two, hbr, h1, h2]
    have e : θ ![0, 1, 0] = (1 / 2 : ℚ) • ((2 : ℚ) • θ ![0, 1, 0]) := by
      rw [smul_smul]; norm_num
    rw [e, h2Z]
    ext j; fin_cases j <;> simp [br, sq, mulLin] <;> ring
  have h3 : θ ![1, 0, 0] = br (θ ![1, 0, 0]) (θ ![0, 1, 0]) := by rw [← hbr, bracket_basis_zero_one]
  rw [hZ, h1] at h3
  have hne : θ ![1, 0, 0] ≠ 0 := by
    intro h
    have h' := θ.injective (h.trans (map_zero θ).symm)
    have := congrFun h' 0
    simp at this
  rw [h1] at hne
  have c0 := congrFun h3 0
  have c2 := congrFun h3 2
  simp only [br, sq, mulLin, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at c0 c2
  have hac : a ≠ 0 ∨ c ≠ 0 := by
    by_contra hh
    rw [not_or, not_not, not_not] at hh
    apply hne
    rw [hh.1, hh.2]
    ext j; fin_cases j <;> simp [sq]
  have hW : lam * mu * (c * a' - a * c') ^ 2 = 1 := by
    rcases hac with ha | hc
    · have e : lam * a ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c0
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 ha)) e
      · linarith
    · have e : lam * c ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c2
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 hc)) e
      · linarith
  refine ⟨hW, ?_⟩
  rw [hZ]
  have hW0 : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  congr 1
  field_simp
  linear_combination hW

end LieBracketBasis

theorem I5a_holds : I5a := by
  intro θ lam mu a c a' c' hbr hl _ h1 h2
  exact LieBracketBasis.five_a θ lam mu a c a' c' hbr hl h1 h2

end ZilberPinkModularCurves.I

namespace ZilberPinkModularCurves.I

open scoped MatrixGroups

namespace LieBracketBasis

theorem single0 : (Pi.single 0 1 : Fin 3 → ℚ) = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp
theorem single1 : (Pi.single 1 1 : Fin 3 → ℚ) = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp
theorem single2 : (Pi.single 2 1 : Fin 3 → ℚ) = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

theorem five_b (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (hbr : ∀ p r, θ (br p r) = br (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • sq a c) (h2 : θ ![0, 0, 1] = mu • sq a' c') (z w : ℂ) :
    Psi θ z w =
      (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
        z * ((a : ℂ) - (c : ℂ) * w)) ^ 2 := by
  obtain ⟨hW, hZ⟩ := five_a θ lam mu a c a' c' hbr hl h1 h2
  have hW0 : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  have hmu : mu = 1 / (lam * (c * a' - a * c') ^ 2) := by
    field_simp; linear_combination hW
  have hWc : ((c * a' - a * c' : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hW0
  have hlc : ((lam : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [Psi, evalQuadratic, thetaC, Fin.sum_univ_three, single0, single1, single2, h1, h2, hZ, hmu]
  simp only [sq, mulLin, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast at hWc hlc ⊢
  field_simp
  ring

theorem bracket_push_eq_det_smul (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) :
    br (push g p) (push g r) =
      ((g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ)) • push g (br p r) := by
  ext j; fin_cases j <;> simp [br, push] <;> ring

theorem det_q (g : SL(2, ℤ)) : (g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℚ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem push_mul (g h : SL(2, ℤ)) (p : Fin 3 → ℚ) : push (g * h) p = push g (push h p) := by
  ext j; fin_cases j <;> simp [push, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem push_one (p : Fin 3 → ℚ) : push 1 p = p := by
  ext j; fin_cases j <;> simp [push]

theorem push_xi {n : ℕ} (γ' γ : Fin n → SL(2, ℤ)) (P : Piece n) (S0 : Finset (Fin n)) (k : S0) :
    push (γ' k) (xiArc γ P S0 k) = xiArc (γ' * γ) P S0 k := by
  ext j; fin_cases j <;> simp [push, xiArc, sq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end LieBracketBasis

theorem I5b_holds : I5b := by
  intro θ lam mu a c a' c' hbr hl _ h1 h2 z w
  exact LieBracketBasis.five_b θ lam mu a c a' c' hbr hl h1 h2 z w

theorem I5c_holds : I5c := by
  refine ⟨fun g p r => ?_, LieBracketBasis.push_mul, LieBracketBasis.push_one,
    fun n γ' γ P S0 k => LieBracketBasis.push_xi γ' γ P S0 k⟩
  rw [LieBracketBasis.bracket_push_eq_det_smul, LieBracketBasis.det_q, one_smul]

end ZilberPinkModularCurves.I
