import PCurvature.ZeroEstimate.Liouville.GSeries
import PCurvature.Hull.Statement

namespace PCurvatureTheory.Zero
open Polynomial Finset Real
variable {F ι τ κ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {S : Sys F ι} {N : κ → ℕ}

theorem Tempered.coeff_prod {μ : Type*} (s : Finset μ) {v : μ → κ → MvPolynomial τ F} (h : ∀ m α, Tempered N fun i => (v m i).coeff α) (α) :
    Tempered N fun i => (∏ m ∈ s, v m i).coeff α := by
  classical
  induction s using Finset.cons_induction generalizing α with
  | empty => exact const ((1 : MvPolynomial τ F).coeff α)
  | cons m s _ ih =>
    simp only [prod_cons, MvPolynomial.coeff_mul]
    exact sum _ fun _ => (h _ _).mul (ih _)

theorem Tempered.values [Fintype τ] (hS : S.IsG) {B : τ → Matrix ι ι F[X]} {n w : ℕ} {H : ℝ} {v : κ → MvPolynomial τ F}
    (Φ : ∀ i, Set ((Fin n → Fin (w * N i)) → F)) (low : ∀ i, ∀ ℓ ∈ Φ i, Hull.Low (exp (H * N i)) ℓ)
    (hv : ∀ i, v i ∈ values S B (Φ i) (N i)) (α) : Tempered N fun i => (v i).coeff α := by
  choose ℓ hℓ j a b _ e using hv
  simp only [e, value, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  refine sigma ((2 ^ w) ^ n) (fun i => ?_) (mul ?_ (coeff_prod _ (fun m α => ?_) α))
  · rw [pow_right_comm, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul 2]
    exact Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans Nat.lt_two_pow_self.le) _
  · refine mk ⟨1, fun _ => ⟨1, one_pos, by simp, fun p _ => by simpa using (low _ _ (hℓ p.1) p.2).1⟩⟩ (exp_nonneg |H|)
      fun p => (low _ _ (hℓ p.1) p.2).2.trans ?_
    rw [← exp_nat_mul, mul_comm]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg (by simp) (le_abs_self H) (by positivity) (abs_nonneg H))
  · have := pick (fun ab : ι × ι => (comp (GSeries.family hS B α ab.1 ab.2) (N' := fun p => N p.1)
      (fun p : Σ i, Fin n → Fin (w * N i) => p.2 m - j p.1 m) w fun p => by have := (p.2 m).2; rw [Nat.mul_succ, id]; omega).ite
        fun p => j p.1 m ≤ p.2 m) fun p => (a p.1 m, b p.1 m)
    convert this using 2 with p
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [termwise]

end PCurvatureTheory.Zero
