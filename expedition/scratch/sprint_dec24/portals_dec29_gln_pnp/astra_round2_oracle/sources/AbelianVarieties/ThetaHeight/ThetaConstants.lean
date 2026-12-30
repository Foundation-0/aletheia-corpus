import AbelianVarieties.ThetaHeight.GaussMapHeight
import AbelianVarieties.EffectiveTheta.Theta.Main

set_option autoImplicit false

namespace ThetaHeightTheory
open ThetaBound NumberField Module

def ThetaPoly : Prop :=
  ∀ g, ∃ M₀ B : ℕ, M₀ ≠ 0 ∧ 8 ∣ M₀ ∧ ∀ M, M ≠ 0 → M₀ ∣ M → ∃ A : ℕ, ThetaAt g M fun d => A * d ^ B

theorem thetaPoly_of {G : ℕ → ℕ} (h : GaussHyp.GaussWith G fun n d => G n * d ^ (G n + 1)) : ThetaPoly := fun g => by
  obtain ⟨N, c, -, -, hN⟩ := tangentBoundEff
  obtain ⟨N0, N8, hI, hH⟩ := hN g
  obtain ⟨m, s, k⟩ : ∃ m s : ℕ, ∀ M, M ≠ 0 → N g * m.factorial ∣ M → ThetaAt g M fun d =>
      s * (c g M + 1) * d + ∑ n ∈ Finset.range s, G n * d ^ (G n + 1) :=
    ⟨_, _, fun M M0 hM => thetaAt_of_dvd h tangentKernel torsionRational torsionDense
      (equations_of tangentKernel torsionRational torsionDense) (even_iff_two_dvd.2 (dvd_trans (by norm_num) N8)) hI M0
      hM (hH M M0 ((dvd_mul_right _ _).trans hM))⟩
  refine ⟨_, ∑ n ∈ Finset.range s, G n + 1, mul_ne_zero N0 m.factorial_ne_zero, N8.mul_right _, fun M M0 hM =>
    ⟨s * (c g M + 1) + ∑ n ∈ Finset.range s, G n, fun L _ _ z => (k M M0 hM L z).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ?_) (add_nonneg zero_le_one
        (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L)))))⟩⟩
  beta_reduce
  rw [add_mul, Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    (Finset.sum_le_sum fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right finrank_pos
      (Nat.succ_le_succ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn))))

theorem thetaPoly : ThetaPoly := thetaPoly_of gaussPoly

end ThetaHeightTheory
