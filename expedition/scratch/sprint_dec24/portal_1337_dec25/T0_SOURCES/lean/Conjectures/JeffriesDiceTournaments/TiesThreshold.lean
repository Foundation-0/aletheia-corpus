import Conjectures.JeffriesDiceTournaments.TiesTail
import Conjectures.JeffriesDiceTournaments.TiesReduce

/-!
# Jeffries dice ties: threshold kernels and the reduced law

`W e k θ = Z k θ + e cos (kθ)` has `(1/π)∫_0^π W = sgn k + e [k = 0]` (`integral_W`).
`sgnZ_affine` decomposes `sgn (c + d m)` as `sgn (m + c/d)` plus a tie bonus.
`imbalance_eq_integral_reduced`: if `d ∣ z - a` on the support, then with the reduced law
`redLaw p a d y = p (a + d y)`, `imbalance S p n = (1/π) ∫_0^π 𝔼_Y W_{e_n}(S^Y_n + ⌊na/d⌋, θ) dθ`,
`e_n = [d ∤ na]`. `E_W_eq` writes the integrand as
`cot(θ/2) Im(e^{iqθ} φ^n) + e Re(e^{iqθ} φ^n)` for `sin(θ/2) ≠ 0`.
-/

namespace JeffriesDiceTournaments.Ties

section
variable {S : Finset ℤ} {p : ℤ → ℝ}

/-- Kernel for the sign with a tie bonus `e` at zero: `Z k θ + e cos (kθ)`. -/
noncomputable def W (e : ℝ) (k : ℤ) (θ : ℝ) : ℝ := Z k θ + e * Real.cos (k * θ)

theorem integral_cos_int (k : ℤ) :
    ∫ θ in (0:ℝ)..Real.pi, Real.cos (k * θ) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ite_false]
    have : ∀ j : ℕ, 1 ≤ j → ∫ θ in (0:ℝ)..Real.pi, Real.cos (((j:ℤ) : ℝ) * θ) = 0 := by
      intro j hj; simpa using integral_cos_nat j hj
    rcases lt_or_gt_of_ne hk with h | h
    · have h2 := this (-k).toNat (by omega)
      have e : (((-k).toNat : ℤ) : ℝ) = -(k:ℝ) := by
        have : (((-k).toNat : ℤ)) = -k := Int.toNat_of_nonneg (by omega)
        rw [this]; push_cast; ring
      rw [e] at h2
      simpa [neg_mul, Real.cos_neg] using h2
    · have h2 := this k.toNat (by omega)
      have e : ((k.toNat : ℤ) : ℝ) = (k:ℝ) := by
        have : ((k.toNat : ℤ)) = k := Int.toNat_of_nonneg (by omega)
        rw [this]
      rwa [e] at h2

theorem integral_W (e : ℝ) (k : ℤ) :
    ∫ θ in (0:ℝ)..Real.pi, W e k θ = Real.pi * (sgnZ k + if k = 0 then e else 0) := by
  unfold W
  have hc : Continuous (fun θ : ℝ => Real.cos (k * θ)) := by fun_prop
  rw [intervalIntegral.integral_add ((continuous_Z k).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ : ℝ => e * Real.cos (k * θ)).intervalIntegrable _ _), integral_Z,
    intervalIntegral.integral_const_mul, integral_cos_int]
  split_ifs <;> ring

theorem sgnZ_affine {d : ℤ} (hd : 0 < d) (c m : ℤ) :
    sgnZ (c + d * m) = sgnZ (m + c / d) + (if c % d ≠ 0 ∧ m + c / d = 0 then 1 else 0) := by
  have h1 := Int.emod_add_mul_ediv c d
  have h2 := Int.emod_nonneg c hd.ne'
  have h3 := Int.emod_lt_of_pos c hd
  unfold sgnZ
  set q := c / d
  set b := c % d
  have e : c + d * m = d * (m + q) + b := by rw [← h1]; ring
  rw [e]
  rcases lt_trichotomy (m + q) 0 with h | h | h
  · have : d * (m + q) + b < 0 := by nlinarith
    have : ¬ (0 < d * (m + q) + b) := by omega
    simp [h, this, show ¬ (m + q = 0) by omega, show ¬ (0 < m + q) by omega, 
      show d * (m + q) + b < 0 by nlinarith]
  · rw [h]
    by_cases hb : b = 0
    · simp [hb]
    · have : 0 < b := lt_of_le_of_ne h2 (Ne.symm hb)
      simp [hb, this]
  · have : 0 < d * (m + q) + b := by nlinarith
    simp [h, this, show ¬ (m + q = 0) by omega]


theorem continuous_W (e : ℝ) (k : ℤ) : Continuous (W e k) := by
  unfold W
  have : Continuous (fun θ : ℝ => Real.cos (k * θ)) := by fun_prop
  exact (continuous_Z k).add (continuous_const.mul this)

theorem E_integral_swap (n : ℕ) (f : ℤ → ℝ → ℝ) (hf : ∀ m, Continuous (f m)) :
    E S p n (fun m => ∫ θ in (0:ℝ)..Real.pi, f m θ) =
      ∫ θ in (0:ℝ)..Real.pi, E S p n (fun m => f m θ) := by
  unfold E
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [intervalIntegral.integral_const_mul]
  · intro g _
    exact (continuous_const.mul (hf _)).intervalIntegrable _ _

theorem sgnZ_affine_integral {d : ℤ} (hd : 0 < d) (c m : ℤ) :
    sgnZ (c + d * m) =
      (1 / Real.pi) * ∫ θ in (0:ℝ)..Real.pi,
        W (if c % d ≠ 0 then 1 else 0) (m + c / d) θ := by
  rw [integral_W, sgnZ_affine hd]
  have hpi := Real.pi_ne_zero
  by_cases h1 : c % d ≠ 0 <;> by_cases h2 : m + c / d = 0 <;> simp [h1, h2]

/-- Exact formula for the imbalance after reduction to the span-one law. -/
theorem imbalance_eq_integral_reduced {a d : ℤ} (hd : 0 < d) (hdiv : ∀ z ∈ S, d ∣ z - a) (n : ℕ) :
    imbalance S p n = (1 / Real.pi) * ∫ θ in (0:ℝ)..Real.pi,
      E (redSupp S a d) (redLaw p a d) n
        (fun m => W (if (n * a) % d ≠ 0 then 1 else 0) (m + (n * a) / d) θ) := by
  rw [imbalance_eq_E, E_reduce hdiv]
  have : ∀ m : ℤ, sgnZ (n * a + d * m) = (1 / Real.pi) * ∫ θ in (0:ℝ)..Real.pi,
      W (if (n * a) % d ≠ 0 then 1 else 0) (m + (n * a) / d) θ := fun m =>
    sgnZ_affine_integral hd (n * a) m
  simp only [this]
  have h2 := E_integral_swap (S := redSupp S a d) (p := redLaw p a d) n
    (fun m θ => W (if (n * a) % d ≠ 0 then 1 else 0) (m + (n * a) / d) θ)
    (fun m => continuous_W _ _)
  have h3 : ∀ (g : ℤ → ℝ) (c : ℝ), E (redSupp S a d) (redLaw p a d) n (fun m => c * g m) =
      c * E (redSupp S a d) (redLaw p a d) n g := fun g c => E_const_mul n c g
  rw [h3 _ (1 / Real.pi), h2]


theorem Ec_re (n : ℕ) (g : ℤ → ℂ) : (Ec S p n g).re = E S p n (fun m => (g m).re) := by
  unfold Ec E
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Complex.re_ofReal_mul]

theorem Ec_shift_exp (n : ℕ) (q : ℤ) (θ : ℝ) :
    Ec S p n (fun m => Complex.exp ((((m + q : ℤ) : ℝ) * θ : ℝ) * Complex.I)) =
      Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I) * phi S p θ ^ n := by
  have : (fun m : ℤ => Complex.exp ((((m + q : ℤ) : ℝ) * θ : ℝ) * Complex.I)) =
      fun m : ℤ => Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I) *
        Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I) := by
    funext m; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this, ← Ec_exp]
  unfold Ec
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

theorem E_W_eq (n : ℕ) (e : ℝ) (q : ℤ) (θ : ℝ) (h : Real.sin (θ / 2) ≠ 0) :
    E S p n (fun m => W e (m + q) θ) =
      (Real.cos (θ / 2) / Real.sin (θ / 2)) *
          (Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I) * phi S p θ ^ n).im +
        e * (Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I) * phi S p θ ^ n).re := by
  rw [← Ec_shift_exp, Ec_im, Ec_re]
  unfold E
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  beta_reduce
  unfold W
  rw [Z_eq _ _ h, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  ring

end
end JeffriesDiceTournaments.Ties
