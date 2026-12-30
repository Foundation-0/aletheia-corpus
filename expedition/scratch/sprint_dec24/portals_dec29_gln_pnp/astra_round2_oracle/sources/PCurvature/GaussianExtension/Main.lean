import PCurvature.GaussianExtension.ExtensionOfSections
import PCurvature.GaussianExtension.PowerSeriesSets

noncomputable section
namespace PCurvatureTheory.Gain
open Metric PowerSeries Function
variable {P : Finset ℂ} {e : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] (ι : Type) [Fintype ι] [DecidableEq ι]

theorem exists_ladder (h₀ : 0 ∉ P) (he : 0 < e) (ν : ℕ) {D : ℕ} (hD : 0 < D) : ∃ C ≥ ν, ∀ (M : (τ → ℂ) → Cochain P (Matrix ι ι ℂ)) (N : ℕ), 0 < N →
    (∀ t, IsRep e (M t)) → (∀ i j a b, Differentiable ℂ (M · i j a b)) → (∀ t, ∀ k ≥ N, ‖t‖ ≤ 2 ^ k → ∀ i j a b, ‖M t i j a b‖ ≤ 2 ^ (D * k)) →
      Ladder C N fun t k => {y a | (y ∈ germs (M t) (pole P · ^ k)) (a)} := by
  obtain ⟨C₁, cauchy⟩ := Germ.coeff_le h₀
  obtain ⟨C₂, span⟩ := Germ.exists_span h₀ he ι
  obtain ⟨C₃, extend⟩ := exists_extends ι h₀ he
  obtain ⟨C, hν, h₁, h₂, h₃⟩ : ∃ C ≥ ν, C₁ ≤ C ∧ C₂ * D ≤ C ∧ C₃ * D * 7 ≤ C := ⟨ν + C₁ + C₂ * D + C₃ * D * 7, by omega⟩
  refine ⟨C, hν, fun M N hN rep holo le => ?_⟩
  have up {t y k l} (h : y ∈ germs (M t) (pole P · ^ k)) (le : k ≤ l) : y ∈ germs (M t) (pole P · ^ l) :=
    Germ.mono h fun z _ => pow_le_pow_right₀ (one_le_pole P z) le
  constructor
  · rintro t k l h _ ⟨y, hy, a, rfl⟩
    exact ⟨y, up hy h, a, rfl⟩
  · rintro t k _ ⟨y, hy, a, rfl⟩ j
    exact (cauchy ι (M t) 1 k y (by simpa) a j).trans (by rw [one_mul]; gcongr)
  · intro t k hk ht
    obtain ⟨s, hs, mem⟩ := span _ _ (rep t) (le t k hk ht) (Nat.mul_pos hD (by omega))
    refine ⟨s, hs.trans (by rw [← mul_assoc]; gcongr), ?_⟩
    rintro _ ⟨y, hy, a, rfl⟩
    exact mem y (up hy (Nat.le_mul_of_pos_left _ hD)) a
  rintro t k R i hk ht hR _ ⟨y, hy, a, rfl⟩
  have k₀ : 0 < k := by omega
  have kR : k ≤ R * k := Nat.le_mul_of_pos_left _ hR
  have ti (j) : ‖t j‖ ≤ 2 ^ (R * k) := ((norm_le_pi_norm t j).trans ht).trans (pow_le_pow_right₀ one_le_two kR)
  have pos : (0 : ℝ) < 2 ^ (R * k) := by positivity
  let T (u : ℂ) := update t i (t i + 32 * 2 ^ (R * k) * u)
  have T₀ : T 0 = t := by simp [T]
  have hT : Differentiable ℂ T := differentiable_pi.2 fun j => by
    by_cases h : j = i <;> simp only [T, update_apply, h, ite_true, ite_false] <;> fun_prop
  obtain ⟨Y, rfl, hY⟩ := extend (fun u => M (T u)) (D * (7 * k)) R (by positivity) hR
    ⟨fun u => rep _, fun i j a b => (holo i j a b).comp hT, fun u hu => by
      rw [show R * (D * (7 * k)) = D * (7 * (R * k)) by ring]
      refine le _ _ (by omega) (le_trans (b := 2 ^ (R * k + 6)) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_) (pow_le_pow_right₀ one_le_two (by omega)))
      simp only [T, update_apply, pow_add]
      split_ifs
      · refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, norm_pow, Complex.norm_ofNat]
        nlinarith [ti i]
      · linarith [ti j]⟩
    (by rw [T₀]; exact le t _ (by omega) (ht.trans (pow_le_pow_right₀ one_le_two (by omega)))) y (by rw [T₀]; exact up hy (by nlinarith))
  let u (z : ℂ) := (z - t i) / (32 * 2 ^ (R * k))
  have hu : Set.MapsTo u (closedBall 0 (2 ^ (R * k))) (ball 0 (1 / 8)) := fun z hz => by
    simp only [u, mem_ball_zero_iff, norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
    rw [div_lt_iff₀ (by positivity)]
    linarith [norm_sub_le z (t i), ti i, mem_closedBall_zero_iff.1 hz]
  refine ⟨fun z => (((2 : ℂ) ^ (C * R ^ 2 * k))⁻¹ • Y (u z)) a, by simp [u], fun j => ((hY.holo a j).comp (by fun_prop) hu).const_mul _, fun z hz => ⟨_, ?_, a, rfl⟩⟩
  rw [show update t i z = T (u z) by simp only [T, u]; rw [mul_div_cancel₀ _ (by simp), add_sub_cancel]]
  refine Germ.mono (Germ.smul_mem (hY.mem _ (hu hz)) _) fun x _ => ?_
  rw [cost_gaussianBound_pow, norm_inv, norm_pow, Complex.norm_ofNat, inv_mul_le_iff₀ (by positivity), ← pow_mul]
  exact mul_le_mul (pow_le_pow_right₀ one_le_two (by linarith [Nat.mul_le_mul_right (R ^ 2 * k) h₃]))
    (pow_le_pow_right₀ (one_le_pole P x) (by linarith [Nat.mul_le_mul_right k h₃])) (pow_pos (pole_pos P x) _).le (by positivity)

end PCurvatureTheory.Gain
