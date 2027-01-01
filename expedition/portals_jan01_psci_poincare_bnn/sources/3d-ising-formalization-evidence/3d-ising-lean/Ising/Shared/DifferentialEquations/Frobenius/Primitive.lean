import Ising.Shared.DifferentialEquations.Frobenius.Series
import Ising.Shared.DifferentialEquations.Frobenius.ExpClass

/-!
# `θ`-primitives in the expansion class (stage INT of the local Frobenius theory)

The expansion class `FrobRatExp` is closed under `θ`-primitives: every member is `θ F` on some
interval `(0, r)` for a member `F`.  A logarithm is gained exactly at resonance:
`θ⁻¹ (s^μ log^k s) = s^μ Σ_{j ≤ k} (-1)^{k-j} (k!/j!) μ^{-(k-j+1)} log^j s` for `μ ≠ 0`, while
`θ⁻¹ (log^k s) = log^{k+1} s / (k + 1)`.

* `frobRatExp_exists_primitive_term` (locked): a primitive of one term `s^λ log^k s · h(s)`;
* `frobRatExp_exists_primitive` (proved from it): a primitive of any member of the class.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- A uniform bound for `|μ + N|⁻¹` over `N : ℕ` (at a resonant index the value is `0⁻¹ = 0`). -/
theorem frob_primitive_inv_bound (mu : ℝ) : ∃ D : ℝ, ∀ N : ℕ, |mu + N|⁻¹ ≤ D := by
  have ht : Tendsto (fun N : ℕ ↦ |mu + N|⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <| tendsto_abs_atTop_atTop.comp <|
      tendsto_atTop_add_const_left _ mu tendsto_natCast_atTop_atTop
  obtain ⟨D, hD⟩ := ht.bddAbove_range
  exact ⟨D, fun N ↦ hD ⟨N, rfl⟩⟩

/-- **First-order Frobenius step.** If `h` is analytic at `0` and its Taylor coefficients vanish
at the resonant indices (`μ + N = 0`), then `θ (x^μ H) = s^μ h` near `0⁺`, where `H` is analytic
at `0` with Taylor coefficients `tc h N / (μ + N)`; these vanish again at the resonant indices. -/
theorem frob_primitive_first_order (mu : ℝ) {h : ℝ → ℝ} (hh : AnalyticAt ℝ h 0)
    (hres : ∀ N : ℕ, mu + N = 0 → frobTc h N = 0) :
    ∃ H : ℝ → ℝ, AnalyticAt ℝ H 0 ∧ (∀ N : ℕ, mu + N = 0 → frobTc H N = 0) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), frobTheta (fun x ↦ x ^ mu * H x) s = s ^ mu * h s := by
  obtain ⟨C, Q, hQ, hb⟩ := frob_exists_geometric_bound_frobTc hh
  obtain ⟨D, hD⟩ := frob_primitive_inv_bound mu
  have hbound : ∀ N : ℕ, |frobTc h N / (mu + N)| ≤ C * D * Q ^ N := by
    intro N
    rw [abs_div, div_eq_mul_inv]
    calc |frobTc h N| * |mu + N|⁻¹ ≤ C * Q ^ N * D :=
          mul_le_mul (hb N) (hD N) (inv_nonneg.mpr (abs_nonneg _))
            ((abs_nonneg _).trans (hb N))
      _ = C * D * Q ^ N := by ring
  obtain ⟨H, hHa, hHc⟩ := frob_exists_analyticAt_of_geometric _ (C * D) Q hQ hbound
  have hc : ∀ N : ℕ, (mu + N) * frobTc H N = frobTc h N := by
    intro N
    rw [hHc N]
    by_cases hN : mu + N = 0
    · rw [hN, hres N hN, zero_mul]
    · field_simp
  refine ⟨H, hHa, fun N hN ↦ by rw [hHc N, hN, div_zero], ?_⟩
  have hmH : AnalyticAt ℝ (fun x ↦ mu * H x) 0 := analyticAt_const.mul hHa
  have hGa : AnalyticAt ℝ (fun x ↦ mu * H x + frobTheta H x) 0 :=
    hmH.add (frobTheta_analyticAt hHa)
  have hGh : (fun x ↦ mu * H x + frobTheta H x) =ᶠ[𝓝 0] h := by
    refine frob_eventuallyEq_of_frobTc_eq hGa hh fun N ↦ ?_
    rw [frobTc_add hmH (frobTheta_analyticAt hHa), frobTc_const_mul,
      frobTc_theta hHa, ← hc N]
    ring
  filter_upwards [nhdsWithin_le_nhds hGh, nhdsWithin_le_nhds hHa.eventually_analyticAt,
    self_mem_nhdsWithin] with s hGs hHs hs
  have hs0 : (0 : ℝ) < s := hs
  have hp : frobTheta (fun x : ℝ ↦ x ^ mu) s = mu * s ^ mu := by
    simpa using frobTheta_iterate_rpow hs0 mu 1
  rw [frobTheta_mul_apply (frob_analyticAt_rpow_const hs0 mu).differentiableAt
    hHs.differentiableAt, hp, ← hGs]
  ring

/-- **INT-a (no resonant coefficient).** If `h` is analytic at `0` and its Taylor coefficients
vanish at the resonant indices of `μ`, then `s^μ log^k s · h(s)` has a `θ`-primitive in the
expansion class near `0⁺` (no logarithm is gained). -/
theorem frob_primitive_nonresonant (mu : ℚ) (k : ℕ) : ∀ h : ℝ → ℝ, AnalyticAt ℝ h 0 →
    (∀ N : ℕ, (mu : ℝ) + N = 0 → frobTc h N = 0) →
    ∃ F : ℝ → ℝ, FrobRatExp F ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      frobTheta F s = s ^ (mu : ℝ) * Real.log s ^ k * h s := by
  induction k with
  | zero =>
    intro h hh hres
    obtain ⟨H, hHa, -, hθ⟩ := frob_primitive_first_order (mu : ℝ) hh hres
    refine ⟨fun x ↦ x ^ (mu : ℝ) * H x, frobRatExp_rpow_mul_analyticAt mu hHa, ?_⟩
    filter_upwards [hθ] with s hs
    rw [hs, pow_zero, mul_one]
  | succ k ih =>
    intro h hh hres
    obtain ⟨H, hHa, hHres, hθ⟩ := frob_primitive_first_order (mu : ℝ) hh hres
    obtain ⟨F', hF', hθ'⟩ := ih H hHa hHres
    obtain ⟨r, hr, han⟩ := frobRatExp_analyticOnNhd hF'
    have hF'a : ∀ᶠ s in 𝓝[>] (0 : ℝ), AnalyticAt ℝ F' s :=
      frob_eventually_nhdsGT_zero_iff.mpr ⟨r, hr, han⟩
    have hcl : FrobRatExp (fun x ↦ Real.log x ^ (k + 1) * (x ^ (mu : ℝ) * H x)) :=
      frobRatExp_congr (Eventually.of_forall fun x ↦ by ring)
        (frobRatExp_rpow_mul_log_pow_mul mu (k + 1) hHa)
    refine ⟨fun x ↦ Real.log x ^ (k + 1) * (x ^ (mu : ℝ) * H x) + (-((k : ℝ) + 1)) * F' x,
      frobRatExp_add hcl (frobRatExp_const_mul _ hF'), ?_⟩
    filter_upwards [hθ, hθ', hF'a, nhdsWithin_le_nhds hHa.eventually_analyticAt,
      self_mem_nhdsWithin] with s h1 h2 h3 h4 hs
    have hs0 : (0 : ℝ) < s := hs
    have hW : DifferentiableAt ℝ (fun x ↦ x ^ (mu : ℝ) * H x) s :=
      (frob_analyticAt_rpow_const hs0 _).differentiableAt.mul h4.differentiableAt
    have hL : DifferentiableAt ℝ (fun x ↦ Real.log x ^ (k + 1) * (x ^ (mu : ℝ) * H x)) s :=
      ((Real.differentiableAt_log hs0.ne').pow _).mul hW
    have hC : DifferentiableAt ℝ (fun x ↦ (-((k : ℝ) + 1)) * F' x) s :=
      h3.differentiableAt.const_mul _
    rw [frobTheta_add_apply hL hC, frobTheta_log_pow_mul hs0 hW, h1,
      frobTheta_const_mul]
    beta_reduce
    rw [h2]
    push_cast
    ring

/-- **INT-c.** `θ (c · log^{k+1} s / (k + 1)) = c · log^k s` for `s > 0`. -/
theorem frob_primitive_log_pow (c : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    frobTheta (fun x ↦ c * (Real.log x ^ (k + 1) * (1 / ((k : ℝ) + 1)))) s =
      c * Real.log s ^ k := by
  rw [frobTheta_const_mul]
  beta_reduce
  rw [frobTheta_log_pow_mul hs (differentiableAt_const _), frobTheta_const]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **INT, one term.** For `λ` rational, `k` a natural number and `h` analytic at `0`, the
function `s^λ log^k s · h(s)` has a `θ`-primitive in the expansion class on some `(0, r)`. -/
theorem frobRatExp_exists_primitive_term (lam : ℚ) (k : ℕ) (h : ℝ → ℝ)
    (hh : AnalyticAt ℝ h 0) :
    ∃ F : ℝ → ℝ, FrobRatExp F ∧ ∃ r > 0, ∀ s ∈ Set.Ioo 0 r,
      frobTheta F s = s ^ (lam : ℝ) * Real.log s ^ k * h s := by
  suffices H : ∃ F : ℝ → ℝ, FrobRatExp F ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      frobTheta F s = s ^ (lam : ℝ) * Real.log s ^ k * h s by
    obtain ⟨F, hF, hev⟩ := H
    exact ⟨F, hF, frob_eventually_nhdsGT_zero_iff.mp hev⟩
  by_cases hres : ∃ m : ℕ, (lam : ℝ) + m = 0
  · obtain ⟨m, hm⟩ := hres
    set c : ℝ := frobTc h m with hc
    have hpa : AnalyticAt ℝ (fun x : ℝ ↦ x ^ m) 0 := analyticAt_id.pow m
    have hcpa : AnalyticAt ℝ (fun x : ℝ ↦ -c * x ^ m) 0 := analyticAt_const.mul hpa
    have hga : AnalyticAt ℝ (fun x ↦ h x + -c * x ^ m) 0 := hh.add hcpa
    have hgres : ∀ N : ℕ, (lam : ℝ) + N = 0 → frobTc (fun x ↦ h x + -c * x ^ m) N = 0 := by
      intro N hN
      have hNm : N = m := by exact_mod_cast (show (N : ℝ) = m by linarith)
      subst hNm
      have h1 : frobTc (fun x : ℝ ↦ x ^ N) N = 1 := by
        have hf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
        rw [frobTc, iteratedDeriv_fun_pow_zero]
        simp [hf]
      rw [frobTc_add hh hcpa, frobTc_const_mul, h1, ← hc]
      ring
    obtain ⟨F₁, hF₁, hθ₁⟩ := frob_primitive_nonresonant lam k _ hga hgres
    obtain ⟨r, hr, han⟩ := frobRatExp_analyticOnNhd hF₁
    have hcl : FrobRatExp (fun x ↦ c * (Real.log x ^ (k + 1) * (1 / ((k : ℝ) + 1)))) := by
      refine frobRatExp_const_mul c (frobRatExp_congr (Eventually.of_forall fun x ↦ ?_)
        (frobRatExp_rpow_mul_log_pow_mul 0 (k + 1) (analyticAt_const (v := 1 / ((k : ℝ) + 1)))))
      simp
    refine ⟨fun x ↦ F₁ x + c * (Real.log x ^ (k + 1) * (1 / ((k : ℝ) + 1))),
      frobRatExp_add hF₁ hcl, ?_⟩
    filter_upwards [hθ₁, frob_eventually_nhdsGT_zero_iff.mpr ⟨r, hr, han⟩,
      self_mem_nhdsWithin] with s h1 h2 hs
    have hs0 : (0 : ℝ) < s := hs
    have hD : DifferentiableAt ℝ
        (fun x ↦ c * (Real.log x ^ (k + 1) * (1 / ((k : ℝ) + 1)))) s :=
      (((Real.differentiableAt_log hs0.ne').pow _).mul (differentiableAt_const _)).const_mul _
    have hpow : s ^ (lam : ℝ) * s ^ m = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs0, hm, Real.rpow_zero]
    rw [frobTheta_add_apply h2.differentiableAt hD, h1, frob_primitive_log_pow c k hs0]
    linear_combination (-c * Real.log s ^ k) * hpow
  · push Not at hres
    exact frob_primitive_nonresonant lam k h hh fun N hN ↦ absurd hN (hres N)

/-- **INT, finite sums.** Every sum `frobExpSum I h` with coefficients analytic at `0` has a
`θ`-primitive in the expansion class on some `(0, r)`. -/
theorem frobExpSum_exists_primitive (I : Finset (ℚ × ℕ)) (h : ℚ × ℕ → ℝ → ℝ)
    (hh : ∀ i ∈ I, AnalyticAt ℝ (h i) 0) :
    ∃ F : ℝ → ℝ, FrobRatExp F ∧ ∃ r > 0, ∀ s ∈ Set.Ioo 0 r,
      frobTheta F s = frobExpSum I h s := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ 0, frobRatExp_zero, 1, one_pos, fun s _ ↦ by
      simp [frobTheta, frobExpSum]⟩
  | insert i I hi ih =>
    obtain ⟨F₁, hF₁, r₁, hr₁, h₁⟩ :=
      frobRatExp_exists_primitive_term i.1 i.2 (h i) (hh i (Finset.mem_insert_self i I))
    obtain ⟨F₂, hF₂, r₂, hr₂, h₂⟩ := ih fun j hj ↦ hh j (Finset.mem_insert_of_mem hj)
    obtain ⟨r₃, hr₃, ha₁⟩ := frobRatExp_analyticOnNhd hF₁
    obtain ⟨r₄, hr₄, ha₂⟩ := frobRatExp_analyticOnNhd hF₂
    refine ⟨fun s ↦ F₁ s + F₂ s, frobRatExp_add hF₁ hF₂, min (min r₁ r₂) (min r₃ r₄),
      lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄), fun s hs ↦ ?_⟩
    have hs₁ : s ∈ Set.Ioo 0 r₁ :=
      ⟨hs.1, hs.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hs₂ : s ∈ Set.Ioo 0 r₂ :=
      ⟨hs.1, hs.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hs₃ : s ∈ Set.Ioo 0 r₃ :=
      ⟨hs.1, hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hs₄ : s ∈ Set.Ioo 0 r₄ :=
      ⟨hs.1, hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    rw [frobTheta_add_apply (ha₁ s hs₃).differentiableAt (ha₂ s hs₄).differentiableAt,
      h₁ s hs₁, h₂ s hs₂, frobExpSum, frobExpSum, Finset.sum_insert hi]

/-- **INT.** The expansion class is closed under `θ`-primitives: for `f` in the class there
is `F` in the class with `θ F = f` on some interval `(0, r)`. -/
theorem frobRatExp_exists_primitive {f : ℝ → ℝ} (hf : FrobRatExp f) :
    ∃ F : ℝ → ℝ, FrobRatExp F ∧ ∃ r > 0, ∀ s ∈ Set.Ioo 0 r, frobTheta F s = f s := by
  obtain ⟨I, h, hh, r₁, hr₁, hI⟩ := frobRatExp_iff.mp hf
  obtain ⟨F, hF, r₂, hr₂, hF'⟩ := frobExpSum_exists_primitive I h hh
  refine ⟨F, hF, min r₁ r₂, lt_min hr₁ hr₂, fun s hs ↦ ?_⟩
  rw [hF' s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩,
    hI s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩]

end Ising3D
