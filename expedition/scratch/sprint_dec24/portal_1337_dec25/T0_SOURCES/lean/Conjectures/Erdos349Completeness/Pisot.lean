import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# No Pisot number lies below the plastic constant (Siegel)

The proof compares low order coefficients of `Q / reverse Q`, an integer power series, with
those of a degree one Blaschke factor.
-/

open Polynomial Complex MeasureTheory intervalIntegral

namespace Erdos349

private noncomputable abbrev cev (A : ℝ[X]) (z : ℂ) : ℂ := aeval z A

/-- Coefficient bound for a quotient of real polynomials of modulus one on the circle. -/
lemma coeff_mul_sq_le {A B P : ℝ[X]} {G : PowerSeries ℝ}
    (hG : G * (B : PowerSeries ℝ) = (A : PowerSeries ℝ))
    (habs : ∀ θ : ℝ, ‖cev A (circleMap 0 1 θ)‖ = ‖cev B (circleMap 0 1 θ)‖)
    (hB : ∀ z : ℂ, ‖z‖ ≤ 1 → cev B z ≠ 0) (N : ℕ) :
    2 * Real.pi * |PowerSeries.coeff N (G * (P : PowerSeries ℝ) ^ 2)|
      ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖cev P (circleMap 0 1 θ)‖ ^ 2 := by
  set S : ℝ[X] := PowerSeries.trunc (N + 1) (G * (P : PowerSeries ℝ) ^ 2) with hS
  have hdvd : X ^ (N + 1) ∣ A * P ^ 2 - S * B := by
    rw [X_pow_dvd_iff]
    intro d hd
    have h1 : ((A * P ^ 2 - S * B : ℝ[X]) : PowerSeries ℝ)
        = (G * (P : PowerSeries ℝ) ^ 2 - (S : PowerSeries ℝ)) * (B : PowerSeries ℝ) := by
      push_cast
      rw [← hG]
      ring
    have h2 : PowerSeries.X ^ (N + 1) ∣ G * (P : PowerSeries ℝ) ^ 2 - (S : PowerSeries ℝ) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, Polynomial.coeff_coe, hS, PowerSeries.coeff_trunc, ite_eq_left hm, sub_self]
    have h3 := PowerSeries.X_pow_dvd_iff.1 (h2.mul_right (B : PowerSeries ℝ)) d hd
    rwa [← h1, Polynomial.coeff_coe] at h3
  obtain ⟨W, hW⟩ := hdvd
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) 1, z ≠ 0 ∧ cev B z ≠ 0 := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨fun h => by simp [h] at hz, hB z hz.le⟩
  have hid : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      cev A z * cev P z ^ 2 / cev B z / z ^ (N + 1) =
        cev S z * (z ^ (N + 1))⁻¹ + cev W z / cev B z := by
    intro z hz
    obtain ⟨h0, hb⟩ := hsphere z hz
    have h1 := congrArg (aeval z) hW
    simp only [map_sub, map_mul, map_pow, aeval_X] at h1
    have h2 : cev A z * cev P z ^ 2 = cev S z * cev B z + z ^ (N + 1) * cev W z := by
      unfold cev
      linear_combination h1
    rw [h2]
    field_simp
  have hW0 : (∮ z in C(0, 1), cev W z / cev B z) = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
      Set.countable_empty ?_ fun z hz => ?_
    · exact ContinuousOn.div W.continuous_aeval.continuousOn B.continuous_aeval.continuousOn
        fun z hz => hB z (by simpa using hz)
    · exact (W.differentiable_aeval z).div (B.differentiable_aeval z)
        (hB z (by
          have := hz.1
          rw [mem_ball_zero_iff] at this
          exact this.le))
  have hmono : ∀ m : ℕ, (∮ z in C((0 : ℂ), 1), z ^ m * (z ^ (N + 1))⁻¹)
      = if m = N then 2 * Real.pi * I else 0 := by
    intro m
    have h1 : (∮ z in C((0 : ℂ), 1), z ^ m * (z ^ (N + 1))⁻¹)
        = ∮ z in C((0 : ℂ), 1), (z - 0) ^ ((m : ℤ) - (N + 1)) := by
      refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
      have h0 := (hsphere z hz).1
      simp only [sub_zero]
      rw [zpow_sub₀ h0, zpow_natCast, div_eq_mul_inv]
      norm_cast
    rw [h1]
    split_ifs with h
    · subst h
      rw [show (m : ℤ) - (m + 1) = -1 by ring]
      simp only [zpow_neg_one]
      exact circleIntegral.integral_sub_center_inv 0 one_ne_zero
    · exact circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 1
  have hcont : ∀ m : ℕ, ContinuousOn (fun z : ℂ => z ^ m * (z ^ (N + 1))⁻¹)
      (Metric.sphere 0 1) := fun m =>
    (continuousOn_pow m).mul ((continuousOn_pow _).inv₀ fun z hz => pow_ne_zero _ (hsphere z hz).1)
  have hSint : (∮ z in C(0, 1), cev S z * (z ^ (N + 1))⁻¹)
      = 2 * Real.pi * I * S.coeff N := by
    have hdeg : S.natDegree < N + 1 := PowerSeries.natDegree_trunc_lt _ _
    have h1 : ∀ z : ℂ, cev S z * (z ^ (N + 1))⁻¹
        = ∑ m ∈ Finset.range (N + 1), (S.coeff m : ℂ) * (z ^ m * (z ^ (N + 1))⁻¹) := by
      intro z
      unfold cev
      rw [aeval_eq_sum_range' hdeg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.real_smul, mul_assoc]
    simp_rw [h1]
    rw [circleIntegral.integral_fun_sum]
    · simp_rw [circleIntegral.integral_const_mul, hmono]
      simp [mul_comm]
    · intro m _
      exact ((hcont m).const_smul (S.coeff m : ℂ)).circleIntegrable zero_le_one
  have hSci : CircleIntegrable (fun z => cev S z * (z ^ (N + 1))⁻¹) 0 1 :=
    (S.continuous_aeval.continuousOn.mul ((continuousOn_pow _).inv₀
      fun z hz => pow_ne_zero _ (hsphere z hz).1)).circleIntegrable zero_le_one
  have hWci : CircleIntegrable (fun z => cev W z / cev B z) 0 1 :=
    (W.continuous_aeval.continuousOn.div B.continuous_aeval.continuousOn
      fun z hz => (hsphere z hz).2).circleIntegrable zero_le_one
  have htot : (∮ z in C(0, 1), cev A z * cev P z ^ 2 / cev B z / z ^ (N + 1))
      = 2 * Real.pi * I * S.coeff N := by
    rw [circleIntegral.integral_congr zero_le_one hid, circleIntegral.integral_add hSci hWci,
      hSint, hW0, add_zero]
  have hSN : S.coeff N = PowerSeries.coeff N (G * (P : PowerSeries ℝ) ^ 2) := by
    rw [hS, PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self N)]
  have hnorm : ‖∮ z in C(0, 1), cev A z * cev P z ^ 2 / cev B z / z ^ (N + 1)‖
      ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖cev P (circleMap 0 1 θ)‖ ^ 2 := by
    unfold circleIntegral
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans_eq ?_
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h1 : ‖circleMap 0 1 θ‖ = 1 := by
      rw [norm_circleMap_zero, abs_one]
    have h2 : cev B (circleMap 0 1 θ) ≠ 0 := hB _ h1.le
    simp only [deriv_circleMap, norm_smul, norm_mul, norm_div, norm_pow, Complex.norm_I, mul_one,
      h1, one_pow, div_one, one_mul, habs θ]
    rw [mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 h2)]
  rw [htot, hSN] at hnorm
  refine le_trans (le_of_eq ?_) hnorm
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]

lemma integral_norm_sq_three (x y w : ℝ) {k : ℕ} (hk : 0 < k) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      ‖cev (C x + C y * X ^ k + C w * X ^ (2 * k)) (circleMap 0 1 θ)‖ ^ 2
      = 2 * Real.pi * (x ^ 2 + y ^ 2 + w ^ 2) := by
  have h1 : ∀ θ : ℝ, ‖cev (C x + C y * X ^ k + C w * X ^ (2 * k)) (circleMap 0 1 θ)‖ ^ 2
      = (x ^ 2 + y ^ 2 + w ^ 2) + 2 * (x * y + y * w) * Real.cos (k * θ)
        + 2 * (x * w) * Real.cos ((2 * k : ℕ) * θ) := by
    intro θ
    have h2 : ∀ m : ℕ, circleMap 0 1 θ ^ m
        = (Real.cos (m * θ) : ℂ) + (Real.sin (m * θ) : ℂ) * I := by
      intro m
      rw [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul,
        Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
      push_cast
      ring_nf
    have h3 : cev (C x + C y * X ^ k + C w * X ^ (2 * k)) (circleMap 0 1 θ)
        = ((x + y * Real.cos (k * θ) + w * Real.cos ((2 * k : ℕ) * θ) : ℝ) : ℂ)
          + ((y * Real.sin (k * θ) + w * Real.sin ((2 * k : ℕ) * θ) : ℝ) : ℂ) * I := by
      unfold cev
      rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_C, aeval_C,
        aeval_C, h2, h2]
      simp only [Complex.coe_algebraMap]
      push_cast
      ring
    rw [h3, Complex.sq_norm, Complex.normSq_add_mul_I]
    have h4 : Real.cos (k * θ) = Real.cos ((2 * k : ℕ) * θ) * Real.cos (k * θ)
        + Real.sin ((2 * k : ℕ) * θ) * Real.sin (k * θ) := by
      rw [← Real.cos_sub]
      congr 1
      push_cast
      ring
    linear_combination (y ^ 2) * Real.sin_sq_add_cos_sq (k * θ)
      + (w ^ 2) * Real.sin_sq_add_cos_sq ((2 * k : ℕ) * θ) - (2 * y * w) * h4
  have hcos : ∀ m : ℕ, 0 < m → ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (m * θ) = 0 := by
    intro m hm
    have hm' : (m : ℝ) ≠ 0 := by positivity
    rw [intervalIntegral.integral_comp_mul_left Real.cos hm', integral_cos, mul_zero,
      Real.sin_zero, sub_zero]
    have : Real.sin (m * (2 * Real.pi)) = 0 := by
      have := Real.sin_nat_mul_pi (2 * m)
      push_cast at this
      rw [← this]
      congr 1
      ring
    rw [this, smul_zero]
  have hi : ∀ (c : ℝ) (m : ℕ), IntervalIntegrable (fun θ => c * Real.cos (m * θ)) volume 0
      (2 * Real.pi) := fun c m =>
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  simp_rw [h1]
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add (hi _ _)) (hi _ _),
    intervalIntegral.integral_add intervalIntegrable_const (hi _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hcos k hk, hcos (2 * k) (by omega)]
  simp
  ring

set_option maxHeartbeats 1600000 in
-- one long argument with many local power series identities
/-- **Siegel.** No algebraic integer in `(1, ρ)` has all other conjugates inside the unit
circle, where `ρ ^ 3 = ρ + 1`. -/
theorem no_small_pisot {Q : ℤ[X]} (hQm : Q.Monic) (hQi : Irreducible Q) {α : ℝ} (h1 : 1 < α)
    (hρ : α ^ 3 < α + 1) (hroot : aeval α Q = 0)
    (hconj : ∀ γ : ℂ, aeval γ Q = 0 → γ ≠ α → ‖γ‖ < 1) : False := by
  have hα0 : 0 < α := by linarith
  have hα43 : α < 4 / 3 := by
    by_contra h
    push Not at h
    have h2 : (4 / 3 : ℝ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    have h3 : α * ((4 / 3 : ℝ) ^ 2) ≤ α * α ^ 2 := mul_le_mul_of_nonneg_left h2 hα0.le
    rw [show α * α ^ 2 = α ^ 3 by ring] at h3
    linarith
  set β : ℝ := α⁻¹ with hβ
  have hβ0 : 0 < β := inv_pos.2 hα0
  have hβ1 : β < 1 := inv_lt_one_of_one_lt₀ h1
  have hβ34 : 3 / 4 < β := by
    rw [hβ, lt_inv_comm₀ (by norm_num) hα0]
    linarith
  have hβρ : 1 < β ^ 3 + β ^ 2 := by
    have h2 : β ^ 3 + β ^ 2 = (α + 1) / α ^ 3 := by
      rw [hβ]
      field_simp
      ring
    rw [h2, one_lt_div (by positivity)]
    exact hρ
  -- the roots
  set Qc : ℂ[X] := Q.map (algebraMap ℤ ℂ) with hQc
  have hQcm : Qc.Monic := hQm.map _
  have hev : ∀ γ : ℂ, Qc.eval γ = aeval γ Q := fun γ => by
    rw [hQc, eval_map, aeval_def]
  have hαc : aeval (α : ℂ) Q = 0 := by
    have := aeval_algebraMap_apply ℂ α Q
    rw [hroot, map_zero] at this
    exact this
  have hQcsep : Qc.Separable := by
    have h2 : (Q.map (algebraMap ℤ ℚ)).Separable :=
      PerfectField.separable_of_irreducible
        (hQm.isPrimitive.irreducible_iff_irreducible_map_fraction_map.1 hQi)
    have h3 := h2.map (f := algebraMap ℚ ℂ)
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h3
  have hnodup : Qc.roots.Nodup := nodup_roots hQcsep
  have hmem : ∀ γ : ℂ, γ ∈ Qc.roots ↔ aeval γ Q = 0 := fun γ => by
    rw [mem_roots hQcm.ne_zero, IsRoot.def, hev]
  have hsplit : Qc.Splits := IsAlgClosed.splits Qc
  have hc0 : Q.coeff 0 ≠ 0 := by
    intro h0
    have h2 : X ∣ Q := X_dvd_iff.2 h0
    have h3 := irreducible_X.associated_of_dvd hQi h2
    have h4 : Q = X := eq_of_monic_of_associated hQm monic_X h3.symm
    rw [h4, aeval_X] at hroot
    exact hα0.ne' hroot
  have hc1 : Q.coeff 0 = 1 ∨ Q.coeff 0 = -1 := by
    have hαm : (α : ℂ) ∈ Qc.roots := (hmem _).2 hαc
    have h2 : ‖Qc.coeff 0‖ = (Qc.roots.map fun z => ‖z‖).prod := by
      rw [hsplit.coeff_zero_eq_prod_roots_of_monic hQcm, norm_mul, norm_pow, norm_neg,
        norm_one, one_pow, one_mul]
      exact map_multiset_prod (normHom : ℂ →*₀ ℝ) _
    have h3 : (Qc.roots.map fun z => ‖z‖).prod ≤ α := by
      rw [← Multiset.cons_erase hαm, Multiset.map_cons, Multiset.prod_cons,
        Complex.norm_real, Real.norm_of_nonneg hα0.le]
      refine mul_le_of_le_one_right hα0.le ?_
      have h4 : ∀ z ∈ Qc.roots.erase (α : ℂ), ‖z‖ ≤ 1 := by
        intro z hz
        rw [hnodup.mem_erase_iff] at hz
        exact (hconj z ((hmem z).1 hz.2) hz.1).le
      clear h2
      revert h4
      generalize Qc.roots.erase (α : ℂ) = s
      intro h4
      induction s using Multiset.induction_on with
      | empty => simp
      | cons z s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        have hs := ih fun w hw => h4 w (Multiset.mem_cons_of_mem hw)
        have hz := h4 z (Multiset.mem_cons_self _ _)
        have h0 : 0 ≤ (s.map fun z => ‖z‖).prod :=
          Multiset.prod_nonneg fun x hx => by
            obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx
            exact norm_nonneg _
        exact le_trans (mul_le_of_le_one_left h0 hz) hs
    have h5 : ‖Qc.coeff 0‖ = |(Q.coeff 0 : ℝ)| := by
      rw [hQc, coeff_map]
      exact (Complex.norm_intCast _)
    have h6 : |(Q.coeff 0 : ℝ)| < 2 := by linarith
    have h7 : |Q.coeff 0| < 2 := by exact_mod_cast h6
    rw [abs_lt] at h7
    omega
  set ε : ℤ := Q.coeff 0 with hε
  have hεε : ε * ε = 1 := by
    rcases hc1 with h | h <;> rw [h] <;> rfl
  have hrev0 : Q.reverse.coeff 0 = 1 := by
    rw [coeff_zero_reverse, hQm.leadingCoeff]
  -- the reciprocal case is impossible
  have hnonrec : Q ≠ C ε * Q.reverse := by
    intro hrec
    have hinv : ∀ γ : ℂ, aeval γ Q = 0 → aeval γ⁻¹ Q = 0 := by
      intro γ hγ
      have hγ0 : γ ≠ 0 := by
        intro h
        rw [h, ← coeff_zero_eq_aeval_zero', ← hε, eq_intCast] at hγ
        have : ε = 0 := by exact_mod_cast hγ
        rcases hc1 with h | h <;> omega
      have h2 : aeval γ Q.reverse = 0 := by
        have h3 := hγ
        rw [hrec, map_mul, aeval_C, eq_intCast] at h3
        refine (mul_eq_zero.1 h3).resolve_left ?_
        exact_mod_cast (show ε ≠ 0 by rcases hc1 with h | h <;> omega)
      have h4 : Invertible γ⁻¹ := invertibleOfNonzero (inv_ne_zero hγ0)
      have h5 := eval₂_reverse_eq_zero_iff (algebraMap ℤ ℂ) γ⁻¹ Q
      rw [invOf_eq_inv, inv_inv] at h5
      exact h5.1 h2
    have hα' : aeval ((α : ℂ)⁻¹) Q = 0 := hinv _ hαc
    have hne : (α : ℂ)⁻¹ ≠ α := by
      intro h
      have h2 : α⁻¹ = α := by exact_mod_cast h
      rw [← hβ] at h2
      linarith
    have hroots : Qc.roots = {(α : ℂ), (α : ℂ)⁻¹} := by
      refine (Multiset.Nodup.ext hnodup ?_).2 fun γ => ?_
      · simpa using hne.symm
      rw [hmem, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      constructor
      · intro hγ
        by_cases h : γ = α
        · exact Or.inl h
        right
        have h2 := hconj γ hγ h
        have hγ0 : γ ≠ 0 := by
          intro h0
          rw [h0, ← coeff_zero_eq_aeval_zero', ← hε, eq_intCast] at hγ
          have : ε = 0 := by exact_mod_cast hγ
          rcases hc1 with h | h <;> omega
        by_cases h3 : γ⁻¹ = α
        · rw [← h3, inv_inv]
        have h4 := hconj _ (hinv γ hγ) h3
        rw [norm_inv] at h4
        have h5 := (inv_lt_one₀ (norm_pos_iff.2 hγ0)).1 h4
        linarith
      · rintro (rfl | rfl)
        exacts [hαc, hα']
    have h2 := hsplit.eq_prod_roots_of_monic hQcm
    rw [hroots] at h2
    have h3 : Qc.coeff 1 = -((α : ℂ) + (α : ℂ)⁻¹) := by
      rw [h2, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton]
      have : (X - C (α : ℂ)) * (X - C (α : ℂ)⁻¹)
          = X ^ 2 - C ((α : ℂ) + (α : ℂ)⁻¹) * X + C ((α : ℂ) * (α : ℂ)⁻¹) := by
        rw [C_add, C_mul]
        ring
      rw [this, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C]
      simp
    rw [hQc, coeff_map, eq_intCast] at h3
    have h4 : (Q.coeff 1 : ℝ) = -(α + β) := by
      rw [hβ]
      exact_mod_cast h3
    have h5 : 2 < α + β := by
      have h6 : 0 < (α - 1) ^ 2 / α := by
        have : 0 < α - 1 := by linarith
        positivity
      have h7 : (α - 1) ^ 2 / α = α + β - 2 := by
        rw [hβ]
        field_simp
        ring
      linarith
    have h8 : α + β < 3 := by linarith
    have h9 : (-3 : ℝ) < (Q.coeff 1 : ℝ) := by linarith
    have h10 : (Q.coeff 1 : ℝ) < -2 := by linarith
    have h11 : (-3 : ℤ) < Q.coeff 1 := by exact_mod_cast h9
    have h12 : Q.coeff 1 < (-2 : ℤ) := by exact_mod_cast h10
    omega
  -- the integer power series
  set F : PowerSeries ℤ := C ε * ((Q : PowerSeries ℤ) * PowerSeries.invOfUnit (Q.reverse : PowerSeries ℤ) 1)
    with hF
  have hFrev : F * (Q.reverse : PowerSeries ℤ) = ((C ε * Q : ℤ[X]) : PowerSeries ℤ) := by
    have h2 := PowerSeries.invOfUnit_mul (Q.reverse : PowerSeries ℤ) 1
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hrev0]; rfl)
    rw [hF, Polynomial.coe_mul, mul_assoc, mul_assoc, h2, mul_one]
  have hF0 : PowerSeries.coeff 0 F = 1 := by
    have h2 := congrArg (PowerSeries.coeff 0) hFrev
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_coe,
      hrev0, mul_one, coeff_C_mul, ← hε, hεε] at h2
    exact h2
  have hFne : ∃ n, 0 < n ∧ PowerSeries.coeff n F ≠ 0 := by
    by_contra h
    push Not at h
    have h2 : F = 1 := by
      ext n
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, hF0]
        simp
      · rw [h n h0, PowerSeries.coeff_one, ite_eq_right (by omega)]
    rw [h2, one_mul, Polynomial.coe_inj] at hFrev
    apply hnonrec
    rw [hFrev, ← mul_assoc, ← C_mul, hεε, C_1, one_mul]
  classical
  set k := Nat.find hFne with hk
  obtain ⟨hk0, hFk⟩ := Nat.find_spec hFne
  rw [← hk] at hk0 hFk
  have hFlow : ∀ n, 0 < n → n < k → PowerSeries.coeff n F = 0 := by
    intro n hn hnk
    by_contra h
    exact Nat.find_min hFne hnk ⟨hn, h⟩
  -- the Blaschke factor and the quotient
  set Bs : PowerSeries ℝ := PowerSeries.mk fun n => if n = 0 then β else -(1 - β ^ 2) * β ^ (n - 1)
    with hBs
  have hBseq : Bs * (1 - PowerSeries.C β * PowerSeries.X) = PowerSeries.C β - PowerSeries.X := by
    ext n
    rcases n with _ | n
    · simp [hBs, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [mul_sub, mul_one, show Bs * (PowerSeries.C β * PowerSeries.X)
      = PowerSeries.C β * Bs * PowerSeries.X by ring, map_sub, map_sub,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_C,
      PowerSeries.coeff_X]
    rcases n with _ | n
    · simp [hBs]
      ring
    · simp [hBs, pow_succ]
      ring
  set R : ℝ[X] := (Q.map (algebraMap ℤ ℝ)) /ₘ (X - C α) with hR
  have hQR : (X - C α) * R = Q.map (algebraMap ℤ ℝ) := by
    refine mul_divByMonic_eq_iff_isRoot.2 ?_
    rw [IsRoot.def, eval_map, ← aeval_def]
    exact hroot
  have hRm : R.Monic := (monic_X_sub_C α).of_mul_monic_left (hQR ▸ hQm.map _)
  have hRev : (Q.map (algebraMap ℤ ℝ)).reverse = (1 - C α * X) * R.reverse := by
    rw [← hQR, reverse_mul_of_domain]
    congr 1
    have : (X - C α : ℝ[X]).reverse = 1 - C α * X := by
      have h2 : (X - C α : ℝ[X]) = X + C (-α) := by rw [C_neg, sub_eq_add_neg]
      rw [h2, reverse_add_C, natDegree_X, pow_one]
      have h3 : (X : ℝ[X]).reverse = 1 := by
        have := reverse_mul_X (1 : ℝ[X])
        rw [one_mul] at this
        rw [this, ← C_1, reverse_C]
      rw [h3, C_neg, neg_mul, sub_eq_add_neg]
    exact this
  have hRevm : (Q.map (algebraMap ℤ ℝ)).reverse = Q.reverse.map (algebraMap ℤ ℝ) := by
    have h2 : (Q.map (algebraMap ℤ ℝ)).natDegree = Q.natDegree := hQm.natDegree_map _
    unfold Polynomial.reverse
    rw [h2, reflect_map]
  have hroots : ∀ z : ℂ, cev R z = 0 → ‖z‖ < 1 := by
    intro z hz
    have h2 : (R.map (algebraMap ℝ ℂ)).IsRoot z := by
      rwa [IsRoot.def, eval_map, ← aeval_def]
    have h3 : (X - C (α : ℂ)) * R.map (algebraMap ℝ ℂ) = Qc := by
      have := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hQR
      rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, Polynomial.map_map,
        ← IsScalarTower.algebraMap_eq] at this
      exact this
    have h4 : aeval z Q = 0 := by
      rw [← hev, ← h3, eval_mul, h2.eq_zero, mul_zero]
    refine hconj z h4 fun h => ?_
    have h5 : (X - C (α : ℂ)) * (X - C (α : ℂ)) ∣ Qc := by
      rw [← h3]
      refine mul_dvd_mul_left _ (dvd_iff_isRoot.2 ?_)
      rwa [← h]
    exact not_isUnit_X_sub_C (α : ℂ) (hQcsep.squarefree _ h5)
  have hBne : ∀ z : ℂ, ‖z‖ ≤ 1 → cev R.reverse z ≠ 0 := by
    intro z hz h
    by_cases h0 : z = 0
    · rw [h0] at h
      unfold cev at h
      rw [← coeff_zero_eq_aeval_zero', coeff_zero_reverse, hRm.leadingCoeff, map_one] at h
      exact one_ne_zero h
    have h4 : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero h0)
    have h5 := eval₂_reverse_eq_zero_iff (algebraMap ℝ ℂ) z⁻¹ R
    rw [invOf_eq_inv, inv_inv] at h5
    have h6 := hroots z⁻¹ (h5.1 h)
    rw [norm_inv] at h6
    have h7 := (inv_lt_one₀ (norm_pos_iff.2 h0)).1 h6
    linarith
  set A : ℝ[X] := C (-(ε : ℝ)) * R with hA
  have habs : ∀ θ : ℝ, ‖cev A (circleMap 0 1 θ)‖ = ‖cev R.reverse (circleMap 0 1 θ)‖ := by
    intro θ
    set z := circleMap 0 1 θ with hz
    have hz1 : ‖z‖ = 1 := by rw [hz, norm_circleMap_zero, abs_one]
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz1
    have h1 : cev A z = (-(ε : ℂ)) * cev R z := by
      unfold cev
      rw [hA, map_mul, aeval_C]
      simp
    have h2 : ‖(-(ε : ℂ))‖ = 1 := by
      rcases hc1 with h | h <;> rw [h] <;> simp
    have h3 : cev R.reverse z * (z⁻¹) ^ R.natDegree = cev R z⁻¹ := by
      have h4 : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
      have := eval₂_reverse_mul_pow (algebraMap ℝ ℂ) z⁻¹ R
      rwa [invOf_eq_inv, inv_inv] at this
    have h5 : z⁻¹ = (starRingEnd ℂ) z := Complex.inv_eq_conj hz1
    have h6 : cev R ((starRingEnd ℂ) z) = (starRingEnd ℂ) (cev R z) := by
      unfold cev
      exact aeval_conj R z
    have h7 := congrArg norm h3
    rw [norm_mul, norm_pow, norm_inv, hz1, inv_one, one_pow, mul_one, h5, h6,
      Complex.norm_conj] at h7
    rw [h1, norm_mul, h2, one_mul, h7]
  set F' : PowerSeries ℝ := PowerSeries.map (Int.castRingHom ℝ) F with hF'
  set G : PowerSeries ℝ := F' * Bs with hG
  have hGB : G * (R.reverse : PowerSeries ℝ) = (A : PowerSeries ℝ) := by
    have h2 : F' * ((Q.map (algebraMap ℤ ℝ)).reverse : PowerSeries ℝ)
        = ((C (ε : ℝ) * Q.map (algebraMap ℤ ℝ) : ℝ[X]) : PowerSeries ℝ) := by
      have h3 := congrArg (PowerSeries.map (Int.castRingHom ℝ)) hFrev
      rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe,
        Polynomial.map_mul, map_C] at h3
      rw [hRevm]
      exact h3
    have hX : (C α * X : ℝ[X]) - 1 ≠ 0 := by
      intro h
      have := congrArg (eval 0) h
      simp at this
    have hXβ : (1 - PowerSeries.C β * PowerSeries.X : PowerSeries ℝ) ≠ 0 := by
      intro h
      have := congrArg PowerSeries.constantCoeff h
      simp at this
    have hmul : ((1 - C α * X : ℝ[X]) : PowerSeries ℝ) ≠ 0 := by
      rw [Ne, Polynomial.coe_eq_zero_iff]
      intro h
      exact hX (by rw [← neg_sub, h, neg_zero])
    refine mul_right_cancel₀ (mul_ne_zero hmul hXβ) ?_
    have hαβ : PowerSeries.C α * PowerSeries.C β = 1 := by
      rw [← map_mul, hβ, mul_inv_cancel₀ hα0.ne', map_one]
    rw [hRev, ← hQR, Polynomial.coe_mul] at h2
    rw [hA, hG]
    push_cast at h2 ⊢
    simp only [map_neg]
    linear_combination (Bs * (1 - PowerSeries.C β * PowerSeries.X)) * h2
      + (PowerSeries.C (ε : ℝ) * (PowerSeries.X - PowerSeries.C α) * (R : PowerSeries ℝ)) * hBseq
      + (PowerSeries.C (ε : ℝ) * (R : PowerSeries ℝ) * (PowerSeries.X ^ 2 - 1)) * hαβ
  have bound : ∀ (x y w : ℝ) (m N : ℕ), 0 < m →
      |PowerSeries.coeff N (G * ((C x + C y * X ^ m + C w * X ^ (2 * m) : ℝ[X]) :
        PowerSeries ℝ) ^ 2)| ≤ x ^ 2 + y ^ 2 + w ^ 2 := by
    intro x y w m N hm
    have h2 := coeff_mul_sq_le (P := C x + C y * X ^ m + C w * X ^ (2 * m)) hGB habs hBne N
    rw [integral_norm_sq_three x y w hm] at h2
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hsq : ∀ (x y w : ℝ) (m : ℕ),
      ((C x + C y * X ^ m + C w * X ^ (2 * m) : ℝ[X]) : PowerSeries ℝ) ^ 2
      = PowerSeries.C (x ^ 2) + PowerSeries.C (2 * x * y) * PowerSeries.X ^ m
        + PowerSeries.C (y ^ 2 + 2 * x * w) * PowerSeries.X ^ (2 * m)
        + PowerSeries.C (2 * y * w) * PowerSeries.X ^ (3 * m)
        + PowerSeries.C (w ^ 2) * PowerSeries.X ^ (4 * m) := by
    intro x y w m
    push_cast
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hco : ∀ (c : ℝ) (j N : ℕ), PowerSeries.coeff N (G * (PowerSeries.C c * PowerSeries.X ^ j))
      = if j ≤ N then c * PowerSeries.coeff (N - j) G else 0 := by
    intro c j N
    rw [show G * (PowerSeries.C c * PowerSeries.X ^ j)
      = PowerSeries.C c * (G * PowerSeries.X ^ j) by ring, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mul_X_pow', mul_ite, mul_zero]
  have hco0 : ∀ (c : ℝ) (N : ℕ), PowerSeries.coeff N (G * PowerSeries.C c)
      = c * PowerSeries.coeff N G := by
    intro c N
    rw [mul_comm, PowerSeries.coeff_C_mul]
  have hFc : ∀ n, PowerSeries.coeff n F' = Int.cast (PowerSeries.coeff n F) := fun n => by
    rw [hF', PowerSeries.coeff_map]
    rfl
  have hBc : ∀ n, PowerSeries.coeff n Bs = if n = 0 then β else -(1 - β ^ 2) * β ^ (n - 1) :=
    fun n => by rw [hBs, PowerSeries.coeff_mk]
  have hG0 : PowerSeries.coeff 0 G = β := by
    rw [hG, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hFc,
      hBc, hF0]
    simp
  have hFlow' : ∀ n, 0 < n → n < k → PowerSeries.coeff n F' = 0 := fun n h h' => by
    rw [hFc, hFlow n h h', Int.cast_zero]
  have hGk : PowerSeries.coeff k G
      = -(1 - β ^ 2) * β ^ (k - 1) + Int.cast (PowerSeries.coeff k F) * β := by
    rw [hG, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_eq_single 0]
    · rw [hFc, hFc, hF0, hBc, hBc, Nat.sub_zero, Nat.sub_self, ite_eq_right (by omega), ite_eq_left rfl]
      simp
    · intro j hj hj0
      rw [hFlow' j (by omega) (Finset.mem_range.1 hj), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 hk0) h
  have first : |PowerSeries.coeff k G| ≤ 1 - β ^ 2 := by
    have key : ∀ y : ℝ, |PowerSeries.coeff k G + 2 * y * β| ≤ 1 + y ^ 2 := by
      intro y
      have h2 := bound 1 y 0 k k hk0
      rw [hsq, mul_add, mul_add, mul_add, mul_add, map_add, map_add, map_add, map_add,
        hco0, hco, hco, hco, hco, ite_eq_left le_rfl, Nat.sub_self, hG0,
        ite_eq_right (show ¬ 2 * k ≤ k by omega), ite_eq_right (show ¬ 3 * k ≤ k by omega),
        ite_eq_right (show ¬ 4 * k ≤ k by omega)] at h2
      simpa using h2
    have h1 := (abs_le.1 (key β)).2
    have h2 := (abs_le.1 (key (-β))).1
    rw [abs_le]
    constructor <;> nlinarith
  -- only `k = 1` with coefficient one survives
  set a : ℤ := PowerSeries.coeff k F with ha
  rw [hGk, abs_le] at first
  have hpk : β ^ (k - 1) ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
  have hpk0 : 0 ≤ β ^ (k - 1) := by positivity
  have h1β : 0 < 1 - β ^ 2 := by nlinarith
  have ha1 : a = 1 ∧ k = 1 := by
    have hb : -2 < a ∧ a < 2 := by
      constructor
      · by_contra h
        have : (a : ℝ) ≤ -2 := by exact_mod_cast not_lt.1 h
        nlinarith [first.1]
      · by_contra h
        have : (2 : ℝ) ≤ a := by exact_mod_cast not_lt.1 h
        nlinarith [first.2]
    have hav : a = 1 ∨ a = -1 := by omega
    rcases hav with h | h
    · refine ⟨h, ?_⟩
      by_contra hk1
      have h2 : β ^ (k - 1) ≤ β := by
        have := pow_le_pow_of_le_one hβ0.le hβ1.le (show 1 ≤ k - 1 by omega)
        rwa [pow_one] at this
      have h3 := first.2
      rw [h, Int.cast_one, one_mul] at h3
      nlinarith
    · exfalso
      have h3 := first.1
      rw [h] at h3
      push_cast at h3
      nlinarith
  obtain ⟨ha1, hk1⟩ := ha1
  set a₂ : ℤ := PowerSeries.coeff 2 F with ha₂
  have hG1 : PowerSeries.coeff 1 G = β ^ 2 + β - 1 := by
    have := hGk
    rw [hk1] at this
    rw [this, show (a : ℝ) = 1 by exact_mod_cast ha1]
    simp
    ring
  have hF1 : PowerSeries.coeff 1 F = 1 := by
    rw [← hk1]
    exact ha1
  have hG2 : PowerSeries.coeff 2 G = (a₂ : ℝ) * β - (1 - β ^ 2) * (1 + β) := by
    rw [hG, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hFc, hBc, Nat.sub_zero, Nat.sub_self, hF0, hF1, ← ha₂]
    simp
    ring
  have second : ∀ y : ℝ, ∀ s : ℝ, s ^ 2 = 1 →
      s * (PowerSeries.coeff 2 G + 2 * y * PowerSeries.coeff 1 G + (y ^ 2 + 2 * (s * β)) * β)
        ≤ 1 + y ^ 2 + β ^ 2 := by
    intro y s hs
    have h2 := bound 1 y (s * β) 1 2 one_pos
    rw [hsq, mul_add, mul_add, mul_add, mul_add, map_add, map_add, map_add, map_add,
      hco0, hco, hco, hco, hco] at h2
    simp only [mul_one, le_refl, ite_true, Nat.sub_self, hG0,
      show (1 : ℕ) ≤ 2 by norm_num, show ¬ (3 : ℕ) ≤ 2 by norm_num,
      show ¬ (4 : ℕ) ≤ 2 by norm_num, ite_false, add_zero, one_pow, one_mul,
      show (2 : ℕ) - 1 = 1 by norm_num] at h2
    have h3 : (s * β) ^ 2 = β ^ 2 := by rw [mul_pow, hs, one_mul]
    rw [h3] at h2
    rw [abs_le] at h2
    rcases sq_eq_one_iff.1 hs with h | h <;> subst h <;> nlinarith [h2.1, h2.2]
  have hupper := second ((β ^ 2 + β - 1) / (1 - β)) 1 (by norm_num)
  have hlower := second (-(β ^ 2 + β - 1) / (1 + β)) (-1) (by norm_num)
  rw [hG1] at hupper hlower
  have h1m : 0 < 1 - β := by linarith
  have h1p : 0 < 1 + β := by linarith
  set g₂ := PowerSeries.coeff 2 G with hg₂
  have hu : g₂ * (1 - β) ≤ (1 - β ^ 2) * (1 - β) - (β ^ 2 + β - 1) ^ 2 := by
    set y := (β ^ 2 + β - 1) / (1 - β) with hy
    have hy' : y * (1 - β) = β ^ 2 + β - 1 := by
      rw [hy]
      field_simp
    have h2 : g₂ ≤ 1 - β ^ 2 - y * (β ^ 2 + β - 1) := by
      rw [← hy']
      rw [← hy'] at hupper
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 h1m.le
    have h4 : (1 - β ^ 2 - y * (β ^ 2 + β - 1)) * (1 - β)
        = (1 - β ^ 2) * (1 - β) - (β ^ 2 + β - 1) * (y * (1 - β)) := by ring
    rw [h4, hy'] at h3
    nlinarith
  have hl : -(1 - β ^ 2) ≤ g₂ := by
    set y := -(β ^ 2 + β - 1) / (1 + β) with hy
    have hy' : y * (1 + β) = -(β ^ 2 + β - 1) := by
      rw [hy]
      field_simp
    have h2 : β ^ 2 + β - 1 = -(y * (1 + β)) := by rw [hy', neg_neg]
    rw [h2] at hlower
    have h3 : 0 ≤ y ^ 2 * (1 + β) := by positivity
    nlinarith
  rw [hG2] at hu hl
  have hcase : a₂ ≤ 0 ∨ a₂ = 1 ∨ 2 ≤ a₂ := by omega
  rcases hcase with h | h | h
  · have : (a₂ : ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith
  · rw [h] at hu
    push_cast at hu
    have h2 : 0 < β ^ 3 + β ^ 2 - 1 := by linarith
    have h3 : (1 - β ^ 2) * (1 - β) - (β ^ 2 + β - 1) ^ 2 = -(β * (β ^ 3 + β ^ 2 - 1)) := by ring
    have h4 : (1 * β - (1 - β ^ 2) * (1 + β)) = β ^ 3 + β ^ 2 - 1 := by ring
    rw [h3, h4] at hu
    nlinarith [mul_pos h2 h1m, mul_pos h2 hβ0]
  · have h2 : (2 : ℝ) ≤ a₂ := by exact_mod_cast h
    have h3 : (2 * β - (1 - β ^ 2) * (1 + β)) * (1 - β) ≤ (1 - β ^ 2) * (1 - β) - (β ^ 2 + β - 1) ^ 2 := by
      refine le_trans ?_ hu
      refine mul_le_mul_of_nonneg_right ?_ h1m.le
      nlinarith
    have h4 : (1 - β ^ 2) < 2 * β - (1 - β ^ 2) * (1 + β) := by nlinarith
    have h5 := mul_lt_mul_of_pos_right h4 h1m
    nlinarith [sq_nonneg (β ^ 2 + β - 1)]

end Erdos349
