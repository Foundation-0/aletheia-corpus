/- Reading edition
Defines interpolation at the N-th roots of unity in one and several variables, proves
geometric error bounds for nearly holomorphic bounded functions, and deduces that
separately nearly holomorphic functions are uniformly approximable.
-/

import Mathlib
import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Complex Metric

def rootOfUnity3 (N : ℕ) : ℂ := exp (2 * Real.pi * I / N)
def rootLagrangeBasis (N : ℕ) (m : ℕ) (s : ℂ) : ℂ := (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (s * ((rootOfUnity3 N) ^ m)⁻¹) ^ k
def rootInterpolant (N : ℕ) (g : ℂ → ℂ) (s : ℂ) : ℂ := ∑ m : Fin N, g (rootOfUnity3 N ^ (m : ℕ)) * rootLagrangeBasis N m s
def multiRootInterpolant (e N : ℕ) (Ψ : (Fin e → ℂ) → ℂ) (x : Fin e → ℂ) : ℂ :=
  ∑ m : Fin e → Fin N, Ψ (fun j => rootOfUnity3 N ^ (m j : ℕ)) * ∏ j, rootLagrangeBasis N (m j) (x j)

theorem rootOfUnity_isPrimitive2 {N : ℕ} (hN : 0 < N) : IsPrimitiveRoot (rootOfUnity3 N) N :=
  Complex.isPrimitiveRoot_exp N hN.ne'

theorem norm_rootOfUnity_pow {N : ℕ} (hN : 0 < N) (m : ℕ) : ‖rootOfUnity3 N ^ m‖ = 1 := by
  rw [norm_pow, (rootOfUnity_isPrimitive2 hN).norm'_eq_one hN.ne', one_pow]

theorem norm_rootLagrangeBasis_le_one {N : ℕ} (hN : 0 < N) (m : ℕ) {s : ℂ} (hs : ‖s‖ ≤ 1) : ‖rootLagrangeBasis N m s‖ ≤ 1 := by
  unfold rootLagrangeBasis
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∑ k ∈ Finset.range N, (s * ((rootOfUnity3 N) ^ m)⁻¹) ^ k‖ ≤ N := by
    calc ‖∑ k ∈ Finset.range N, (s * ((rootOfUnity3 N) ^ m)⁻¹) ^ k‖
        ≤ ∑ k ∈ Finset.range N, ‖(s * ((rootOfUnity3 N) ^ m)⁻¹) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [norm_pow, norm_mul, norm_inv, norm_rootOfUnity_pow hN, inv_one, mul_one]
          exact pow_le_one₀ (norm_nonneg _) hs
      _ = N := by simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, (s * ((rootOfUnity3 N) ^ m)⁻¹) ^ k‖ ≤ (N : ℝ)⁻¹ * N :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := inv_mul_cancel₀ hN'.ne'

theorem rootOfUnity_pow_mod {N : ℕ} (hN : 0 < N) (k : ℕ) : rootOfUnity3 N ^ k = rootOfUnity3 N ^ (k % N) := by
  conv_lhs => rw [← Nat.div_add_mod k N, pow_add, pow_mul, (rootOfUnity_isPrimitive2 hN).pow_eq_one, one_pow, one_mul]

theorem sum_rootOfUnity_orthogonality {N : ℕ} (hN : 0 < N) (a l : ℕ) (ha : a < N) (hl : l < N) :
    ∑ m : Fin N, (rootOfUnity3 N ^ a * (rootOfUnity3 N ^ l)⁻¹) ^ (m : ℕ) = if a = l then (N : ℂ) else 0 := by
  have hw0 : rootOfUnity3 N ≠ 0 := by unfold rootOfUnity3; exact Complex.exp_ne_zero _
  rw [Fin.sum_univ_eq_sum_range (fun m => (rootOfUnity3 N ^ a * (rootOfUnity3 N ^ l)⁻¹) ^ m)]
  split_ifs with h
  · subst h
    rw [mul_inv_cancel₀ (pow_ne_zero _ hw0)]
    simp
  · have hRatioNeOne : rootOfUnity3 N ^ a * (rootOfUnity3 N ^ l)⁻¹ ≠ 1 := by
      intro h1
      apply h
      have h2 : rootOfUnity3 N ^ a = rootOfUnity3 N ^ l := by
        have := congrArg (· * rootOfUnity3 N ^ l) h1
        simpa [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hw0)] using this
      exact (rootOfUnity_isPrimitive2 hN).pow_inj ha hl h2
    rw [geom_sum_eq hRatioNeOne]
    have hRatioPowEqOne : (rootOfUnity3 N ^ a * (rootOfUnity3 N ^ l)⁻¹) ^ N = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a N, mul_comm l N, pow_mul, pow_mul,
        (rootOfUnity_isPrimitive2 hN).pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    rw [hRatioPowEqOne, sub_self, zero_div]

theorem sum_pow_mul_rootLagrangeBasis {N : ℕ} (hN : 0 < N) (k : ℕ) (s : ℂ) :
    ∑ m : Fin N, (rootOfUnity3 N ^ (m : ℕ)) ^ k * rootLagrangeBasis N m s = s ^ (k % N) := by
  have hw0 : rootOfUnity3 N ≠ 0 := by unfold rootOfUnity3; exact Complex.exp_ne_zero _
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have step : ∀ m : Fin N, (rootOfUnity3 N ^ (m : ℕ)) ^ k * rootLagrangeBasis N m s =
      (N : ℂ)⁻¹ * ∑ l ∈ Finset.range N, s ^ l * (rootOfUnity3 N ^ (k % N) * (rootOfUnity3 N ^ l)⁻¹) ^ (m : ℕ) := by
    intro m
    unfold rootLagrangeBasis
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← rootOfUnity_pow_mod hN k]
    rw [mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (m : ℕ) k,
      mul_comm (m : ℕ) l]
    ring
  rw [Finset.sum_congr rfl (fun m _ => step m), ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun l hl => by rw [sum_rootOfUnity_orthogonality hN (k % N) l (Nat.mod_lt _ hN) (Finset.mem_range.1 hl)])]
  rw [Finset.sum_eq_single (k % N)]
  · simp
    field_simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.mod_lt _ hN)) h

theorem multiRootInterpolant_differentiable (e N : ℕ) (Ψ : (Fin e → ℂ) → ℂ) : Differentiable ℂ (multiRootInterpolant e N Ψ) := by
  unfold multiRootInterpolant rootLagrangeBasis
  fun_prop

theorem exists_taylor_coeffs_geometric_bound {φ : ℂ → ℂ} {M : ℝ} (hφ : DifferentiableOn ℂ φ (ball 0 2))
    (hM : ∀ z ∈ ball (0 : ℂ) 2, ‖φ z‖ ≤ M) :
    ∃ a : ℕ → ℂ, (∀ k, ‖a k‖ ≤ M * (2 / 3) ^ k) ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun k => z ^ k * a k) (φ z) := by
  set R : NNReal := ⟨3 / 2, by norm_num⟩ with hR
  have hRCastEq : (R : ℝ) = 3 / 2 := rfl
  have hRPos : (0 : NNReal) < R := by
    rw [← NNReal.coe_lt_coe, hRCastEq]; norm_num
  have hd : DifferentiableOn ℂ φ (closedBall 0 R) :=
    hφ.mono (closedBall_subset_ball (by rw [hRCastEq]; norm_num))
  have hps := hd.hasFPowerSeriesOnBall hRPos
  have hMNonneg21 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  refine ⟨fun k => cauchyPowerSeries φ 0 R k (fun _ => 1), fun k => ?_, fun z hz => ?_⟩
  · have hint : ∫ θ : ℝ in (0)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖ ≤ M * (2 * Real.pi) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := M)
        (f := fun θ => ‖φ (circleMap 0 R θ)‖) (fun θ _ => by
          rw [norm_norm]
          apply hM
          rw [mem_ball_zero_iff, norm_circleMap_zero, hRCastEq]
          norm_num)
      calc _ ≤ ‖∫ θ : ℝ in (0)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖‖ := Real.le_norm_self _
        _ ≤ M * |2 * Real.pi - 0| := h1
        _ = M * (2 * Real.pi) := by rw [sub_zero, abs_of_pos (by positivity)]
    have hInvAbsREq : |(R : ℝ)|⁻¹ = 2 / 3 := by rw [hRCastEq]; norm_num
    calc ‖cauchyPowerSeries φ 0 R k (fun _ => 1)‖
        ≤ ‖cauchyPowerSeries φ 0 R k‖ * ∏ _i : Fin k, ‖(1 : ℂ)‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖cauchyPowerSeries φ 0 R k‖ := by simp
      _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖) * |(R : ℝ)|⁻¹ ^ k :=
          norm_cauchyPowerSeries_le _ _ _ _
      _ ≤ ((2 * Real.pi)⁻¹ * (M * (2 * Real.pi))) * (2 / 3) ^ k := by
          rw [hInvAbsREq]; gcongr
      _ = M * (2 / 3) ^ k := by field_simp
  · have hz' : z ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.eball_coe, mem_ball_zero_iff, hRCastEq]
      linarith
    have h1 := hps.hasSum hz'
    simp only [zero_add] at h1
    convert h1 using 1
    funext k
    have h2 := (cauchyPowerSeries φ 0 R k).map_smul_univ (fun _ => z) (fun _ => (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    rw [h2]

theorem norm_sub_interpolant_le_of_holomorphic {N : ℕ} (hN : 0 < N) {φ : ℂ → ℂ} {M : ℝ} (hφ : DifferentiableOn ℂ φ (ball 0 2))
    (hM : ∀ z ∈ ball (0 : ℂ) 2, ‖φ z‖ ≤ M) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    ‖φ s - rootInterpolant N φ s‖ ≤ 8 * M * (8 / 9) ^ N := by
  obtain ⟨a, ha, hsum⟩ := exists_taylor_coeffs_geometric_bound hφ hM
  have hMNonneg21 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  have hI : HasSum (fun k => a k * s ^ (k % N)) (rootInterpolant N φ s) := by
    have h1 : ∀ m : Fin N, HasSum (fun k => (rootOfUnity3 N ^ (m : ℕ)) ^ k * a k * rootLagrangeBasis N m s)
        (φ (rootOfUnity3 N ^ (m : ℕ)) * rootLagrangeBasis N m s) :=
      fun m => (hsum _ (norm_rootOfUnity_pow hN m).le).mul_right _
    have h2 := hasSum_sum (s := Finset.univ) (fun m _ => h1 m)
    unfold rootInterpolant
    convert h2 using 1
    funext k
    rw [← sum_pow_mul_rootLagrangeBasis hN k s, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => by ring)
  have hD := (hsum s hs).sub hI
  have hg : HasSum (fun k : ℕ => 2 * M * (8 / 9) ^ N * (3 / 4) ^ k) (2 * M * (8 / 9) ^ N * 4) := by
    have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).mul_left
      (2 * M * (8 / 9) ^ N)
    convert h1 using 1
    norm_num
  have hb : ∀ k, ‖s ^ k * a k - a k * s ^ (k % N)‖ ≤ 2 * M * (8 / 9) ^ N * (3 / 4) ^ k := by
    intro k
    by_cases hk : k < N
    · rw [Nat.mod_eq_of_lt hk, mul_comm (s ^ k), sub_self, norm_zero]
      positivity
    · replace hk := not_lt.1 hk
      have e1 : ‖s ^ k * a k - a k * s ^ (k % N)‖ ≤ 2 * (M * (2 / 3) ^ k) := by
        calc _ ≤ ‖s ^ k * a k‖ + ‖a k * s ^ (k % N)‖ := norm_sub_le _ _
          _ ≤ M * (2 / 3) ^ k + M * (2 / 3) ^ k := by
            gcongr
            · rw [norm_mul, norm_pow]
              exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)).trans (ha k)
            · rw [norm_mul, norm_pow]
              exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)).trans (ha k)
          _ = _ := by ring
      have e2 : (2 / 3 : ℝ) ^ k ≤ (8 / 9) ^ N * (3 / 4) ^ k := by
        calc (2 / 3 : ℝ) ^ k = (8 / 9) ^ k * (3 / 4) ^ k := by rw [← mul_pow]; norm_num
          _ ≤ (8 / 9) ^ N * (3 / 4) ^ k :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 8 / 9) (by norm_num) hk)
              (by positivity)
      calc _ ≤ 2 * (M * (2 / 3) ^ k) := e1
        _ ≤ 2 * (M * ((8 / 9) ^ N * (3 / 4) ^ k)) := by gcongr
        _ = _ := by ring
  calc ‖φ s - rootInterpolant N φ s‖ ≤ 2 * M * (8 / 9) ^ N * 4 := hD.norm_le_of_bounded hg hb
    _ = 8 * M * (8 / 9) ^ N := by ring

theorem norm_sub_interpolant_le_of_near_holo {N : ℕ} (hN : 0 < N) {g φ : ℂ → ℂ} {δ : ℝ} (hg : ∀ z, ‖g z‖ ≤ 1)
    (hφ : DifferentiableOn ℂ φ (ball 0 2)) (hApproxLe : ∀ z ∈ ball (0 : ℂ) 2, ‖g z - φ z‖ ≤ δ) {s : ℂ} (hs : ‖s‖ < 1) :
    ‖g s - rootInterpolant N g s‖ ≤ (N + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N := by
  have hM : ∀ z ∈ ball (0 : ℂ) 2, ‖φ z‖ ≤ 1 + δ := fun z hz => by
    calc ‖φ z‖ = ‖g z - (g z - φ z)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖g z‖ + ‖g z - φ z‖ := norm_sub_le _ _
      _ ≤ 1 + δ := add_le_add (hg z) (hApproxLe z hz)
  have hSMemBall : s ∈ ball (0 : ℂ) 2 := by rw [mem_ball_zero_iff]; linarith
  have h1 := norm_sub_interpolant_le_of_holomorphic hN hφ hM hs.le
  have h2 : ‖rootInterpolant N g s - rootInterpolant N φ s‖ ≤ N * δ := by
    unfold rootInterpolant
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ m : Fin N, ‖g (rootOfUnity3 N ^ (m : ℕ)) * rootLagrangeBasis N m s - φ (rootOfUnity3 N ^ (m : ℕ)) * rootLagrangeBasis N m s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m : Fin N, δ := Finset.sum_le_sum (fun m _ => by
          rw [← sub_mul, norm_mul]
          have hw : rootOfUnity3 N ^ (m : ℕ) ∈ ball (0 : ℂ) 2 := by
            rw [mem_ball_zero_iff, norm_rootOfUnity_pow hN]; norm_num
          exact (mul_le_of_le_one_right (norm_nonneg _) (norm_rootLagrangeBasis_le_one hN m hs.le)).trans (hApproxLe _ hw))
      _ = N * δ := by simp
  have h3 := hApproxLe s hSMemBall
  calc ‖g s - rootInterpolant N g s‖ = ‖((g s - φ s) + (φ s - rootInterpolant N φ s)) - (rootInterpolant N g s - rootInterpolant N φ s)‖ := by
        congr 1; ring
    _ ≤ ‖(g s - φ s) + (φ s - rootInterpolant N φ s)‖ + ‖rootInterpolant N g s - rootInterpolant N φ s‖ := norm_sub_le _ _
    _ ≤ (‖g s - φ s‖ + ‖φ s - rootInterpolant N φ s‖) + ‖rootInterpolant N g s - rootInterpolant N φ s‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (δ + 8 * (1 + δ) * (8 / 9) ^ N) + N * δ := by gcongr
    _ = _ := by ring

theorem multiRootInterpolant_succ {e N : ℕ} (Ψ : (Fin (e + 1) → ℂ) → ℂ) (x : Fin (e + 1) → ℂ) :
    multiRootInterpolant (e + 1) N Ψ x = ∑ m0 : Fin N, rootLagrangeBasis N m0 (x 0) *
      multiRootInterpolant e N (fun y => Ψ (Fin.cons (rootOfUnity3 N ^ (m0 : ℕ)) y)) (Fin.tail x) := by
  unfold multiRootInterpolant
  rw [← (Fin.consEquiv (fun _ => Fin N)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun m0 _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m' _ => ?_)
  rw [Fin.prod_univ_succ]
  have h1 : (fun j => rootOfUnity3 N ^ ((Fin.consEquiv (fun _ => Fin N) (m0, m') j : Fin N) : ℕ)) =
      Fin.cons (rootOfUnity3 N ^ (m0 : ℕ)) (fun j => rootOfUnity3 N ^ (m' j : ℕ)) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [Fin.consEquiv]
  rw [h1]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.tail]
  ring

theorem norm_sub_multiInterpolant_le {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 ≤ δ) : ∀ (e : ℕ) (Ψ : (Fin e → ℂ) → ℂ), (∀ x, ‖Ψ x‖ ≤ 1) →
    (∀ x ∈ ball (0 : Fin e → ℂ) 2, ∀ j, ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 2) ∧
      ∀ s ∈ ball (0 : ℂ) 2, ‖Ψ (Function.update x j s) - φ s‖ ≤ δ) →
    ∀ x : Fin e → ℂ, (∀ j, ‖x j‖ < 1) →
      ‖Ψ x - multiRootInterpolant e N Ψ x‖ ≤ ((N : ℝ) + 1) ^ e * (((N : ℝ) + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N) := by
  intro e
  induction e with
  | zero =>
    intro Ψ _ _ x _
    have h1 : multiRootInterpolant 0 N Ψ x = Ψ x := by
      unfold multiRootInterpolant
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fintype.sum_unique]
      congr 1
      funext j
      exact j.elim0
    rw [h1, sub_self, norm_zero]
    positivity
  | succ e ih =>
    intro Ψ hΨ hApprox42 x hx
    set A : ℝ := ((N : ℝ) + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N with hA
    have hANonneg : 0 ≤ A := by positivity
    have hx2 : x ∈ ball (0 : Fin (e + 1) → ℂ) 2 := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
      intro j
      linarith [hx j]
    obtain ⟨φ, hφ, hApproxLe⟩ := hApprox42 x hx2 0
    set g : ℂ → ℂ := fun s => Ψ (Fin.cons s (Fin.tail x)) with hg
    have hgu : ∀ s, g s = Ψ (Function.update x 0 s) := by
      intro s
      rw [hg]
      congr 1
      conv_rhs => rw [← Fin.cons_self_tail x]
      rw [Fin.update_cons_zero]
    have h1 : ‖g (x 0) - rootInterpolant N g (x 0)‖ ≤ A :=
      norm_sub_interpolant_le_of_near_holo hN (fun z => by rw [hgu]; exact hΨ _) hφ (fun z hz => by rw [hgu]; exact hApproxLe z hz) (hx 0)
    have hgx : g (x 0) = Ψ x := by rw [hg]; simp only [Fin.cons_self_tail]
    set psiSlice : Fin N → (Fin e → ℂ) → ℂ := fun m0 y => Ψ (Fin.cons (rootOfUnity3 N ^ (m0 : ℕ)) y) with hTransform2
    have h2 : ∀ m0 : Fin N, ‖psiSlice m0 (Fin.tail x) - multiRootInterpolant e N (psiSlice m0) (Fin.tail x)‖ ≤ ((N : ℝ) + 1) ^ e * A := by
      intro m0
      refine ih (psiSlice m0) (fun y => hΨ _) (fun y hy j => ?_) (Fin.tail x) (fun j => hx j.succ)
      have hy2 : (Fin.cons (rootOfUnity3 N ^ (m0 : ℕ)) y : Fin (e + 1) → ℂ) ∈ ball (0 : Fin (e + 1) → ℂ) 2 := by
        rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
        rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)] at hy
        intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · rw [Fin.cons_zero, norm_rootOfUnity_pow hN]; norm_num
        · rw [Fin.cons_succ]; exact hy i'
      obtain ⟨φ', hφ', hPhiSucc⟩ := hApprox42 _ hy2 j.succ
      refine ⟨φ', hφ', fun s hs => ?_⟩
      have := hPhiSucc s hs
      rwa [← Fin.cons_update] at this
    have hsplit := multiRootInterpolant_succ (N := N) Ψ x
    have hI : rootInterpolant N g (x 0) = ∑ m0 : Fin N, rootLagrangeBasis N m0 (x 0) * psiSlice m0 (Fin.tail x) := by
      unfold rootInterpolant
      refine Finset.sum_congr rfl (fun m0 _ => ?_)
      rw [hg, hTransform2]
      ring
    have hdiff : Ψ x - multiRootInterpolant (e + 1) N Ψ x = (g (x 0) - rootInterpolant N g (x 0)) +
        ∑ m0 : Fin N, rootLagrangeBasis N m0 (x 0) * (psiSlice m0 (Fin.tail x) - multiRootInterpolant e N (psiSlice m0) (Fin.tail x)) := by
      rw [hsplit, hI, hgx]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    have h3 : ‖∑ m0 : Fin N, rootLagrangeBasis N m0 (x 0) * (psiSlice m0 (Fin.tail x) - multiRootInterpolant e N (psiSlice m0) (Fin.tail x))‖ ≤
        N * (((N : ℝ) + 1) ^ e * A) := by
      calc _ ≤ ∑ m0 : Fin N, ‖rootLagrangeBasis N m0 (x 0) * (psiSlice m0 (Fin.tail x) - multiRootInterpolant e N (psiSlice m0) (Fin.tail x))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m0 : Fin N, ((N : ℝ) + 1) ^ e * A := Finset.sum_le_sum (fun m0 _ => by
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (norm_rootLagrangeBasis_le_one hN m0 (hx 0).le)).trans (h2 m0))
        _ = N * (((N : ℝ) + 1) ^ e * A) := by simp
    have h4 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ e := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    calc _ ≤ ‖g (x 0) - rootInterpolant N g (x 0)‖ + ‖∑ m0 : Fin N, rootLagrangeBasis N m0 (x 0) *
            (psiSlice m0 (Fin.tail x) - multiRootInterpolant e N (psiSlice m0) (Fin.tail x))‖ := norm_add_le _ _
      _ ≤ A + N * (((N : ℝ) + 1) ^ e * A) := add_le_add h1 h3
      _ ≤ ((N : ℝ) + 1) ^ e * A + N * (((N : ℝ) + 1) ^ e * A) := by nlinarith
      _ = ((N : ℝ) + 1) ^ (e + 1) * A := by ring

theorem separately_near_holo_approx : LocalIntegrality2 := by
  intro e ε hε
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one e (r := 8 / 9)
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hEventuallyDecay : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ e * (8 / 9) ^ n < ε / (2 * 2 ^ e * 16) :=
    ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hDecayAtN, hN1⟩ := (hEventuallyDecay.and (Filter.eventually_ge_atTop 1)).exists
  have hNPos : 0 < N := hN1
  have hOneLeNReal : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set K : ℝ := ((N : ℝ) + 1) ^ e with hK
  have hK0 : 0 < K := by positivity
  set δ : ℝ := min 1 (ε / (2 * (K * ((N : ℝ) + 1)))) with hδ
  have hDeltaPos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  refine ⟨δ, hDeltaPos, fun Ψ hΨ hApprox42 => ⟨multiRootInterpolant e N Ψ, (multiRootInterpolant_differentiable e N Ψ).differentiableOn, fun x hx => ?_⟩⟩
  have hxj : ∀ j, ‖x j‖ < 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos] at hx
    exact hx
  have h1 := norm_sub_multiInterpolant_le hNPos hDeltaPos.le e Ψ hΨ hApprox42 x hxj
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (2 * (K * ((N : ℝ) + 1))) := min_le_right _ _
  have hKLeTwoPowMul : K ≤ 2 ^ e * (N : ℝ) ^ e := by
    rw [hK, ← mul_pow]
    gcongr
    linarith
  have e1 : K * ((N : ℝ) + 1) * δ ≤ ε / 2 := by
    calc K * ((N : ℝ) + 1) * δ ≤ K * ((N : ℝ) + 1) * (ε / (2 * (K * ((N : ℝ) + 1)))) := by gcongr
      _ = ε / 2 := by field_simp
  have e2 : 16 * K * (8 / 9 : ℝ) ^ N ≤ ε / 2 := by
    have hNineBound : (0 : ℝ) ≤ (8 / 9) ^ N := by positivity
    calc 16 * K * (8 / 9 : ℝ) ^ N ≤ 16 * (2 ^ e * (N : ℝ) ^ e) * (8 / 9) ^ N := by gcongr
      _ = 16 * 2 ^ e * ((N : ℝ) ^ e * (8 / 9) ^ N) := by ring
      _ ≤ 16 * 2 ^ e * (ε / (2 * 2 ^ e * 16)) := by gcongr
      _ = ε / 2 := by field_simp
  have hNineBound : (0 : ℝ) ≤ (8 / 9) ^ N := by positivity
  calc ‖Ψ x - multiRootInterpolant e N Ψ x‖ ≤ K * (((N : ℝ) + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N) := h1
    _ ≤ K * ((N : ℝ) + 1) * δ + 16 * K * (8 / 9 : ℝ) ^ N := by
        have hh := mul_le_mul_of_nonneg_left hδ1 (by positivity : (0 : ℝ) ≤ 8 * K * (8 / 9) ^ N)
        have hErrorExpansion : K * (((N : ℝ) + 1) * δ + 8 * (1 + δ) * (8 / 9) ^ N) =
            K * ((N : ℝ) + 1) * δ + 8 * K * (8 / 9) ^ N + 8 * K * (8 / 9) ^ N * δ := by ring
        rw [hErrorExpansion]
        linarith
    _ ≤ ε := by linarith

end PureShimura2.SubdataAndModularForms
