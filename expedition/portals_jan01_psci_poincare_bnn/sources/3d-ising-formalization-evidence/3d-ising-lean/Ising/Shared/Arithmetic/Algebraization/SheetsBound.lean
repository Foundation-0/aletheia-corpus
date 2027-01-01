import Ising.Shared.Arithmetic.Algebraization.Definitions

/-!
# Proposition 9.3, Stage S: bounds on the roots

Helpers for Step 1 of Route P (`ArtAlgSheets.lean`).

* `artAlgS_root_bound`: Cauchy's bound. If `w` is a root of `P_z` then `u = q w` is a root of
  the monic polynomial `Yⁿ + Σ_j q^(n - j) a_j(z) Yʲ`, and a root `u` of a monic
  `Yⁿ + Σ_j c_j Yʲ` has `‖u‖ ≤ max 1 (Σ_j ‖c_j‖)`.
* `artAlgS_pole_clearing`: for `a_j` meromorphic on `ℂ`, a centre `σ` and a radius `R`, the
  polynomial `g(z) = (z - σ)^b Q(z)` (with `Q(σ) = 1`) clears the poles of all `a_j` in the
  closed disc, so each `g a_j` is continuous on the closed disc; with `n - j ≥ 1` and Cauchy's
  bound this bounds `g(z) y` for all roots `y` of `P_z`.
-/

noncomputable section

open Filter Topology
open scoped Polynomial

namespace Ising3D

/-- **Cauchy's root bound.** If `w` is a root of `P_z` and `q ∈ ℂ`, then
`‖q w‖ ≤ 1 + Σ_j ‖q^(n - j) a_j(z)‖`. -/
theorem artAlgS_root_bound {n : ℕ} (a : Fin n → ℂ → ℂ) (z q w : ℂ)
    (hw : (artAlgPoly a z).IsRoot w) :
    ‖q * w‖ ≤ 1 + ∑ j : Fin n, ‖q ^ (n - (j : ℕ)) * a j z‖ := by
  set u := q * w with hu
  set c : Fin n → ℂ := fun j ↦ q ^ (n - (j : ℕ)) * a j z with hc
  have hw' : w ^ n + ∑ j : Fin n, a j z * w ^ (j : ℕ) = 0 := by
    rw [← artAlgPoly_eval]
    exact hw
  have hterm : ∀ j : Fin n, c j * u ^ (j : ℕ) = q ^ n * (a j z * w ^ (j : ℕ)) := by
    intro j
    have e : q ^ n = q ^ (n - (j : ℕ)) * q ^ (j : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel j.2.le]
    rw [hc, hu, e, mul_pow]
    ring
  have hrel : u ^ n = -∑ j : Fin n, c j * u ^ (j : ℕ) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, hu, mul_pow,
      eq_neg_iff_add_eq_zero, ← mul_add, hw', mul_zero]
  have hS : 0 ≤ ∑ j : Fin n, ‖c j‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  by_cases hu1 : ‖u‖ ≤ 1
  · linarith
  push Not at hu1
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hrel
  have hbound : ‖u‖ ^ n ≤ (∑ j : Fin n, ‖c j‖) * ‖u‖ ^ (n - 1) := by
    calc ‖u‖ ^ n = ‖∑ j : Fin n, c j * u ^ (j : ℕ)‖ := by rw [← norm_pow, hrel, norm_neg]
      _ ≤ ∑ j : Fin n, ‖c j * u ^ (j : ℕ)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n, ‖c j‖ * ‖u‖ ^ (n - 1) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_pow]
          have hj := j.2
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1.le (by omega)) (norm_nonneg _)
      _ = (∑ j : Fin n, ‖c j‖) * ‖u‖ ^ (n - 1) := (Finset.sum_mul _ _ _).symm
  have hpos : 0 < ‖u‖ ^ (n - 1) := pow_pos (by linarith) _
  have e : ‖u‖ ^ n = ‖u‖ * ‖u‖ ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  rw [e] at hbound
  have := le_of_mul_le_mul_right hbound hpos
  linarith

/-- For finitely many functions meromorphic at `u` there is one order `N` with every
`(z - u)^N a_j(z)` analytic at `u`. -/
theorem artAlgS_exists_clearing_order {n : ℕ} {a : Fin n → ℂ → ℂ} {u : ℂ}
    (ha : ∀ j, MeromorphicAt (a j) u) :
    ∃ N : ℕ, ∀ j, AnalyticAt ℂ (fun z ↦ (z - u) ^ N * a j z) u := by
  choose k hk using ha
  refine ⟨∑ i, k i, fun j ↦ ?_⟩
  have hle : k j ≤ ∑ i, k i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (k i)) (Finset.mem_univ j)
  have e : (fun z ↦ (z - u) ^ (∑ i, k i) * a j z) =
      fun z ↦ (z - u) ^ (∑ i, k i - k j) * ((z - u) ^ k j • a j z) := by
    funext z
    rw [smul_eq_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [e]
  exact (Differentiable.analyticAt (by fun_prop) u).mul (hk j)

/-- **Clearing the poles of all coefficients at once.** For `a_j` meromorphic on `ℂ`, a centre
`σ` and a radius `R` there are `b ∈ ℕ` and `Q ∈ ℂ[X]` with `Q(σ) = 1` such that
`‖(z - σ)^b Q(z) y‖ ≤ B` for all good `z` with `‖z - σ‖ ≤ R` and all roots `y` of `P_z`. -/
theorem artAlgS_pole_clearing {n : ℕ} (a : Fin n → ℂ → ℂ)
    (ha : ∀ j, MeromorphicOn (a j) Set.univ) (σ : ℂ) (R : ℝ) :
    ∃ (b : ℕ) (Q : ℂ[X]), Q.eval σ = 1 ∧ ∃ B : ℝ, ∀ z ∈ Metric.closedBall σ R,
      z ∉ artAlgBad a → ∀ y, (artAlgPoly a z).IsRoot y →
        ‖(z - σ) ^ b * Q.eval z * y‖ ≤ B := by
  classical
  have ham : ∀ u j, MeromorphicAt (a j) u := fun u j ↦ ha j u (Set.mem_univ u)
  choose N hN using fun u ↦ artAlgS_exists_clearing_order (ham u)
  -- the finitely many points of the closed disc where some `a_j` is not analytic
  set S : Set ℂ := Metric.closedBall σ R ∩ {u | ∀ j, AnalyticAt ℂ (a j) u}ᶜ with hS
  have hopen : IsOpen {u : ℂ | ∀ j, AnalyticAt ℂ (a j) u} := by
    have e : {u : ℂ | ∀ j, AnalyticAt ℂ (a j) u} = ⋂ j, {u | AnalyticAt ℂ (a j) u} := by
      ext
      simp
    rw [e]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_analyticAt ℂ (a j)
  have hScomp : IsCompact S := (isCompact_closedBall σ R).inter_right hopen.isClosed_compl
  have hSdisc : IsDiscrete S := by
    rw [isDiscrete_iff_nhdsNE]
    intro x _
    rw [inf_principal_eq_bot]
    filter_upwards [eventually_all.2 fun j ↦ (ham x j).eventually_analyticAt] with z hz
    exact fun hzS ↦ hzS.2 hz
  have hSfin : S.Finite := hScomp.finite hSdisc
  -- the clearing polynomial
  set T := hSfin.toFinset.erase σ with hT
  have hQ₀σ : (∏ u ∈ T, (σ - u) ^ N u) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun u hu ↦ pow_ne_zero _ ?_
    rw [sub_ne_zero]
    exact fun h ↦ (Finset.ne_of_mem_erase hu) h.symm
  set c : ℂ := (∏ u ∈ T, (σ - u) ^ N u)⁻¹ with hc
  set Q : ℂ[X] := Polynomial.C c * ∏ u ∈ T, (Polynomial.X - Polynomial.C u) ^ N u with hQ
  have hQeval : ∀ z, Q.eval z = c * ∏ u ∈ T, (z - u) ^ N u := fun z ↦ by
    simp [hQ, Polynomial.eval_prod]
  refine ⟨N σ, Q, by rw [hQeval, hc, inv_mul_cancel₀ hQ₀σ], ?_⟩
  set g : ℂ → ℂ := fun z ↦ (z - σ) ^ N σ * Q.eval z with hg
  have hgd : Differentiable ℂ g :=
    (by fun_prop : Differentiable ℂ fun z : ℂ ↦ (z - σ) ^ N σ).mul Q.differentiable
  -- `g a_j` is analytic at every point of the closed disc
  have hana : ∀ j, ∀ u ∈ Metric.closedBall σ R, AnalyticAt ℂ (fun z ↦ g z * a j z) u := by
    intro j u hu
    by_cases hall : ∀ i, AnalyticAt ℂ (a i) u
    · exact (hgd.analyticAt u).mul (hall j)
    by_cases huσ : u = σ
    · rw [huσ]
      have e : (fun z ↦ g z * a j z) = fun z ↦ Q.eval z * ((z - σ) ^ N σ * a j z) := by
        funext z
        simp only [hg]
        ring
      rw [e]
      exact (Q.differentiable.analyticAt σ).mul (hN σ j)
    · have huT : u ∈ T := Finset.mem_erase.mpr ⟨huσ, hSfin.mem_toFinset.mpr ⟨hu, hall⟩⟩
      set Ru : ℂ[X] := ∏ v ∈ T.erase u, (Polynomial.X - Polynomial.C v) ^ N v with hRu
      have e : (fun z ↦ g z * a j z) =
          fun z ↦ ((z - σ) ^ N σ * (c * Ru.eval z)) * ((z - u) ^ N u * a j z) := by
        funext z
        simp only [hg, hQeval, hRu, Polynomial.eval_prod, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [← Finset.mul_prod_erase T _ huT]
        ring
      rw [e]
      have hd : Differentiable ℂ fun z : ℂ ↦ (z - σ) ^ N σ * (c * Ru.eval z) :=
        (by fun_prop : Differentiable ℂ fun z : ℂ ↦ (z - σ) ^ N σ).mul
          (Ru.differentiable.const_mul c)
      exact (hd.analyticAt u).mul (hN u j)
  -- bounds on the compact closed disc
  have hcomp := isCompact_closedBall σ R
  obtain ⟨G, hG⟩ := hcomp.exists_bound_of_continuousOn hgd.continuous.continuousOn
  have hK : ∀ j, ∃ K : ℝ, ∀ z ∈ Metric.closedBall σ R, ‖g z * a j z‖ ≤ K := fun j ↦
    hcomp.exists_bound_of_continuousOn
      (fun u hu ↦ (hana j u hu).continuousAt.continuousWithinAt)
  choose K hK using hK
  set M := max G 1 with hM
  refine ⟨1 + ∑ j : Fin n, M ^ n * K j, fun z hz _ y hy ↦ ?_⟩
  show ‖g z * y‖ ≤ _
  have hb := artAlgS_root_bound a z (g z) y hy
  have hsum : ∑ j : Fin n, ‖g z ^ (n - (j : ℕ)) * a j z‖ ≤ ∑ j : Fin n, M ^ n * K j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj : n - (j : ℕ) = (n - (j : ℕ) - 1) + 1 := by
      have := j.2
      omega
    rw [hj, pow_succ, mul_assoc, norm_mul, norm_pow]
    have hgz : ‖g z‖ ≤ M := (hG z hz).trans (le_max_left _ _)
    have hM1 : 1 ≤ M := le_max_right _ _
    have hKj : 0 ≤ K j := (norm_nonneg _).trans (hK j z hz)
    calc ‖g z‖ ^ (n - (j : ℕ) - 1) * ‖g z * a j z‖ ≤ M ^ (n - (j : ℕ) - 1) * K j :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hgz _) (hK j z hz) (norm_nonneg _)
            (by positivity)
      _ ≤ M ^ n * K j := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 (by omega)) hKj
  linarith

end Ising3D
