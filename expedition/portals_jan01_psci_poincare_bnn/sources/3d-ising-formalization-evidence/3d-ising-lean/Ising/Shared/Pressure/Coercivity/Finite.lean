import Ising.Shared.Pressure.Coercivity.Bipartite

/-!
# Curvature floors: the finite-volume variance bounds

The finite-volume statements of claim SCALAR-COMPACT-COERCIVITY-v2, on an arbitrary finite
region `Λ ⊆ ℤ³` with free boundary (the upstream text uses even tori; the constants are the
same):

* `coerc_hasDerivAt_energy`: `d⟨E⟩/dK = Var(E)`;
* `coerc_aniso_sameSign`, `coerc_aniso_signed` (SC-C3): for nonnegative couplings,
  `vᵀ Cov v ≥ sech²(2 Σ K) Σ_d v_d² |bonds_d|` for `v ≥ 0`, and with `sech⁴` for every `v`;
* `coerc_var_ge_card` (SC-C1): `Var(E) ≥ |bonds| sech²(6K)`;
* `coerc_var_ge_mean` (SC-C4): `Var(E) ≥ (12 / sinh 12K) ⟨E⟩` and `⟨E⟩ ≥ 0` for `K > 0`.

All of them follow from the conditional variance inequality over one sublattice
(`coerc_lattice_condVar`).
-/

open Filter Topology

namespace Ising3D

/-- The derivative of the finite-volume energy in the coupling is its variance. -/
theorem coerc_hasDerivAt_energy (Λ : Finset Site) (K : ℝ) :
    HasDerivAt (fun K' ↦ gibbs Λ (fun _ ↦ K') 0 (coerc_energy Λ)) (coerc_var Λ K) K := by
  have h := hasDerivAt_gibbs Λ (coerc_energy Λ) K
  convert h using 1
  have e1 : (fun S ↦ ∑ b ∈ bonds Λ, coerc_energy Λ S * bondSpin b S) =
      fun S ↦ coerc_energy Λ S ^ 2 := by
    funext S
    rw [← Finset.mul_sum, sq]
    rfl
  have e2 : (fun S ↦ ∑ b ∈ bonds Λ, bondSpin b S) = coerc_energy Λ := rfl
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← gibbs_finset_sum, ← gibbs_finset_sum, e1, e2,
    coerc_var, sq (gibbs Λ (fun _ ↦ K) 0 (coerc_energy Λ))]

/-- The first derivative of `log Z_Λ` in the coupling is the mean energy. -/
theorem coerc_hasDerivAt_log_partitionFn (Λ : Finset Site) (K : ℝ) :
    HasDerivAt (fun K' ↦ Real.log (partitionFn Λ (fun _ ↦ K') 0))
      (gibbs Λ (fun _ ↦ K) 0 (coerc_energy Λ)) K := by
  have h := hasDerivAt_log_partitionFn Λ K
  rwa [← gibbs_finset_sum] at h

/-- **Conditional variance bound for the directional energies.** For nonnegative couplings,
`vᵀ Cov v ≥ sech²(2 Σ K) Σ_{j of parity p} ⟨field_j(v)²⟩`. -/
theorem coerc_quad_ge_sum_field_sq (Λ : Finset Site) (p : Bool) {K : Fin 3 → ℝ}
    (hK : ∀ d, 0 ≤ K d) (v : Fin 3 → ℝ) :
    (∑ j ∈ coerc_side Λ p, gibbs Λ K 0 (fun S ↦ coerc_field Λ p v j S ^ 2)) /
        Real.cosh (2 * ∑ d, K d) ^ 2 ≤ coerc_quad Λ K v := by
  have h := (coerc_lattice_condVar Λ K p (coerc_wEnergy Λ v) (fun j S ↦ coerc_field Λ p v j S)
    (fun X hX T _ j _ ↦ coerc_field_union Λ p v j (Finset.mem_powerset.1 hX))
    (fun S _ ↦ coerc_wEnergy_eq_sum_side Λ p v S)).2
  unfold coerc_quad
  simp only [coerc_sum_dirEnergy]
  refine le_trans ?_ h
  rw [← gibbs_finset_sum, div_eq_mul_one_div, mul_comm, ← coerc_gibbs_const_mul]
  refine coerc_gibbs_mono Λ K 0 fun S _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc 1 / Real.cosh (2 * ∑ d, K d) ^ 2 * coerc_field Λ p v j S ^ 2
      ≤ 1 / Real.cosh (coerc_field Λ p K j S) ^ 2 * coerc_field Λ p v j S ^ 2 :=
        mul_le_mul_of_nonneg_right (coerc_inv_cosh_sq_le Λ p hK j S) (sq_nonneg _)
    _ = _ := by ring

/-- **SC-C3, same-sign directions, free regions.** For nonnegative couplings and a direction
`v` with nonnegative entries,
`vᵀ Cov v ≥ sech²(2 Σ K) Σ_d v_d² |bonds_d Λ|`. -/
theorem coerc_aniso_sameSign (Λ : Finset Site) {K : Fin 3 → ℝ} (hK : ∀ d, 0 ≤ K d)
    {v : Fin 3 → ℝ} (hv : ∀ d, 0 ≤ v d) :
    (∑ d, v d ^ 2 * ((bonds Λ).filter (fun b ↦ b.2 = d)).card) /
        Real.cosh (2 * ∑ d, K d) ^ 2 ≤ coerc_quad Λ K v := by
  refine le_trans ?_ (coerc_quad_ge_sum_field_sq Λ true hK v)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← coerc_sum_bonds_dir, ← coerc_sum_side_sum_star Λ true]
  exact Finset.sum_le_sum fun j _ ↦ coerc_gibbs_field_sq_ge Λ true hK hv j

/-- **SC-C3, signed directions, free regions.** For nonnegative couplings and every `v`,
`vᵀ Cov v ≥ sech⁴(2 Σ K) Σ_d v_d² |bonds_d Λ|`. -/
theorem coerc_aniso_signed (Λ : Finset Site) {K : Fin 3 → ℝ} (hK : ∀ d, 0 ≤ K d)
    (v : Fin 3 → ℝ) :
    (∑ d, v d ^ 2 * ((bonds Λ).filter (fun b ↦ b.2 = d)).card) /
        Real.cosh (2 * ∑ d, K d) ^ 4 ≤ coerc_quad Λ K v := by
  refine le_trans ?_ (coerc_quad_ge_sum_field_sq Λ true hK v)
  have hc : 0 < Real.cosh (2 * ∑ d, K d) := Real.cosh_pos _
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ coerc_side Λ true) ↦
    coerc_gibbs_field_sq_ge_signed Λ true hK v j
  rw [← Finset.sum_div, coerc_sum_side_sum_star Λ true, coerc_sum_bonds_dir] at hsum
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hsum (sq_nonneg _))
  rw [div_div, ← pow_add]

/-- **SC-C1, free regions.** For every finite region and `K ≥ 0`,
`Var(E) ≥ |bonds Λ| sech²(6K)`. -/
theorem coerc_var_ge_card (Λ : Finset Site) {K : ℝ} (hK : 0 ≤ K) :
    ((bonds Λ).card : ℝ) / Real.cosh (6 * K) ^ 2 ≤ coerc_var Λ K := by
  have h := coerc_aniso_sameSign Λ (K := fun _ ↦ K) (fun _ ↦ hK) (v := fun _ ↦ 1)
    (fun _ ↦ zero_le_one)
  rw [← coerc_var_eq_quad] at h
  have e1 : (∑ d : Fin 3, (1 : ℝ) ^ 2 * (((bonds Λ).filter (fun b ↦ b.2 = d)).card : ℝ)) =
      ((bonds Λ).card : ℝ) := by
    simp only [one_pow, one_mul]
    rw [← Nat.cast_sum]
    congr 1
    exact (Finset.card_eq_sum_card_fiberwise (f := fun b : Bond ↦ b.2) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have e2 : 2 * ∑ _d : Fin 3, K = 6 * K := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rwa [e1, e2] at h

/-- Convexity of `sinh` on `[0, ∞)`: `sinh(s y) ≤ s sinh y` for `0 ≤ s ≤ 1` and `y ≥ 0`. -/
theorem coerc_sinh_mul_le {s y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 ≤ y) :
    Real.sinh (s * y) ≤ s * Real.sinh y := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ s * Real.sinh y - Real.sinh (s * y))
      (s * Real.cosh x - Real.cosh (s * x) * s) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ s * y) s x := by
      simpa using (hasDerivAt_id x).const_mul s
    exact ((Real.hasDerivAt_sinh x).const_mul s).sub h1.sinh
  have hmono : MonotoneOn (fun y ↦ s * Real.sinh y - Real.sinh (s * y)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have hx0 : 0 ≤ x := le_of_lt hx
    have hc : Real.cosh (s * x) ≤ Real.cosh x := Real.cosh_le_cosh.2 (by
      rw [abs_mul, abs_of_nonneg hs0, abs_of_nonneg hx0]
      exact mul_le_of_le_one_left hx0 hs1)
    nlinarith
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
  simp only [Real.sinh_zero, mul_zero, sub_zero] at h
  linarith

/-- `h tanh(K h) ≥ 0` for `K ≥ 0`. -/
theorem coerc_mul_tanh_nonneg {K : ℝ} (hK : 0 ≤ K) (h : ℝ) : 0 ≤ h * Real.tanh (K * h) := by
  rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc]
  refine div_nonneg ?_ (Real.cosh_pos _).le
  rcases le_total 0 h with h0 | h0
  · exact mul_nonneg h0 (Real.sinh_nonneg_iff.2 (mul_nonneg hK h0))
  · exact mul_nonneg_of_nonpos_of_nonpos h0
      (Real.sinh_nonpos_iff.2 (mul_nonpos_of_nonneg_of_nonpos hK h0))

/-- The pointwise comparison behind SC-C4: for `K > 0` and `|h| ≤ 6`,
`h² sech²(K h) ≥ (12 / sinh 12K) · h tanh(K h)` (`x ↦ sinh x / x` is nondecreasing). -/
theorem coerc_pointwise_mean {K : ℝ} (hK : 0 < K) {h : ℝ} (hh : |h| ≤ 6) :
    12 / Real.sinh (12 * K) * (h * Real.tanh (K * h)) ≤ h ^ 2 / Real.cosh (K * h) ^ 2 := by
  wlog h0 : 0 ≤ h generalizing h
  · have h' := this (h := -h) (by rwa [abs_neg]) (by linarith)
    simpa [mul_neg, Real.tanh_neg, Real.cosh_neg] using h'
  have hh' : h ≤ 6 := (le_abs_self h).trans hh
  have hS : 0 < Real.sinh (12 * K) := Real.sinh_pos_iff.2 (by positivity)
  have hc : 0 < Real.cosh (K * h) := Real.cosh_pos _
  have key : Real.sinh (2 * (K * h)) ≤ h / 6 * Real.sinh (12 * K) := by
    have h1 := coerc_sinh_mul_le (s := h / 6) (y := 12 * K) (by positivity) (by linarith)
      (by positivity)
    have e : h / 6 * (12 * K) = 2 * (K * h) := by ring
    rwa [e] at h1
  rw [Real.sinh_two_mul] at key
  rw [Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, div_le_div_iff₀ hS (by positivity)]
  have e : 12 * (h * (Real.sinh (K * h) / Real.cosh (K * h))) * Real.cosh (K * h) ^ 2 =
      6 * h * (2 * Real.sinh (K * h) * Real.cosh (K * h)) := by
    field_simp
    ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 6 * h)]

/-- **SC-C4, free regions.** For `K > 0`, `Var(E) ≥ (12 / sinh 12K) ⟨E⟩`, and `⟨E⟩ ≥ 0`. -/
theorem coerc_var_ge_mean (Λ : Finset Site) {K : ℝ} (hK : 0 < K) :
    0 ≤ gibbs Λ (fun _ ↦ K) 0 (coerc_energy Λ) ∧
      12 / Real.sinh (12 * K) * gibbs Λ (fun _ ↦ K) 0 (coerc_energy Λ) ≤ coerc_var Λ K := by
  have hcv := coerc_lattice_condVar Λ (fun _ ↦ K) true (coerc_energy Λ)
    (fun j S ↦ coerc_field Λ true (fun _ ↦ 1) j S)
    (fun X hX T _ j _ ↦ coerc_field_union Λ true _ j (Finset.mem_powerset.1 hX))
    (fun S _ ↦ by
      rw [← coerc_wEnergy_one]
      exact coerc_wEnergy_eq_sum_side Λ true _ S)
  have hfc : ∀ j S, coerc_field Λ true (fun _ ↦ K) j S =
      K * coerc_field Λ true (fun _ ↦ 1) j S := fun j S ↦ coerc_field_const Λ true K j S
  simp only [hfc] at hcv
  have habs : ∀ j S, |coerc_field Λ true (fun _ ↦ 1) j S| ≤ 6 := fun j S ↦ by
    have h := coerc_abs_field_le Λ true (u := fun _ ↦ 1) (fun _ ↦ zero_le_one) j S
    have e : (2 : ℝ) * ∑ _d : Fin 3, (1 : ℝ) = 6 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rwa [e] at h
  refine ⟨?_, ?_⟩
  · rw [hcv.1]
    exact coerc_gibbs_nonneg Λ _ 0 fun S _ ↦ Finset.sum_nonneg fun j _ ↦
      coerc_mul_tanh_nonneg hK.le _
  · rw [hcv.1, ← coerc_gibbs_const_mul]
    refine le_trans (coerc_gibbs_mono Λ _ 0 fun S _ ↦ ?_) hcv.2
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ coerc_pointwise_mean hK (habs j S)

end Ising3D
