import Ising.Shared.ClosedForms.Onsager.ODEDefs
import Ising.Shared.ClosedForms.Onsager.Count

/-!
# Onsager-type closed forms: the counting lemma for one Euler operator

The count of `OnsagerCount.lean` restricted to the operator monomials `t^α δ_j^k ∂_z^γ` with
all exponents at most `N`: there are `(N + 1)^{n+1+m}` of them, while (with `S = (n + m) N`)
the series `B^{S+1} · t^α δ_j^k ∂_z^γ g` still lie in the window `W(d, L)` with
`d = N + d_A + S d_B` and `L = L_A + S (L_B + 1)` (`onsager_cnt_op_mem`), of dimension
`(d + 1)^n (2L + 1)^m ≤ N (N + 1)^{n+m}` for `N = C^{n+m}`. As `N (N + 1)^{n+m} <
(N + 1)^{n+1+m}`, a nonzero combination of the restricted monomials annihilates `g = A/B`.
-/

namespace Ising3D

/-- The numerical inequality behind the restricted count: there is `N` with
`(N + d_A + (n + m) N d_B + 1)^n (2 (L_A + (n + m) N (L_B + 1)) + 1)^m < (N + 1)^{n+1+m}`;
one can take `N = C^{n+m}` with `C = d_A + 2 L_A + 1 + (n + m) d_B + 2 (n + m)(L_B + 1)`. -/
theorem onsager_ode_cnt_numeric (n m dA LA dB LB : ℕ) : ∃ N : ℕ,
    (N + dA + (n + m) * N * dB + 1) ^ n * (2 * (LA + (n + m) * N * (LB + 1)) + 1) ^ m <
      (N + 1) ^ n * (N + 1) * (N + 1) ^ m := by
  obtain ⟨P, hP⟩ : ∃ P, P = (n + m) * dB := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (n + m) * (LB + 1) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = dA + 2 * LA + 1 + P + 2 * Q := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = C ^ (n + m) := ⟨_, rfl⟩
  refine ⟨N, ?_⟩
  have h1 : N + dA + (n + m) * N * dB + 1 ≤ C * (N + 1) := by
    have e1 : N + dA + (n + m) * N * dB + 1 = (1 + P) * N + (dA + 1) := by
      rw [hP]
      ring
    have e2 : C * (N + 1) = C * N + C := by ring
    rw [e1, e2]
    exact Nat.add_le_add (Nat.mul_le_mul_right N (by omega)) (by omega)
  have h2 : 2 * (LA + (n + m) * N * (LB + 1)) + 1 ≤ C * (N + 1) := by
    have e1 : 2 * (LA + (n + m) * N * (LB + 1)) + 1 = (2 * Q) * N + (2 * LA + 1) := by
      rw [hQ]
      ring
    have e2 : C * (N + 1) = C * N + C := by ring
    rw [e1, e2]
    exact Nat.add_le_add (Nat.mul_le_mul_right N (by omega)) (by omega)
  have hpos : 0 < (N + 1) ^ (n + m) := pow_pos (Nat.succ_pos N) _
  calc (N + dA + (n + m) * N * dB + 1) ^ n * (2 * (LA + (n + m) * N * (LB + 1)) + 1) ^ m
      ≤ (C * (N + 1)) ^ n * (C * (N + 1)) ^ m :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h1 n) (Nat.pow_le_pow_left h2 m)
    _ = C ^ (n + m) * (N + 1) ^ (n + m) := by
        rw [mul_pow, mul_pow, pow_add, pow_add]
        ring
    _ = N * (N + 1) ^ (n + m) := by rw [hN]
    _ < (N + 1) * (N + 1) ^ (n + m) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self N) hpos
    _ = (N + 1) ^ n * (N + 1) * (N + 1) ^ m := by ring

/-- The restricted count for a fixed box size `N`: if `B g = A` with `B` a unit,
`A ∈ W(d_A, L_A)`, `B ∈ W(d_B, L_B)`, and the window of `B^{S+1} · t^α δ_j^k ∂_z^γ g` has fewer
coefficients `(d + 1)^n (2L + 1)^m` than there are restricted operator monomials with entries at
most `N`, then a nonzero combination of them annihilates `g`. -/
theorem onsager_ode_cnt_exists_of_lt {n m : ℕ} (j : Fin n) {g A B : onsager_Ser n m}
    {dA LA dB LB : ℕ} (hBA : B * g = A) (hA : A ∈ onsager_cnt_win dA LA)
    (hB : B ∈ onsager_cnt_win dB LB) (hBu : IsUnit B) (N : ℕ)
    (hlt : (N + dA + (n + m) * N * dB + 1) ^ n * (2 * (LA + (n + m) * N * (LB + 1)) + 1) ^ m <
      (N + 1) ^ n * (N + 1) * (N + 1) ^ m) :
    ∃ c : ((Fin n →₀ ℕ) × ℕ) × (Fin m →₀ ℕ) →₀ ℂ, c ≠ 0 ∧ onsager_ode_opApply j c g = 0 := by
  classical
  let ι : ((Fin n → Fin (N + 1)) × Fin (N + 1)) × (Fin m → Fin (N + 1)) →
      ((Fin n →₀ ℕ) × ℕ) × (Fin m →₀ ℕ) :=
    fun p ↦ ((onsager_cnt_ofFin p.1.1, (p.1.2 : ℕ)), onsager_cnt_ofFin p.2)
  have hι : Function.Injective ι := by
    rintro ⟨⟨u₁, u₂⟩, u₃⟩ ⟨⟨v₁, v₂⟩, v₃⟩ h
    simp only [ι, Prod.mk.injEq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    rw [onsager_cnt_ofFin_injective h₁, Fin.ext h₂, onsager_cnt_ofFin_injective h₃]
  let v : ((Fin n → Fin (N + 1)) × Fin (N + 1)) × (Fin m → Fin (N + 1)) →
      onsager_Ser n m := fun p ↦ onsager_op (ι p).1.1 (Finsupp.single j (ι p).1.2) (ι p).2 g
  let Φ := onsager_cnt_restrict (N + dA + (n + m) * N * dB) (LA + (n + m) * N * (LB + 1)) ∘ₗ
    LinearMap.mulLeft ℂ (B ^ ((n + m) * N + 1)) ∘ₗ Fintype.linearCombination ℂ v
  have hdim : Module.finrank ℂ ((Fin n → Fin (N + dA + (n + m) * N * dB + 1)) ×
      (Fin m → Fin (2 * (LA + (n + m) * N * (LB + 1)) + 1)) → ℂ) <
      Module.finrank ℂ (((Fin n → Fin (N + 1)) × Fin (N + 1)) ×
        (Fin m → Fin (N + 1)) → ℂ) := by
    simpa [Module.finrank_fintype_fun_eq_card] using hlt
  obtain ⟨c, hc, hc0⟩ :=
    (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hdim)
  have hk : ∀ p : ((Fin n → Fin (N + 1)) × Fin (N + 1)) × (Fin m → Fin (N + 1)),
      ∀ i, (Finsupp.single j ((p.1.2 : Fin (N + 1)) : ℕ)) i ≤ N := by
    intro p i
    rw [Finsupp.single_apply]
    split_ifs
    · exact Fin.is_le _
    · exact Nat.zero_le _
  have hmem : B ^ ((n + m) * N + 1) * Fintype.linearCombination ℂ v c ∈
      onsager_cnt_win (N + dA + (n + m) * N * dB) (LA + (n + m) * N * (LB + 1)) := by
    rw [Fintype.linearCombination_apply, Finset.mul_sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ (onsager_cnt_op_mem hBA hA hB (onsager_cnt_ofFin_le _)
      (hk p) (onsager_cnt_ofFin_le _))
  have hzero : B ^ ((n + m) * N + 1) * Fintype.linearCombination ℂ v c = 0 :=
    onsager_cnt_eq_zero_of_restrict hmem (LinearMap.mem_ker.1 hc)
  have hS : Fintype.linearCombination ℂ v c = 0 := (hBu.pow _).mul_right_eq_zero.1 hzero
  refine ⟨Finsupp.mapDomain ι (Finsupp.equivFunOnFinite.symm c), ?_, ?_⟩
  · intro h0
    apply hc0
    have h1 := Finsupp.mapDomain_injective hι (h0.trans Finsupp.mapDomain_zero.symm)
    funext p
    simpa using DFunLike.congr_fun h1 p
  · have e1 : onsager_ode_opApply j (Finsupp.mapDomain ι (Finsupp.equivFunOnFinite.symm c)) g =
        (Finsupp.equivFunOnFinite.symm c).sum fun p r ↦ r • v p :=
      Finsupp.sum_mapDomain_index_inj hι
    have e2 : ((Finsupp.equivFunOnFinite.symm c).sum fun p r ↦ r • v p) =
        ∑ p, (Finsupp.equivFunOnFinite.symm c) p • v p :=
      Finsupp.sum_fintype _ _ fun _ ↦ zero_smul ℂ _
    rw [e1, e2]
    rw [Fintype.linearCombination_apply] at hS
    simpa using hS

/-- **Counting lemma for one Euler operator.** A rational series `A/B` with `B(0, z) = 1` is
annihilated by a nonzero finite combination of operator monomials `t^α δ_j^k ∂_z^γ`, for any
fixed coupling index `j`. -/
theorem onsager_ode_count_exists {n m : ℕ} (j : Fin n) {g : onsager_Ser n m}
    (hg : onsager_IsRat g) :
    ∃ c : ((Fin n →₀ ℕ) × ℕ) × (Fin m →₀ ℕ) →₀ ℂ, c ≠ 0 ∧ onsager_ode_opApply j c g = 0 := by
  obtain ⟨A, B, hB1, hBA⟩ := hg
  obtain ⟨dA, LA, hA⟩ := onsager_cnt_poly_mem A
  obtain ⟨dB, LB, hB⟩ := onsager_cnt_poly_mem B
  have hBc : MvPowerSeries.constantCoeff (B : onsager_Ser n m) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, hB1]
  have hBu : IsUnit (B : onsager_Ser n m) :=
    MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hBc]; exact isUnit_one)
  obtain ⟨N, hN⟩ := onsager_ode_cnt_numeric n m dA LA dB LB
  exact onsager_ode_cnt_exists_of_lt j hBA hA hB hBu N hN

end Ising3D
