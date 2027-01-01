import Ising.Shared.ClosedForms.Onsager.CountStep

/-!
# Onsager-type closed forms: the counting lemma

Let `g = A/B` with `A, B` polynomials in `n ≥ 1` couplings with Laurent-polynomial coefficients
in `m` angles and `B(0, z) = 1`. The operator monomials `t^α δ^a ∂_z^γ` with all exponents at
most `N` number `(N + 1)^{2n+m}`, while their values on `g` lie in a space of rational series
`Q z^{-S} B̃^{-J}` whose numerators `Q` have degree `O(N)` in the `n + m` variables, of
dimension `O(N^{n+m})`. For `N` large a nonzero combination of the operator monomials therefore
annihilates `g` (an elementary form of Lipshitz's dimension count).

Concretely (see `OnsagerCountStep.lean`), with `S = (n + m) N`, the series
`B^{S+1} · t^α δ^a ∂_z^γ g` lie in the window `W(d, L)` of series supported on `t^e z^b` with
`e_i ≤ d = N + d_A + S d_B` and `|b_j| ≤ L = L_A + S (L_B + 1)`; restricting to these
`(d + 1)^n (2L + 1)^m` coefficients is injective on `W(d, L)`, and `B` is a unit. Taking
`N = C^{n+m}` with `C = d_A + 2 L_A + 1 + (n + m) d_B + 2 (n + m)(L_B + 1)` gives
`(d + 1)^n (2L + 1)^m ≤ N (N + 1)^{n+m} < (N + 1)^{2n+m}`, so the linear map from the
coefficient vectors on the box to the window coefficients has a nonzero kernel element.
-/

namespace Ising3D

/-- The numerical inequality behind the count: for `n ≥ 1` there is `N` with
`(N + d_A + (n + m) N d_B + 1)^n (2 (L_A + (n + m) N (L_B + 1)) + 1)^m < (N + 1)^{2n+m}`;
one can take `N = C^{n+m}` with `C = d_A + 2 L_A + 1 + (n + m) d_B + 2 (n + m)(L_B + 1)`. -/
theorem onsager_cnt_numeric {n m : ℕ} (hn : 0 < n) (dA LA dB LB : ℕ) : ∃ N : ℕ,
    (N + dA + (n + m) * N * dB + 1) ^ n * (2 * (LA + (n + m) * N * (LB + 1)) + 1) ^ m <
      (N + 1) ^ n * (N + 1) ^ n * (N + 1) ^ m := by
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
    _ = (N + 1) ^ (n + m + 1) := by ring
    _ ≤ (N + 1) ^ (n + n + m) := Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
    _ = (N + 1) ^ n * (N + 1) ^ n * (N + 1) ^ m := by ring

/-- The count for a fixed box size `N`: if `B g = A` with `B` a unit, `A ∈ W(d_A, L_A)`,
`B ∈ W(d_B, L_B)`, and the window `W(d, L)` of `B^{S+1} · t^α δ^a ∂_z^γ g` has fewer
coefficients `(d + 1)^n (2L + 1)^m` than there are operator monomials with entries at most `N`,
then a nonzero combination of operator monomials annihilates `g`. -/
theorem onsager_cnt_exists_of_lt {n m : ℕ} {g A B : onsager_Ser n m} {dA LA dB LB : ℕ}
    (hBA : B * g = A) (hA : A ∈ onsager_cnt_win dA LA) (hB : B ∈ onsager_cnt_win dB LB)
    (hBu : IsUnit B) (N : ℕ)
    (hlt : (N + dA + (n + m) * N * dB + 1) ^ n * (2 * (LA + (n + m) * N * (LB + 1)) + 1) ^ m <
      (N + 1) ^ n * (N + 1) ^ n * (N + 1) ^ m) :
    ∃ c : ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) × (Fin m →₀ ℕ) →₀ ℂ, c ≠ 0 ∧
      onsager_opApply c g = 0 := by
  classical
  let ι : ((Fin n → Fin (N + 1)) × (Fin n → Fin (N + 1))) × (Fin m → Fin (N + 1)) →
      ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) × (Fin m →₀ ℕ) :=
    fun p ↦ ((onsager_cnt_ofFin p.1.1, onsager_cnt_ofFin p.1.2), onsager_cnt_ofFin p.2)
  have hι : Function.Injective ι := by
    rintro ⟨⟨u₁, u₂⟩, u₃⟩ ⟨⟨v₁, v₂⟩, v₃⟩ h
    simp only [ι, Prod.mk.injEq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    rw [onsager_cnt_ofFin_injective h₁, onsager_cnt_ofFin_injective h₂,
      onsager_cnt_ofFin_injective h₃]
  let v : ((Fin n → Fin (N + 1)) × (Fin n → Fin (N + 1))) × (Fin m → Fin (N + 1)) →
      onsager_Ser n m := fun p ↦ onsager_op (ι p).1.1 (ι p).1.2 (ι p).2 g
  let Φ := onsager_cnt_restrict (N + dA + (n + m) * N * dB) (LA + (n + m) * N * (LB + 1)) ∘ₗ
    LinearMap.mulLeft ℂ (B ^ ((n + m) * N + 1)) ∘ₗ Fintype.linearCombination ℂ v
  have hdim : Module.finrank ℂ ((Fin n → Fin (N + dA + (n + m) * N * dB + 1)) ×
      (Fin m → Fin (2 * (LA + (n + m) * N * (LB + 1)) + 1)) → ℂ) <
      Module.finrank ℂ (((Fin n → Fin (N + 1)) × (Fin n → Fin (N + 1))) ×
        (Fin m → Fin (N + 1)) → ℂ) := by
    simpa [Module.finrank_fintype_fun_eq_card] using hlt
  obtain ⟨c, hc, hc0⟩ :=
    (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) hdim)
  have hmem : B ^ ((n + m) * N + 1) * Fintype.linearCombination ℂ v c ∈
      onsager_cnt_win (N + dA + (n + m) * N * dB) (LA + (n + m) * N * (LB + 1)) := by
    rw [Fintype.linearCombination_apply, Finset.mul_sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ (onsager_cnt_op_mem hBA hA hB (onsager_cnt_ofFin_le _)
      (onsager_cnt_ofFin_le _) (onsager_cnt_ofFin_le _))
  have hzero : B ^ ((n + m) * N + 1) * Fintype.linearCombination ℂ v c = 0 :=
    onsager_cnt_eq_zero_of_restrict hmem (LinearMap.mem_ker.1 hc)
  have hS : Fintype.linearCombination ℂ v c = 0 := (hBu.pow _).mul_right_eq_zero.1 hzero
  refine ⟨Finsupp.mapDomain ι (Finsupp.equivFunOnFinite.symm c), ?_, ?_⟩
  · intro h0
    apply hc0
    have h1 := Finsupp.mapDomain_injective hι (h0.trans Finsupp.mapDomain_zero.symm)
    funext p
    simpa using DFunLike.congr_fun h1 p
  · have e1 : onsager_opApply (Finsupp.mapDomain ι (Finsupp.equivFunOnFinite.symm c)) g =
        (Finsupp.equivFunOnFinite.symm c).sum fun p r ↦ r • v p :=
      Finsupp.sum_mapDomain_index_inj hι
    have e2 : ((Finsupp.equivFunOnFinite.symm c).sum fun p r ↦ r • v p) =
        ∑ p, (Finsupp.equivFunOnFinite.symm c) p • v p :=
      Finsupp.sum_fintype _ _ fun _ ↦ zero_smul ℂ _
    rw [e1, e2]
    rw [Fintype.linearCombination_apply] at hS
    simpa using hS

/-- **Counting lemma.** A rational series `A/B` with `B(0, z) = 1` in `n ≥ 1` couplings is
annihilated by a nonzero finite combination of operator monomials `t^α δ^a ∂_z^γ`. -/
theorem onsager_count_exists {n m : ℕ} (hn : 0 < n) {g : onsager_Ser n m}
    (hg : onsager_IsRat g) :
    ∃ c : ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) × (Fin m →₀ ℕ) →₀ ℂ, c ≠ 0 ∧
      onsager_opApply c g = 0 := by
  obtain ⟨A, B, hB1, hBA⟩ := hg
  obtain ⟨dA, LA, hA⟩ := onsager_cnt_poly_mem A
  obtain ⟨dB, LB, hB⟩ := onsager_cnt_poly_mem B
  have hBc : MvPowerSeries.constantCoeff (B : onsager_Ser n m) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, hB1]
  have hBu : IsUnit (B : onsager_Ser n m) :=
    MvPowerSeries.isUnit_iff_constantCoeff.2 (by rw [hBc]; exact isUnit_one)
  obtain ⟨N, hN⟩ := onsager_cnt_numeric (m := m) hn dA LA dB LB
  exact onsager_cnt_exists_of_lt hBA hA hB hBu N hN

end Ising3D
