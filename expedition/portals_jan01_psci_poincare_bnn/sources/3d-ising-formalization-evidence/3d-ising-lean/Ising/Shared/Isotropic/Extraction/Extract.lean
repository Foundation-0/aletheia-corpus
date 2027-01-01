import Ising.Shared.Isotropic.Extraction.Weight
import Ising.Shared.Isotropic.Extraction.Point

/-!
# `lem:extract` in the coordinate `x`: weights and integrality of the cleared jets

The manuscript's proof of Lemma `lem:extract` compares the normalised Taylor expansions of `ψ`
(multiplicative increment `x ↦ x(1 + v)`) and of `Θ` at `q = q₀(x)`:
`R(v) = ψ(x(1+v))/ψ(x) = Σ_j B_j v^j`, the increment `T(v) = q₀(x(1+v))/q₀(x) - 1` of
`q₀ = x ψ⁸`, and `C(t) = Θ(q(1+t))/Θ(q) = Σ_j C_j t^j`, with `C(T(v)) R(v) = 1`.

* `combI2_rescale_subst`: rescaling `t = x v` commutes with substitution;
* `combI2_actual_spec`: `C(T(v)) R(v) = 1` and `T = (1 + v) R⁸ - 1` for the actual objects, from
  the library's normalised chain rule `modTwoJets_chain` and `q₀ Θ(q₀)⁸ = x`;
* `combI2_extract_C_aux`: `C_j = P_j(B_1, …, B_j)` (uniqueness `combI2_Cg_unique` and naturality);
* `combI2_U_lucas`, `combI2_C_lucas`: the Lucas relations between `C_j` and `u_{n,r}`;
* `combI2_extract_theta_aux`: `u_{n,r} = P(B)` with `P ∈ F₂[B_1, …, B_{d-1}]` of weight
  `≤ 8(d - 1)/7`;
* `combI2_In_R_of_C`: if the coefficients `C_k` (`k < N`) lie in a subring, so do `B_k`
  (inverse triangular recursion); hence `B_j` is integral over `F₂[x]`
  (`combI2_extract_integral_aux`) and `K_d = F₂(x)(A_0, …, A_{d-1})` (`combI2_extract_field_aux`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "𝔸" => Polynomial (ZMod 2)
local notation "𝕄" => MvPolynomial ℕ (ZMod 2)

/-! ## Recovering `B` from `C` -/

section Recover

variable {K : Type*} [CommRing K]

/-- The coefficient of index `j ≥ 1` of `R` is `b_j`. -/
theorem combI2_coeff_R (b : ℕ → K) (m : ℕ) : coeff (m + 1) (combI2_R b) = b (m + 1) := by
  rw [combI2_R, map_add, coeff_one, coeff_succ_X_mul, combI2_Rt, coeff_mk]
  simp

/-- Truncated membership of `F(T)` from that of `F` and `Q`. -/
theorem combI2_In_subst {S : Subring K} (b : ℕ → K) {N : ℕ} {F : PowerSeries K}
    (hF : combI2_In S N F) (hQ : combI2_In S N (combI2_Q b)) :
    combI2_In S N (F.subst (combI2_T b)) := by
  intro i hi
  rw [combI2_coeff_subst_T]
  refine sum_mem fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  exact mul_mem (hF k (by omega)) (combI2_In_pow hQ k _ (by omega))

/-- **Inverse triangular recursion**: if `F(T) R = 1` and the coefficients of `F` below `N` lie
in a subring `S`, then so do those of `R`, i.e. `b_1, …, b_{N-1}`. -/
theorem combI2_In_R_of_C {S : Subring K} (b : ℕ → K) {F : PowerSeries K}
    (h : F.subst (combI2_T b) * combI2_R b = 1) {N : ℕ} (hF : combI2_In S N F) :
    combI2_In S N (combI2_R b) := by
  have h1 : constantCoeff (F.subst (combI2_T b)) = 1 := by
    have h2 := congrArg constantCoeff h
    rw [map_mul, combI2_R_constantCoeff, mul_one, map_one] at h2
    exact h2
  suffices H : ∀ M ≤ N, combI2_In S M (combI2_R b) from H N le_rfl
  intro M
  induction M with
  | zero => intro _ i hi; omega
  | succ M ih =>
    intro hM
    have hR := ih (by omega)
    have hRt : combI2_In S (M - 1) (combI2_Rt b) := by
      intro i hi
      have := hR (i + 1) (by omega)
      rwa [combI2_coeff_R, ← coeff_mk i (fun m ↦ b (m + 1))] at this
    have hQ : combI2_In S (M + 1) (combI2_Q b) := by
      rw [combI2_Q, mul_assoc]
      exact combI2_In_add (combI2_In_one _) (combI2_In_mono (by omega)
        (combI2_In_X_pow_mul 7 (combI2_In_mul (combI2_In_add (combI2_In_one _) (combI2_In_X _))
          (combI2_In_pow hRt 8))))
    exact combI2_In_of_mul_eq_one h1 (combI2_In_subst b (combI2_In_mono hM hF) hQ) h

end Recover

/-- Evaluation of a polynomial supported on `s` lies in any subring containing the values on `s`. -/
theorem combI2_aeval_mem {S : Subring Ω} {s : Set ℕ} {p : 𝕄}
    (hp : p ∈ MvPolynomial.supported (ZMod 2) s) (B : ℕ → Ω) (hB : ∀ i ∈ s, B i ∈ S) :
    MvPolynomial.aeval B p ∈ S := by
  rw [MvPolynomial.supported_eq_adjoin_X] at hp
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [MvPolynomial.aeval_X]
    exact hB i hi
  | algebraMap r =>
    rw [AlgHom.commutes, ← ZMod.natCast_zmod_val r, map_natCast]
    exact natCast_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-! ## The actual series in the coordinate `x` -/

/-- Rescaling commutes with substitution: `F(σ)(a t) = F(σ(a t))`. -/
theorem combI2_rescale_subst {K : Type*} [CommRing K] (a : K) (F σ : PowerSeries K)
    (hσ : constantCoeff σ = 0) : rescale a (F.subst σ) = F.subst (rescale a σ) := by
  have hσ' : constantCoeff (rescale a σ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply, hσ,
      mul_zero]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_rescale, modTwo_coeff_subst _ _ hσ, modTwo_coeff_subst _ _ hσ', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← map_pow, coeff_rescale]
  ring

/-- `W = Θ(q₀)` has constant coefficient `1`. -/
theorem combI2_W_constantCoeff : constantCoeff (modTwoComp thetaTowerJacobi combI2_q0) = 1 := by
  rw [modTwoGauge_comp_constantCoeff _ _ combI2_q0_spec_aux.1, thetaTowerField_jacobi_constantCoeff]

/-- `ψ W = 1`. -/
theorem combI2_psi_mul : combI2_psi * modTwoComp thetaTowerJacobi combI2_q0 = 1 := by
  rw [combI2_psi, mul_comm]
  exact PowerSeries.mul_inv_cancel _ (by rw [combI2_W_constantCoeff]; exact one_ne_zero)

/-- `ψ(0) = 1`. -/
theorem combI2_psi_constantCoeff : constantCoeff combI2_psi = 1 := by
  have h := congrArg constantCoeff combI2_psi_mul
  rwa [map_mul, combI2_W_constantCoeff, mul_one, map_one] at h

/-- The normalised Taylor series of `1` is `1`. -/
theorem combI2_normTaylor_one : modTwoNormTaylor 1 = 1 := by
  rw [← modTwoJetsNorm_coe, map_one, modTwoJetsNorm, map_one, inv_one, map_one, mul_one]

/-- `B_0 = 1`. -/
theorem combI2_B_zero : combI2_B 0 = 1 := by
  have h : ((1 : (ZMod 2)⟦X⟧) : Ω) ≠ 0 := by rw [map_one]; exact one_ne_zero
  have hψ : combI2_psi ≠ 0 := fun h0 ↦ by
    have := combI2_psi_constantCoeff
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have h1 := modTwoJets_normTaylor_constantCoeff hψ
  rw [← coeff_zero_eq_constantCoeff_apply, modTwoNormTaylor, coeff_mk] at h1
  rw [combI2_B, pow_zero, one_mul, h1]

/-- `R(v) = ψ(x(1+v))/ψ(x)`: the normalised Taylor series of `ψ` rescaled by `x` is
`1 + Σ_{j ≥ 1} B_j v^j`. -/
theorem combI2_rescale_psi :
    rescale combI2_x (modTwoNormTaylor combI2_psi) = combI2_R combI2_B := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_rescale]
  rcases n with _ | m
  · rw [pow_zero, one_mul, combI2_R, map_add, coeff_one, coeff_zero_X_mul, add_zero,
      modTwoNormTaylor, coeff_mk]
    simp only [↓reduceIte]
    have := combI2_B_zero
    rwa [combI2_B, pow_zero, one_mul] at this
  · rw [combI2_coeff_R, combI2_B, modTwoNormTaylor, coeff_mk]

/-- **The identities of the proof of `lem:extract`** for the actual objects: `C(T(v)) R(v) = 1`
with `C = Σ_j C_j t^j` the Lucas coefficients and `R = Σ_j B_j v^j`, where `T = v Q(v)` is
`(1 + v) R(v)⁸ - 1`. -/
theorem combI2_actual_spec :
    (PowerSeries.mk (modTwoJetsC thetaTowerJacobi combI2_q0)).subst (combI2_T combI2_B) *
        combI2_R combI2_B = 1 ∧
      combI2_T combI2_B = (1 + X) * combI2_R combI2_B ^ 8 - 1 := by
  obtain ⟨hq0, hΔ, hq0ne⟩ := combI2_q0_spec_aux
  have hchar := modTwo_laurent_charP
  have h2 : (2 : Ω) = 0 := CharTwo.two_eq_zero
  set W := modTwoComp thetaTowerJacobi combI2_q0 with hWdef
  have hW0 : constantCoeff W ≠ 0 := by rw [combI2_W_constantCoeff]; exact one_ne_zero
  have hψ0 : constantCoeff combI2_psi ≠ 0 := by rw [combI2_psi_constantCoeff]; exact one_ne_zero
  have hWne : W ≠ 0 := fun h ↦ hW0 (by rw [h, map_zero])
  -- chain rule
  have hchain := modTwoJets_chain thetaTowerJacobi combI2_q0 hq0 hq0ne
  rw [← hWdef] at hchain
  -- `ν(ψ) ν(W) = 1`
  have hψW : modTwoNormTaylor combI2_psi * modTwoNormTaylor W = 1 := by
    rw [← modTwo_normTaylor_mul _ _ hψ0 hW0, combI2_psi_mul, combI2_normTaylor_one]
  -- `q₀ W⁸ = x`
  have hrel : combI2_q0 * W ^ 8 = X := by
    have h := hΔ
    rw [combI2_Delta, modTwoComp, ← modTwoSubstHom_apply _ hq0, map_mul, map_pow,
      modTwoSubstHom_X, modTwoSubstHom_apply] at h
    exact h
  have hnu : modTwoNormTaylor combI2_q0 * modTwoNormTaylor W ^ 8 =
      1 + C (HahnSeries.single (1 : ℤ) (1 : ZMod 2))⁻¹ * X := by
    have h1 := congrArg (fun f ↦ modTwoJetsNorm (HahnSeries.ofPowerSeries ℤ (ZMod 2) f)) hrel
    simp only [map_mul, map_pow, HahnSeries.ofPowerSeries_X, modTwoJetsNorm_mul,
      modTwoJetsNorm_pow, modTwoJetsNorm_coe, modTwoJetsNorm_X] at h1
    exact h1
  -- rescale by `x`
  set ρ := rescale combI2_x with hρ
  have hσ0 : constantCoeff (modTwoNormTaylor combI2_q0 - 1) = 0 := by
    rw [map_sub, modTwoJets_normTaylor_constantCoeff hq0ne, map_one, sub_self]
  have hR : ρ (modTwoNormTaylor combI2_psi) = combI2_R combI2_B := combI2_rescale_psi
  have hRW : ρ (modTwoNormTaylor W) * combI2_R combI2_B = 1 := by
    rw [← hR, ← map_mul, mul_comm, hψW, map_one]
  have hnu' : ρ (modTwoNormTaylor combI2_q0) * ρ (modTwoNormTaylor W) ^ 8 = 1 + X := by
    rw [← map_pow, ← map_mul, hnu]
    refine PowerSeries.ext fun n ↦ ?_
    rw [coeff_rescale, map_add, map_add, coeff_one, coeff_C_mul, coeff_X]
    rcases n with _ | _ | n
    · simp
    · simp only [pow_one, one_ne_zero, ↓reduceIte, zero_add, mul_one]
      rw [combI2_x_eq, mul_inv_cancel₀ (HahnSeries.single_ne_zero one_ne_zero)]
    · simp
  have hq : ρ (modTwoNormTaylor combI2_q0) = (1 + X) * combI2_R combI2_B ^ 8 := by
    calc ρ (modTwoNormTaylor combI2_q0)
        = ρ (modTwoNormTaylor combI2_q0) * (ρ (modTwoNormTaylor W) * combI2_R combI2_B) ^ 8 := by
          rw [hRW, one_pow, mul_one]
      _ = (ρ (modTwoNormTaylor combI2_q0) * ρ (modTwoNormTaylor W) ^ 8) *
            combI2_R combI2_B ^ 8 := by ring
      _ = (1 + X) * combI2_R combI2_B ^ 8 := by rw [hnu']
  have hT : combI2_T combI2_B = (1 + X) * combI2_R combI2_B ^ 8 - 1 := combI2_T_eq _ h2
  refine ⟨?_, hT⟩
  have hsub : ρ (modTwoNormTaylor W) =
      (PowerSeries.mk (modTwoJetsC thetaTowerJacobi combI2_q0)).subst (combI2_T combI2_B) := by
    rw [hchain, hρ, combI2_rescale_subst _ _ _ hσ0, map_sub, map_one, ← hρ, hq, hT]
  rw [← hsub, hRW]

/-- **`C_j = P_j(B_1, …, B_j)`**. -/
theorem combI2_extract_C_aux (j : ℕ) :
    modTwoJetsC thetaTowerJacobi combI2_q0 j = MvPolynomial.aeval combI2_B (combI2_P j) := by
  have h := combI2_Cg_unique combI2_B combI2_actual_spec.1 j
  rw [coeff_mk] at h
  rw [h, combI2_Cg_eq_aeval]

/-! ## Lucas relations -/

/-- `C_j = Σ_r binom((r² - 1)/8, j) u_{n,r}` for `j < 2ⁿ`, at any point `g`. -/
theorem combI2_C_lucas (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (n j : ℕ) (hj : j < 2 ^ n) :
    modTwoJetsC thetaTowerJacobi g j =
      ∑ r ∈ thetaTowerOdd n, ((r ^ 2 - 1) / 8).choose j • thetaTowerU g n (r : ℤ) := by
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom g hg
  rw [modTwoJetsC, thetaTower_lucas n j hj, ← hφ, ← hφ, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Nat.cast_smul_eq_nsmul, map_nsmul, thetaTowerU, ← hφ, ← hφ, smul_div_assoc]

/-- `u_{l,r} = Σ_{j < 2^l} binom(j, ((r² - 1)/8) mod 2^l) C_j` (Lucas inversion), at any point. -/
theorem combI2_U_lucas (g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (l r : ℕ)
    (hr : r ∈ thetaTowerOdd l) :
    thetaTowerU g l (r : ℤ) = ∑ j ∈ Finset.range (2 ^ l),
      j.choose (((r ^ 2 - 1) / 8) % 2 ^ l) • modTwoJetsC thetaTowerJacobi g j := by
  obtain ⟨φ, hφ⟩ := thetaTowerField_exists_hom g hg
  rw [thetaTowerU, thetaTower_lucas_inv l r hr, ← hφ, ← hφ, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_smul_eq_nsmul, map_nsmul, modTwoJetsC, ← hφ, ← hφ, smul_div_assoc]

/-- Natural multiples keep the weight. -/
theorem combI2_Wt_nsmul {c : ℕ} {p : 𝕄} (k : ℕ) (hp : combI2_Wt c p) : combI2_Wt c (k • p) := by
  induction k with
  | zero => rw [zero_smul]; exact combI2_Wt_zero c
  | succ k ih => rw [succ_nsmul]; exact combI2_Wt_add ih hp

/-- **`lem:extract`, weight clause**: `u_{n,r} = P(B)` with `P ∈ F₂[B_1, …, B_{d-1}]` and
`7 wt(P) ≤ 8(d - 1)`, `d = 2ⁿ`. -/
theorem combI2_extract_theta_aux (n r : ℕ) (hr : r ∈ thetaTowerOdd n) :
    ∃ P : 𝕄, P ∈ MvPolynomial.supported (ZMod 2) (Set.Ico 1 (2 ^ n)) ∧
      7 * P.weightedTotalDegree (fun i : ℕ ↦ i) ≤ 8 * (2 ^ n - 1) ∧
      thetaTowerU combI2_q0 n (r : ℤ) = MvPolynomial.aeval combI2_B P := by
  refine ⟨∑ j ∈ Finset.range (2 ^ n), j.choose (((r ^ 2 - 1) / 8) % 2 ^ n) • combI2_P j,
    ?_, combI2_wdeg_le (combI2_Wt_sum _ fun j hj ↦ combI2_Wt_nsmul _ ?_), ?_⟩
  · refine sum_mem fun j hj ↦ nsmul_mem ?_ _
    have hj' := Finset.mem_range.mp hj
    exact MvPolynomial.supported_mono (Set.Ico_subset_Ico_right (by omega))
      (combI2_P_supported j)
  · have hj' := Finset.mem_range.mp hj
    exact combI2_Wt_mono (by omega) (combI2_P_Wt j)
  · rw [combI2_U_lucas _ combI2_q0_spec_aux.1 n r hr, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_nsmul, combI2_extract_C_aux]

/-! ## Integrality and the field `K_d` -/

/-- **`lem:extract`, integrality clause**: every `B_j` is integral over `F₂[x]`. -/
theorem combI2_extract_integral_aux (j : ℕ) : IsIntegral 𝔸 (combI2_B j) := by
  rcases j with _ | m
  · rw [combI2_B_zero]
    exact isIntegral_one
  · set S := (integralClosure 𝔸 Ω).toSubring
    have hC : combI2_In S (m + 2) (PowerSeries.mk (modTwoJetsC thetaTowerJacobi combI2_q0)) := by
      intro k _
      rw [coeff_mk, combI2_C_lucas _ combI2_q0_spec_aux.1 k k (Nat.lt_two_pow_self)]
      refine sum_mem fun r hr ↦ nsmul_mem ?_ _
      have hr' : Odd (r : ℤ) := by
        have := ((thetaTowerField_mem_odd k r).mp hr).2
        exact_mod_cast this
      exact (combI2_U_int k hr').1
    have h := combI2_In_R_of_C combI2_B combI2_actual_spec.1 hC (m + 1) (by omega)
    rw [combI2_coeff_R] at h
    exact h

/-- `B_j ∈ K_d` for `j < d = 2ⁿ`. -/
theorem combI2_B_mem (n j : ℕ) (hj : j < 2 ^ n) : combI2_B j ∈ thetaTowerField combI2_q0 n := by
  rcases j with _ | m
  · rw [combI2_B_zero]
    exact one_mem _
  · set S := (thetaTowerField combI2_q0 n).toSubalgebra.toSubring
    have hC : combI2_In S (2 ^ n) (PowerSeries.mk (modTwoJetsC thetaTowerJacobi combI2_q0)) := by
      intro k hk
      rw [coeff_mk, combI2_C_lucas _ combI2_q0_spec_aux.1 n k hk]
      refine sum_mem fun r hr ↦ nsmul_mem ?_ _
      have hu : thetaTowerU combI2_q0 n (r : ℤ) ∈ thetaTowerField combI2_q0 n :=
        IntermediateField.subset_adjoin _ _ ⟨n, le_rfl, r, hr, rfl⟩
      exact hu
    have h := combI2_In_R_of_C combI2_B combI2_actual_spec.1 hC (m + 1) hj
    rw [combI2_coeff_R] at h
    exact h

/-- **`eq:extract`**: `K_d = F₂(x)(A_0, …, A_{d-1})`, `A_j = D^{[j]} ψ / ψ`, `d = 2ⁿ`. -/
theorem combI2_extract_field_aux (n : ℕ) :
    thetaTowerField combI2_q0 n =
      IntermediateField.adjoin 𝔽 (modTwoJet combI2_psi '' Set.Iio (2 ^ n)) := by
  set M := IntermediateField.adjoin 𝔽 (modTwoJet combI2_psi '' Set.Iio (2 ^ n))
  refine le_antisymm ?_ ?_
  · rw [← modTwoJets_C_field combI2_q0 combI2_q0_spec_aux.1 n, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, hj, rfl⟩
    rw [combI2_extract_C_aux]
    refine combI2_aeval_mem (S := M.toSubalgebra.toSubring) (combI2_P_supported j) _ ?_
    intro i hi
    have hi' : i < 2 ^ n := by
      have := Set.mem_Iio.mp hj
      have := hi.2
      omega
    exact mul_mem (pow_mem (by rw [combI2_x_eq_aux]; exact IntermediateField.algebraMap_mem _ _) _)
      (IntermediateField.subset_adjoin _ _ ⟨i, hi', rfl⟩)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, hj, rfl⟩
    have hB := combI2_B_mem n j hj
    have e : modTwoJet combI2_psi j = combI2_B j / combI2_x ^ j := by
      rw [combI2_B, mul_div_cancel_left₀ _ (pow_ne_zero j combI2_x_ne_zero)]
    rw [e]
    exact div_mem hB (pow_mem (combI2_x_mem n) j)

end Ising3D
