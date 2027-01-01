import Ising.PaperI.Arithmetic.Ramification.RelXGenr

/-!
# Ramification of `L_d/K_d` at infinity and transitivity of the different

Second half of the stage described in `CombRDRelBase.lean` (which contains the fields
`combRD_Fyx = 𝔽₂(x)(y)` and `combRD_Ldx n = K_d(y)` inside `Ω = 𝔽₂((x))`, their degrees and the
place at infinity of `𝔽₂(y)/𝔽₂(x)`): the place at infinity of `L_d`, the relative ramification
indices and different exponents of `L_d/𝔽₂(y)` and `L_d/K_d`, transitivity of the different
exponent at infinity, and the bridge to the library's `artTower_Ly n`; then the two bounds of
the manuscript (l.1911-1936, l.3139-3140) are derived: `δ̃_d ≤ 4 δ_d` with
`4 δ_d + 4 ≤ 2d² + 2d`, and the slope bound.

Proofs. Transitivity (`combRD_rel_trans_gen`, `CombRDRelXTower.lean`): `B_∞(L)` is the integral
closure of `B_∞(K)` in `L`, Mathlib's `differentIdeal_eq_differentIdeal_mul_differentIdeal`, and
`v_Q(I B) = e(Q) v_P(I)`. Bridge (`CombRDRelXSubst.lean`, `CombRDRelXBridge.lean`): the
substitution `χ : f(x) ↦ f(b(y))` gives `𝔽₂(x)(y) ≅ 𝔽₂(y)` and `L_d ≅ artTower_Ly n`, carrying
`B_∞(𝔽₂(x)(y))` onto `O_∞` (a valuation argument at the unique place); differents and
ramification indices are transported along compatible ring isomorphisms (`CombRDRelXGen.lean`).
This gives `e(L_d/𝔽₂(y)) = d`, hence the place of `L_d` (`e = 4d`), then `e(L_d/K_d) = 4` by
multiplicativity. Different bound: `s = 1/(1+y)` generates `L_d/K_d` with
`s⁴ + s/x + 1/x = 0`, whose derivative is `1/x`, so `δ(L_d/K_d) ≤ v(1/x) = 4d`
(`CombRDRelXGenr.lean`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

open IsDedekindDomain PowerSeries

/-- **`L_d` at infinity** (l.1936): one place above `x = ∞`, with `e = 4d` (`v_{L_d}(w) = 4d`). -/
theorem combRD_Ldx_infty (n : ℕ) : combRD_InftyUniqTotal ↥(combRD_Ldx n) := by
  have := combRD_rel_ext_fd (combRD_Fyx_le_Ldx n)
  have := combRD_rel_ext_sep (combRD_Fyx_le_Ldx n)
  obtain ⟨Q, hQ, he⟩ := combRD_rel_bridge_unique combRD_rel_eK (combRD_rel_eL n)
    (combRD_rel_eL_compat n) combRD_rel_eK_binf (combRD_Ly_infty n)
  have hfin : Module.finrank ↥combRD_Fyx
      ↥(IntermediateField.extendScalars (combRD_Fyx_le_Ldx n)) = 2 ^ n := by
    have h := Module.finrank_mul_finrank 𝔽 ↥combRD_Fyx
      ↥(IntermediateField.extendScalars (combRD_Fyx_le_Ldx n))
    rw [combRD_Fyx_finrank, ← (combRD_rel_extEquiv (combRD_Fyx_le_Ldx n)).toLinearEquiv.finrank_eq,
      combRD_Ldx_finrank] at h
    omega
  rw [(artIndep_S_basis n).1, ← hfin] at he
  exact combRD_rel_inftyUniqTotal_of_equiv (combRD_rel_extEquiv (combRD_Fyx_le_Ldx n)).symm
    (combRD_rel_inftyUniqTotal_of_rel _ _ combRD_Fyx_infty Q hQ he)

/-- `[L_d : K_d] = 4`. -/
theorem combRD_rel_finrank_KL (n : ℕ) :
    Module.finrank ↥(thetaTowerField combI2_q0 n)
      ↥(IntermediateField.extendScalars (combRD_Kx_le_Ldx n)) = 4 := by
  have h := Module.finrank_mul_finrank 𝔽 ↥(thetaTowerField combI2_q0 n)
    ↥(IntermediateField.extendScalars (combRD_Kx_le_Ldx n))
  rw [combR_Kx_finrank, ← (combRD_rel_extEquiv (combRD_Kx_le_Ldx n)).toLinearEquiv.finrank_eq,
    combRD_Ldx_finrank, mul_comm 4] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

/-- `L_d`, viewed over `K_d`, has one place above `∞`, totally ramified. -/
theorem combRD_rel_LK_infty (n : ℕ) [FiniteDimensional 𝔽
      ↥(IntermediateField.extendScalars (combRD_Kx_le_Ldx n))]
    [Algebra.IsSeparable 𝔽 ↥(IntermediateField.extendScalars (combRD_Kx_le_Ldx n))] :
    combRD_InftyUniqTotal ↥(IntermediateField.extendScalars (combRD_Kx_le_Ldx n)) :=
  combRD_rel_inftyUniqTotal_of_equiv (combRD_rel_extEquiv (combRD_Kx_le_Ldx n))
    (combRD_Ldx_infty n)

/-- **`e(L_d/K_d) = 4`** at infinity (l.1936). -/
theorem combRD_rel_e (n : ℕ) :
    ∀ P : HeightOneSpectrum ↥(combRD_BinfRel _ _ (combRD_Kx_le_Ldx n)),
      P.asIdeal.ramificationIdx ↥(combRD_Binf ↥(thetaTowerField combI2_q0 n)) = 4 := by
  have := combRD_rel_ext_fd (combRD_Kx_le_Ldx n)
  have := combRD_rel_ext_sep (combRD_Kx_le_Ldx n)
  intro P
  rw [combRD_rel_e_eq _ _ (combRD_Kx_infty n) (combRD_rel_LK_infty n) P, combRD_rel_finrank_KL]

/-- **`δ(L_d/K_d) ≤ v_{L_d}(Q_T(t)) = 4d`** at infinity (l.1937). -/
theorem combRD_rel_delta_le (n : ℕ) :
    combRD_relDeltaInf _ _ (combRD_Kx_le_Ldx n) ≤ 4 * 2 ^ n := by
  have := combRD_rel_ext_fd (combRD_Kx_le_Ldx n)
  have := combRD_rel_ext_sep (combRD_Kx_le_Ldx n)
  have hfin : Module.finrank 𝔽 ↥(IntermediateField.extendScalars (combRD_Kx_le_Ldx n)) =
      4 * 2 ^ n := by
    rw [← (combRD_rel_extEquiv (combRD_Kx_le_Ldx n)).toLinearEquiv.finrank_eq,
      combRD_Ldx_finrank]
  rw [← hfin]
  exact combRD_rel_delta_le_gen _ _ (combRD_rel_LK_infty n) (combRD_rel_s n) (combRD_rel_p n)
    (combRD_rel_p_monic n) (combRD_rel_aeval_p n)
    (by rw [combRD_rel_p_natDegree, combRD_rel_finrank_KL]) (combRD_rel_s_gen n)
    (combRD_rel_p_derivative n) (combRD_rel_c_ne_zero n)

/-- **`e(L_d/𝔽₂(y)) = d`** at infinity, in the model inside `𝔽₂((x))` (l.1926). -/
theorem combRD_relE_Fyx (n : ℕ) : combRD_relEInf _ _ (combRD_Fyx_le_Ldx n) = 2 ^ n := by
  obtain ⟨P, hP, he⟩ := combRD_Ly_infty n
  have h := combRD_rel_bridge_eInf combRD_rel_eK (combRD_rel_eL n) (combRD_rel_eL_compat n)
    combRD_rel_eK_binf
  rw [combRD_rel_iSup_unique _ P hP, he, (artIndep_S_basis n).1] at h
  exact h

/-- **`e(L_d/K_d) = 4`**, maximum form. -/
theorem combRD_relE_K (n : ℕ) : combRD_relEInf _ _ (combRD_Kx_le_Ldx n) = 4 := by
  have := combRD_rel_ext_fd (combRD_Kx_le_Ldx n)
  have := combRD_rel_ext_sep (combRD_Kx_le_Ldx n)
  rw [← combRD_rel_finrank_KL n]
  exact combRD_rel_eInf_eq _ _ (combRD_Kx_infty n) (combRD_rel_LK_infty n)

/-- **Transitivity of the different at infinity** (Stichtenoth Cor. 3.4.12, l.1939): for
`K ≤ L` with one place above `∞` in each, `δ(L) = δ(L/K) + e(L/K) δ(K)`. -/
theorem combRD_deltaInf_trans (K L : IntermediateField 𝔽 Ω) (hKL : K ≤ L)
    [FiniteDimensional 𝔽 ↥K] [Algebra.IsSeparable 𝔽 ↥K] [FiniteDimensional 𝔽 ↥L]
    [Algebra.IsSeparable 𝔽 ↥L] [FiniteDimensional ↥K ↥(IntermediateField.extendScalars hKL)]
    [Algebra.IsSeparable ↥K ↥(IntermediateField.extendScalars hKL)]
    (hK : combRD_InftyUniqTotal ↥K) (hL : combRD_InftyUniqTotal ↥L) :
    combRD_deltaInf ↥L =
      combRD_relDeltaInf K L hKL + combRD_relEInf K L hKL * combRD_deltaInf ↥K := by
  have := combRD_rel_ext_fd hKL
  have := combRD_rel_ext_sep hKL
  rw [← combRD_rel_deltaInf_eq (combRD_rel_extEquiv hKL)]
  exact combRD_rel_trans_gen ↥K ↥(IntermediateField.extendScalars hKL) hK
    (combRD_rel_inftyUniqTotal_of_equiv (combRD_rel_extEquiv hKL) hL)

/-- **The model of `L_d/𝔽₂(y)` inside `𝔽₂((x))` is the library's `L_d = artTower_Ly n`**: the
different exponents at infinity agree (`δ̃_d`). -/
theorem combRD_deltaTilde_bridge (n : ℕ) :
    combRD_relDeltaInf _ _ (combRD_Fyx_le_Ldx n) = combRD_deltaInf ↥(artTower_Ly n) :=
  combRD_rel_bridge_delta combRD_rel_eK (combRD_rel_eL n) (combRD_rel_eL_compat n)
    combRD_rel_eK_binf

/-- **`δ̃_d ≤ 4δ_d ≤ 2d² + 2d - 4`** (l.1943-1947), `δ̃_d` the different exponent of
`L_d/𝔽₂(y)` at infinity, `δ_d` that of `K_d/𝔽₂(x)`. -/
theorem combRD_deltaTilde_le (n : ℕ) :
    combRD_deltaInf ↥(artTower_Ly n) ≤ 4 * combRD_deltaInf ↥(thetaTowerField combI2_q0 n) ∧
      4 * combRD_deltaInf ↥(thetaTowerField combI2_q0 n) + 4 ≤ 2 * (2 ^ n) ^ 2 + 2 * 2 ^ n := by
  have hy := combRD_deltaInf_trans _ _ (combRD_Fyx_le_Ldx n) combRD_Fyx_infty
    (combRD_Ldx_infty n)
  have hK := combRD_deltaInf_trans _ _ (combRD_Kx_le_Ldx n) (combRD_Kx_infty n)
    (combRD_Ldx_infty n)
  rw [combRD_relE_Fyx, combRD_Fyx_delta, combRD_deltaTilde_bridge] at hy
  rw [combRD_relE_K] at hK
  have hrel := combRD_rel_delta_le n
  have hdiff := combRD_Kx_diff n
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [Nat.le_div_iff_mul_le (by norm_num)] at hdiff
  constructor
  · omega
  · have : 2 ≤ (2 ^ n) ^ 2 + 2 ^ n := by nlinarith
    omega

/-- **The normalised slope** (l.1948): `(δ̃_d + 1 - d)/d ≤ 2d + 1 - 3/d ≤ 2d + 1`. -/
theorem combRD_slope (n : ℕ) :
    ((combRD_deltaInf ↥(artTower_Ly n) : ℚ) + 1 - 2 ^ n) / 2 ^ n ≤
        2 * 2 ^ n + 1 - 3 / 2 ^ n ∧
      2 * (2 : ℚ) ^ n + 1 - 3 / 2 ^ n ≤ 2 * 2 ^ n + 1 := by
  obtain ⟨h1, h2⟩ := combRD_deltaTilde_le n
  have hle : (combRD_deltaInf ↥(artTower_Ly n) : ℚ) + 4 ≤ 2 * (2 ^ n) ^ 2 + 2 * 2 ^ n := by
    exact_mod_cast (show combRD_deltaInf ↥(artTower_Ly n) + 4 ≤ 2 * (2 ^ n) ^ 2 + 2 * 2 ^ n
      by omega)
  have hd : (0 : ℚ) < 2 ^ n := by positivity
  constructor
  · rw [div_le_iff₀ hd, sub_mul, add_mul, div_mul_cancel₀ _ hd.ne']
    nlinarith
  · have : (0 : ℚ) ≤ 3 / 2 ^ n := by positivity
    linarith

end

end Ising3D
