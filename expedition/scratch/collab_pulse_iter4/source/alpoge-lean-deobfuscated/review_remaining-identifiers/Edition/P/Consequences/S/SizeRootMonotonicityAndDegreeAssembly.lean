/- Reading edition
Proves monotonicity and nonnegativity of the abc size-root function and combines them with
a logarithmic factor comparison to derive a conditional modular degree assembly theorem
for Weierstrass curves.
-/

module
public import P.Consequences.C.ConductorAndTamagawaBoundImplications
public import P.Consequences.M.ModularAndCentralValueBounds
public import P.Consequences.M.ModularParametrizationAssembly
public import P.Consequences.W.WeierstrassLocalEulerPolynomials

@[expose] public section

namespace ArithmeticResults

open StatementData Real CongruenceSubgroup

private lemma importedSizeRoot_mono {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    {T N : ℕ} (h : (T : ℝ) ≤ N) : importedSizeRoot ε K T ≤ importedSizeRoot ε K N := by
  unfold importedSizeRoot
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := div_nonneg zero_le_one (by linarith)
  have hT : (0 : ℝ) ≤ 36 * (T : ℝ) := by positivity
  have hb : 0 ≤ K * (36 * (T : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hT _)
  have hle : K * (36 * (T : ℝ)) ^ (1 + ε) ≤ K * (36 * (N : ℝ)) ^ (1 + ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT (by linarith) (by linarith)) (by linarith)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hle he) (by norm_num)

private lemma importedSizeRoot_nonneg {ε K : ℝ} (hK : 1 ≤ K) (T : ℕ) : 0 ≤ importedSizeRoot ε K T := by
  unfold importedSizeRoot
  have hT : (0 : ℝ) ≤ 36 * (T : ℝ) := by positivity
  exact mul_nonneg (by norm_num)
    (Real.rpow_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hT _)) _)

private lemma imported_size_root_sq_bound_mono {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    {T N : ℕ} (hT : 1 ≤ T) (hTLeN4 : T ≤ N) :
    10 ^ 18 * (T : ℝ) * (9 + log T) ^ 6 * importedSizeRoot ε K T ^ 2 ≤
      10 ^ 18 * (N : ℝ) * (9 + log N) ^ 6 * importedSizeRoot ε K N ^ 2 := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTReal : (T : ℝ) ≤ N := by exact_mod_cast hTLeN4
  have hLogLe : log (T : ℝ) ≤ log N := Real.log_le_log (by linarith) hTReal
  have hLogTNonneg : 0 ≤ log (T : ℝ) := Real.log_nonneg hT'
  have hs := importedSizeRoot_mono hε hε' hK hTReal
  have hs0 := importedSizeRoot_nonneg (ε := ε) hK T
  gcongr

theorem modular_degree_size_root_assembly : SecondaryBoundsOfMutualDivisibility := by
  intro hPosAndRadDvdCond hConductorBound hDiscBound3 ε K hε hε' hK hParameterBounds W hΔ hMinModel N hN
  obtain ⟨L, M, f, c, D, hW, hLevelProp, hc, hP, hD, hFinal⟩ :=
    abc_modular_parametrization_bound hDiscBound3 ε K hε hε' hK hParameterBounds W hΔ hMinModel
  obtain ⟨hN1, hRadDvdN⟩ := hPosAndRadDvdCond W hΔ hMinModel
  have hCond := hConductorBound W hΔ hMinModel
  rw [← hN] at hN1 hRadDvdN hCond
  have hE : satisfiesWeierstrassRecurrence W (W.baseChange ℚ).LFunction := weierstrass_lfunction_formula W hΔ hMinModel
  have hRadDvd : curveWeightedRadical W ∣ M := radical_dvd_level W M f _ hΔ hE hW.2.2.2.2
  have hRadPos : 1 ≤ curveWeightedRadical W := Nat.pos_of_dvd_of_pos hRadDvdN hN1
  exact ⟨L, M, f, c, D, hW, hLevelProp.trans (mul_dvd_mul_left 1728 hRadDvdN),
    hCond.trans (mul_dvd_mul_left 1728 hRadDvd), hc, hP, hD,
    hFinal.trans (imported_size_root_sq_bound_mono hε hε' hK hRadPos (Nat.le_of_dvd hN1 hRadDvdN))⟩
end ArithmeticResults
