/- Reading edition
Establishes a prime ideal divisibility reduction and logarithmic lattice membership for
wedges of scaled differentials, then derives the slope sharpness result.
-/

import P.AbelianHeights.E.ExplicitFamilyHeightIngredients

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Semiabelian2

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace importedSlopeSharpness

theorem two_mul_mem_of_two_pow_mul_mem {R : Type} [CommRing R] (P : Ideal R) (hP : P.IsPrime) {k : ℕ} (hk : k ≠ 0)
    (h : ((2 ^ k * (16 * 2 ^ k - 1) : ℕ) : R) ∈ P) :
    ((2 * (16 * 2 ^ k - 1) : ℕ) : R) ∈ P := by
  have hd : 2 ^ k * (16 * 2 ^ k - 1) ∣ (2 * (16 * 2 ^ k - 1)) ^ k := by
    rw [mul_pow]
    exact mul_dvd_mul_left _ (dvd_pow_self _ hk)
  obtain ⟨c, hc⟩ := hd
  apply hP.mem_of_pow_mem k
  rw [← Nat.cast_pow, hc, Nat.cast_mul]
  exact P.mul_mem_right _ h

theorem wedge_mem_log_lattice_of_dlog {K F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ}
    (O : ValuationSubring F) (c x : Fin g → F)
    (h : ∀ i, ∃ a ∈ O, ∃ u : Fˣ, c i • KaehlerDifferential.D K F (x i) =
      a • (u : F)⁻¹ • KaehlerDifferential.D K F u) :
    InLogLattice2 O 1
      ((∏ i, c i) • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D K F (x i)) := by
  choose a ha u hu using h
  refine ⟨1, fun _ => ∏ i, a i, fun _ => u, fun _ => prod_mem fun i _ => ha i, ?_⟩
  rw [one_smul, Fin.sum_univ_one, ← AlternatingMap.map_smul_univ,
    ← AlternatingMap.map_smul_univ]
  congr 1
  funext i
  exact hu i

end importedSlopeSharpness

theorem slope_sharpness_of_log_bounds : SlopeSharpReduction := by
  intro C hThreshold hMZero hRealization hCases hTopFormModel hLog hAuxBound hPrimeDivisors hPow K hK g a C' hg ha
  obtain ⟨a', ha'⟩ : ∃ a' : ℝ, a' = max a 0 := ⟨_, rfl⟩
  have haLe : a ≤ a' := ha' ▸ le_max_left _ _
  have ha0 : 0 ≤ a' := ha' ▸ le_max_right _ _
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨δ, hDeltaDef⟩ : ∃ δ : ℝ, δ = g / 2 - a' := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    have : a' < g / 2 := ha' ▸ max_lt ha (by positivity)
    linarith
  obtain ⟨ε, hEpsDef⟩ : ∃ ε : ℝ, ε = δ / g := ⟨_, rfl⟩
  have hε : 0 < ε := hEpsDef ▸ div_pos hδ hg'
  have hGEps : (g : ℝ) * ε = δ := by rw [hEpsDef]; field_simp
  obtain ⟨chartConst, hConstPos, hEpsBound17⟩ := hCases ε hε
  obtain ⟨d, hdDef2⟩ : ∃ d : ℝ, d = finrank ℚ K := ⟨_, rfl⟩
  have hd : 0 < d := by rw [hdDef2]; exact_mod_cast Module.finrank_pos
  obtain ⟨D, hDDef⟩ : ∃ D : ℝ, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [hDDef, ← Int.cast_abs]; exact Real.log_intCast_nonneg _
  obtain ⟨B, hBDef⟩ :
      ∃ B : ℝ, B = a' * (Real.log 32 + D / d) + C' + g / 2 * Real.log (2 * chartConst) :=
    ⟨_, rfl⟩
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (max (B / (δ / 2 * Real.log 2)) 1)
  have hkGt : (1 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hkNe : k ≠ 0 := by rintro rfl; norm_num at hkGt
  obtain ⟨T, hTDef⟩ : ∃ T : ℝ, T = k * Real.log 2 := ⟨_, rfl⟩
  have hBLt : B < δ / 2 * T := by
    have h2 : 0 < δ / 2 * Real.log 2 := by positivity
    have := (div_lt_iff₀ h2).1 (lt_of_le_of_lt (le_max_left _ _) hk)
    rw [hTDef]; linarith
  set t : ℕ := 2 ^ k with htDef2
  have ht : 0 < t := by positivity
  obtain ⟨A, x, y, hdim, hgen, hPowProp⟩ := hPow K t g ht
  obtain ⟨S, hS, hSProp⟩ := hPrimeDivisors K (2 * (16 * t - 1)) (by omega)
  have hGoodOutside : ∀ w ∉ S, A.HasGoodReductionAt2 w := fun w hw =>
    hPowProp w fun hm => hS w hw (importedSlopeSharpness.two_mul_mem_of_two_pow_mul_mem w.asIdeal w.isPrime hkNe hm)
  obtain ⟨-, m0, -, -⟩ := hMZero K A
  obtain ⟨m, hmFormEq1, hmFormEq2, hHeightProp⟩ := hTopFormModel K A.functionField2 A.dim t x y
    (fun j => (m0.coord j : A.functionField2)) hgen m0.isTranscendenceBasis.1
  obtain ⟨V, hVDef⟩ : ∃ V : ℝ, V = (2 * (chartConst * (t : ℝ) ^ (ε - 1))) ^ A.dim := ⟨_, rfl⟩
  have htPos : (0 : ℝ) < t := by exact_mod_cast ht
  have hbase : 0 < 2 * (chartConst * (t : ℝ) ^ (ε - 1)) :=
    mul_pos two_pos (mul_pos hConstPos (Real.rpow_pos_of_pos htPos _))
  have hV : 0 < V := hVDef ▸ pow_pos hbase _
  have hPowEq : (2 * ENNReal.ofReal (chartConst * (t : ℝ) ^ (ε - 1))) ^ A.dim = ENNReal.ofReal V := by
    rw [hVDef, ENNReal.ofReal_pow hbase.le, ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_ofNat]
  have hMeasureLe : ∀ s, m.archSqNorm2 s ≤ ENNReal.ofReal V := by
    intro s
    rw [← hPowEq]
    refine (hHeightProp s).2.trans ?_
    gcongr
    exact hEpsBound17 t ht
  have hreg : m.Regular2 := fun s =>
    ⟨(hHeightProp s).1, lt_of_le_of_lt (hMeasureLe s) ENNReal.ofReal_lt_top⟩
  have hIntegral : ∀ O : ValuationSubring A.functionField2,
      InLogLattice2 O 1 (m.formIn2 K A.functionField2) := by
    intro O
    simp only [ImportedTopFormModel.formIn2, Algebra.algebraMap_self_apply, hmFormEq1, hmFormEq2]
    exact importedSlopeSharpness.wedge_mem_log_lattice_of_dlog O _ _ fun i =>
      hLog K A.functionField2 O t (x i) (y i) (hgen.1 i)
  have hab := hAuxBound K A.functionField2 A.dim m V hV hMeasureLe hIntegral
  obtain ⟨h, hh, hhBound⟩ := hRealization K A m hreg
  rw [hh] at hab
  have hab' : d * (-Real.log V / 2) ≤ d * h := by rw [hdDef2]; exact_mod_cast hab
  have hHLower : -Real.log V / 2 ≤ h := le_of_mul_le_mul_left hab' hd
  have hNonempty : (bounds2 m).Nonempty := ⟨_, hThreshold 0 K A S hGoodOutside m hreg⟩
  have hst : h ≤ stableHeight2 m := le_csInf hNonempty fun H hH => hhBound H hH
  refine ⟨A, S, m, hdim, hGoodOutside, hreg, ?_⟩
  rw [← hdDef2, ← hDDef]
  rw [← hdDef2] at hSProp
  set logNormSum := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) with hSAux6
  have hLogNormNonneg : 0 ≤ logNormSum := Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have hLogT : Real.log t = T := by
    rw [hTDef, htDef2, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hn : Real.log ((2 * (16 * t - 1) : ℕ) : ℝ) ≤ Real.log 32 + T := by
    have hnle : ((2 * (16 * t - 1) : ℕ) : ℝ) ≤ 32 * (t : ℝ) := by
      have : 2 * (16 * t - 1) ≤ 32 * t := by omega
      exact_mod_cast this
    have hnpos : (0 : ℝ) < ((2 * (16 * t - 1) : ℕ) : ℝ) := by
      have : 0 < 2 * (16 * t - 1) := by omega
      exact_mod_cast this
    calc _ ≤ Real.log (32 * (t : ℝ)) := Real.log_le_log hnpos hnle
      _ = Real.log 32 + T := by rw [Real.log_mul (by norm_num) htPos.ne', hLogT]
  have hLogV : Real.log V = g * (Real.log (2 * chartConst) + (ε - 1) * T) := by
    rw [hVDef, Real.log_pow, hdim, Real.log_mul two_ne_zero (ne_of_gt (mul_pos hConstPos
      (Real.rpow_pos_of_pos htPos _))), Real.log_mul hConstPos.ne' (Real.rpow_pos_of_pos htPos _).ne',
      Real.log_rpow htPos, hLogT, Real.log_mul two_ne_zero hConstPos.ne']
    ring
  have key : -Real.log V / 2 = a' * T + δ / 2 * T - g / 2 * Real.log (2 * chartConst) := by
    rw [hLogV]
    linear_combination (-T) * hDeltaDef + (-T / 2) * hGEps
  have hRatioNonneg : 0 ≤ (logNormSum + D) / d := div_nonneg (by linarith) hd.le
  have hS1 : logNormSum / d ≤ Real.log 32 + T := by
    rw [div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hn hd.le
    linarith
  have hX : (logNormSum + D) / d ≤ Real.log 32 + T + D / d := by rw [add_div]; linarith
  have h1 : a * ((logNormSum + D) / d) ≤ a' * ((logNormSum + D) / d) := mul_le_mul_of_nonneg_right haLe hRatioNonneg
  have h2 : a' * ((logNormSum + D) / d) ≤ a' * (Real.log 32 + T + D / d) :=
    mul_le_mul_of_nonneg_left hX ha0
  have h3 : a' * (Real.log 32 + T + D / d) + C' = a' * T + B - g / 2 * Real.log (2 * chartConst) := by
    rw [hBDef]; ring
  linarith

end ArithmeticCore.AbelianHeights2.Semiabelian2
