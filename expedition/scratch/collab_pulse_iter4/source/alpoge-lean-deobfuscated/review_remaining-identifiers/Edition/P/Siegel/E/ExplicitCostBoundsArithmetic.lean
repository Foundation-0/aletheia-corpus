/- Reading edition
Defines explicit polynomial cost functions and proves they are bounded by a power of X
under parameter bounds, with auxiliary counting and division inequalities used in height
alternatives.
-/

import P.Siegel.P.PolynomialBoundedFunctionsAndValuations
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open Matrix Complex
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound)

def cubicFactor (n X : ℕ) : ℕ := (n + 3) * X * X
def degreeBound23 (n c X : ℕ) : ℕ := c * (cubicFactor n X * (n + 4 + (X ^ c + 1) * cubicFactor n X) ^ n) + 1
def hFixQ (n c X : ℕ) : ℕ := (X + degreeBound23 n c X) ^ c + X ^ c + X
def evenLinearForm (n c X W N : ℕ) : ℕ := (W + N + N * W + N * W * cubicFactor n X + 2) ^ c
def fF2 (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (evenLinearForm n c' X W N + 1) +
  (X * (evenLinearForm n c' X W N + X * ((n + 3) * (N * W))) + X + l) + X ^ c

theorem combinedCost_le_pow (n c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2 : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ hFixQ n c2 X ^ hPowerLower2 → N ≤ (X + l) ^ slotLabels →
    fF2 n c2 widthFactor X l ((X + l) ^ finiteness_branch_of_auxiliary_results) N ≤ X ^ c := by
  have hR : encodedChartWitness (cubicFactor n) := ((encodedChartWitness.const _).mul encodedChartWitness.id2).mul encodedChartWitness.id2
  have hK : encodedChartWitness (degreeBound23 n c2) := ((encodedChartWitness.const _).mul (hR.mul (((encodedChartWitness.const (n + 4)).add
    (((encodedChartWitness.id2.pow c2).add (encodedChartWitness.const 1)).mul hR)).pow n))).add (encodedChartWitness.const 1)
  have hY : encodedChartWitness (hFixQ n c2) := (((encodedChartWitness.id2.add hK).pow c2).add (encodedChartWitness.id2.pow c2)).add encodedChartWitness.id2
  have hl : encodedChartWitness fun X => hFixQ n c2 X ^ hPowerLower2 := hY.pow hPowerLower2
  have hW := (encodedChartWitness.id2.add hl).pow finiteness_branch_of_auxiliary_results
  have hN := (encodedChartWitness.id2.add hl).pow slotLabels
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR)).add (encodedChartWitness.const 2)).pow widthFactor
  have hD := (encodedChartWitness.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, hc⟩ := (((hN.mul hD).add (hN.mul (hE.add (encodedChartWitness.const 1)))).add
    (((encodedChartWitness.id2.mul (hE.add (encodedChartWitness.id2.mul hD))).add encodedChartWitness.id2).add hl)).add (encodedChartWitness.id2.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + hFixQ n c2 X ^ hPowerLower2) ^ slotLabels := h2.trans (by gcongr)
  have h4 : (X + l) ^ finiteness_branch_of_auxiliary_results ≤ (X + hFixQ n c2 X ^ hPowerLower2) ^ finiteness_branch_of_auxiliary_results := by gcongr
  generalize (X + l) ^ finiteness_branch_of_auxiliary_results = W at h4
  unfold fF2 evenLinearForm
  beta_reduce
  gcongr

theorem weighted_count_lt_power {n c C R N W b : ℕ} (hN : 0 < N) (hW : 0 < W)
    (h : b * (c * (R * (n + 4 + (C + 1) * R) ^ n) + 1) ≤ c * N) :
    N * W * R * b * ((n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1) ^ n < N * (N * W) ^ (n + 1) := by
  have D_one_pos : 0 < N * W := Nat.mul_pos hN hW
  have h1 : (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1 ≤ N * W * (n + 4 + (C + 1) * R) := by
    have : N * W * (n + 4 + (C + 1) * R) = (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + N * W := by ring
    omega
  have h2 : R * (n + 4 + (C + 1) * R) ^ n * b < N := by
    generalize R * (n + 4 + (C + 1) * R) ^ n = a at h ⊢
    by_contra hh
    have h3 := Nat.mul_le_mul_left c (not_lt.1 hh)
    have h4 : b * (c * a + 1) = c * (a * b) + b := by ring
    have : b = 0 := by omega
    subst this
    simp at hh
    omega
  calc _ ≤ N * W * R * b * (N * W * (n + 4 + (C + 1) * R)) ^ n := by gcongr
    _ = R * (n + 4 + (C + 1) * R) ^ n * b * (N * W) ^ (n + 1) := by rw [mul_pow (N * W), pow_succ (N * W)]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right h2 (pow_pos D_one_pos _)

theorem le_div_add_of_mul_le {a X s b h : ℝ} (ha : 1 ≤ a) (hX : 1 ≤ X) (hb : 0 ≤ b) (e : a * X * s ≤ b + a * h) :
    s ≤ h / X + b := by
  have hXPos : 0 < X := by linarith
  have h1 : 1 ≤ a * X := one_le_mul_of_one_le_of_one_le ha hX
  have h2 : a * X * (h / X + b) = a * h + a * X * b := by field_simp
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < a * X)
  rw [h2]
  nlinarith

theorem filtrationScore_le_genericInner {K L : Type} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L) [FiniteDimensional K E]
    (x : E) : (minpoly K (x : L)).natDegree ≤ Module.finrank K E := by
  rw [← IntermediateField.minpoly_eq]
  exact minpoly.natDegree_le x

theorem exists_exponent_small_or_sum_log_le_logHeight_div_add_pow (hPrimary : FrobeniusProjectiveFiltration.AuxiliaryElementExists) (hST : FrobeniusProjectiveFiltration.vanishingCriterion) (hCanonical : CanonicalHeights2) (hH : BoundedGeneratorsOfTorsionField) (hD : BoundedDegreeAlgebraicRelations) (hLocalLog : RelationTransferToFunctionField) (hSubspace : valuationTransfer) (hDiscBounds : DiscreteValueAndLogHeightBounds)
    (hDistAux3 : PrimeSumHeightBound) (hP : BoundedExistenceStatement) (g M m n : ℕ) (lv : logT g M) : ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : BoundedIndexData g M m) (c₀ : LayeredIndex g M) (t : IsPrimrecBoundedIndex g M) (τ τ' : CoordinateFamily g) (k : ComplexSubfield) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : integralClosureSubring T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : TensorMatrix g ℤ)
    (v' : ℕ → TensorMatrix g ℤ) (𝒬 : Finset ℕ), GaussianFiltrationData I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → relMatrix l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (modular_uniform_below_budget l c₀ τ) (modular_uniform_below_budget l c₀ τ') O t) →
    Small2 τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, hCanonical⟩ := hCanonical g M m n lv
  obtain ⟨finiteness_branch_of_auxiliary_results, hH⟩ := hH g M m n lv.1 (pos_of_bound lv)
  obtain ⟨slotLabels, hD⟩ := hD g M m n lv
  obtain ⟨widthFactor, hPrimary⟩ := hPrimary n
  obtain ⟨hPowerLower2, hP⟩ := hP
  obtain ⟨c, hc⟩ := combinedCost_le_pow n c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2
  refine ⟨c, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd hInputSpec hz hUniform12 hpr hk hN₀ hQ => ?_⟩
  have hTwoLeX2 := hd.two
  have hXPowLe : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X hTwoLeX2 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hCanonical L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (degreeBound23 n c2 X) hd (hXPowLe.trans hInputSpec) hUniform12 hpr hN₀ with
    h | ⟨J, levelPowerOperator, hIndexJ, hJBound12, hLevelPow, hJProp4, hl⟩
  · exact .inl (small_mono27 h (by exact_mod_cast hXPowLe))
  right
  obtain ⟨l, lp, hThresholdLtL, hLUpperBound, hLCondition⟩ := hP (hFixQ n c2 X) levelPowerOperator (hTwoLeX2.trans (Nat.le_add_left _ _)) hLevelPow
    (hJProp4.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have hXLtL : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) hThresholdLtL
  obtain ⟨G, hGSpec, O, hd', ok, hto, sep, hSeparationSpec, hex, hB⟩ := hl l lp hLCondition
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) hThresholdLtL)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ hGSpec N l G hd'.mod hTwoLeX2 odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ hGSpec N l G hd'.mod hTwoLeX2 lp.pos ok
  have hF := hc X hTwoLeX2 l _ hLUpperBound hN
  have hFinrankPos : 0 < Module.finrank (baseKernel T) (G.K T ξ) := Module.finrank_pos
  have hSumPowPos : 0 < (X + l) ^ finiteness_branch_of_auxiliary_results := pow_pos (by omega) _
  have hXPowLeSumPow : X ^ finiteness_branch_of_auxiliary_results ≤ (X + l) ^ finiteness_branch_of_auxiliary_results := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, hPsiMem, hψ, hPsiBound⟩ := hPrimary L T hd'.mod.basis κ x ((X + l) ^ finiteness_branch_of_auxiliary_results) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono hXPowLeSumPow (pow_le_pow_right₀ one_le_two hXPowLeSumPow)) hIndexJ hJBound12 sep hSeparationSpec sat
    (weighted_count_lt_power hFinrankPos hSumPowPos hBc)
  have hPsiDegreeLe : FrobeniusProjectiveFiltration.indexWeight T (ψ : L) ≤ Module.finrank (baseKernel T) (G.K T ξ) := filtrationScore_le_genericInner _ ψ
  generalize Module.finrank (baseKernel T) (G.K T ξ) = N₁ at hF hFinrankPos hψ hPsiBound hPsiDegreeLe
  generalize (X + l) ^ finiteness_branch_of_auxiliary_results = W at hF hSumPowPos hψ hPsiBound
  have hWeightSumEq : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have hWeightProductEq : N₁ * W * cubicFactor n X = X * ((n + 3) * (N₁ * W)) * X := by unfold cubicFactor; ring
  rw [hWeightSumEq] at hψ
  change diagonalEqualizer T (ψ : L) _ (2 ^ evenLinearForm n widthFactor X W N₁) at hψ
  rw [hWeightProductEq] at hPsiBound
  unfold fF2 at hF
  have D_one_pos : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ hPsiBound D_one_pos
  generalize evenLinearForm n widthFactor X W N₁ = E at hF hψ
  have x0 : val hGSpec (ψ : L) ≠ 0 := fun e => hPsiMem (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ hGSpec ψ D E N₁ Z hd'.mod.indep hψ hPsiDegreeLe (by omega) (by omega) e))
  have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := hDiscBounds m _ L _ X Z T ξ hGSpec N ψ D _ hd'.mod hOneLeTwoPow hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := hDistAux3 k (Fin m) y (y I.z) (val hGSpec ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le hOneLeTwoPow (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, hPNotDvdProduct⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, hyMem11, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (valuation_comap_lt_one_iff _ O' _).1 wp
      have hPNotDvdN : ¬ p ∣ N := fun h => hPNotDvdProduct (h.mul_right _)
      have hValuationN := valuation_natCast_eq_one6 O' vp pp hPNotDvdN
      have hValuationTwoN : O'.valuation (2 * N : ℂ) = 1 := by
        have := valuation_natCast_eq_one6 O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) hPNotDvdN
        simpa using this
      have hM' := hM O' rfl l lp hXLtL (by rintro rfl; exact hPNotDvdProduct (Dvd.intro_left _ rfl))
      refine hSubspace m n L _ X Z T ξ hGSpec N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 hSeparationSpec hValuationN hyMem11 fun σ h1 h2 => ?_
      exact hPsiBound _ (hB σ h1 (hLocalLog g M m n lv L I c₀ t τ τ' _ X Z T ξ hGSpec N l G v (v' l) O' (bracket2 O σ) hd' lp odd ok hto
        hz' hValuationTwoN hyMem11 hM' (over_galois_translate hSeparationSpec σ) ((valuation_comap_lt_one_iff _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hLogPowProductLe : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hLogTwoLeOne
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left hLogPowProductLe (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := le_div_add_of_mul_le (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) D_one_pos)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := sum_log_primes_le_log2 (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have mulVec_eq_zero_of_det_ne_zero := log_le_of_le_two_pow2 (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have hSizeLeXPow : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith

theorem final_assembly4 : AuxReduction := by
  intro h2 hPrimary hST hAuxEstimate hCanonical hH hD hLocalLog hSubspace hDiscBounds hDistAux3 hP g M m lv
  choose cn hCoverResult using fun n => exists_exponent_small_or_sum_log_le_logHeight_div_add_pow hPrimary hST hCanonical hH hD hLocalLog hSubspace hDiscBounds hDistAux3 hP g M m n lv
  obtain ⟨c1, hR⟩ := hAuxEstimate g M m
  obtain ⟨C, hBaseLeC, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  refine ⟨C' * (C + 1), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz hUniform12 hpr hPrimeCondition hk hN hQ => ?_⟩
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) hPrimeCondition with ⟨G, Q, hG7, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, pulledComponent, DomainOrbitGeometry, mod, hUnitCancel⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have hNatAbsGPos : 0 < G.natAbs := Int.natAbs_pos.2 hG7
    have s1 := sum_log_primes_le_log2 𝒬 hNatAbsGPos fun p hp => by
      obtain ⟨pp, -, w, wp, hyMem11, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := valuation_natCast_eq_one6 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (FrobeniusProjectiveFiltration.aeval_mem w hyMem11 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_of_le_two_pow2 (a := P ^ C') hNatAbsGPos (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have mulVec_eq_zero_of_det_ne_zero : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have hTwoLeX2 : 2 ≤ X := hPrimeCondition.trans pulledComponent
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left DomainOrbitGeometry _)
    exact_mod_cast this
  rcases hCoverResult n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨hTwoLeX2, mod, hUnitCancel, hat, hR _ L _ X _ T ξ ev N' I t mod hTwoLeX2 (up _ hBaseLeC) (isTagged_map_mono (algebraMap k ℂ) his pulledComponent)⟩
    (up _ (hC n nm)) hz hUniform12 hpr (hk.trans pulledComponent) (hN.trans (Nat.pow_le_pow_right two_pos pulledComponent)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, hyMem11, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, hyMem11, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt pulledComponent hl)⟩) with h | h
  · exact .inl (small_mono27 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 pulledComponent)) top))
end Siegel2.uniformHeightOrSubspace.AnalyticRigidity
