/- Reading edition
Supplies primitive recursive size instances for nested constant expressions and combines
the good reduction, finiteness branch, unipotent and exponential inputs to obtain the
algebra projection bounds statement.
-/

import P.PureShimura.W.WeightProjectorTorusConjugation
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
section SymmetricForms
variable {K : Type} [Field K] {v : Val K} {ι κ : Type}
end SymmetricForms
section PolynomialWitness
variable {n : ℕ} {K : Type} [Field K] {v : Val K}
end PolynomialWitness
section HeightEstimates6
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] {x : Vec2 n K} {π : ℤ → SquareMatrix n K}
end HeightEstimates6
section AuxiliaryBounds5
variable {l : ℕ} [Fact l.Prime]
end AuxiliaryBounds5
section ParameterChoice
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice2 n} {x : Vec2 n ℚ_[l]} {π : ℤ → SquareMatrix n ℚ_[l]}
end ParameterChoice
section Reduction8
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K]
end Reduction8
section OptimalSubvarieties2
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice2 n} {x : Vec2 n ℚ_[l]} {π : ℤ → SquareMatrix n ℚ_[l]}
end OptimalSubvarieties2
section Finiteness2
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K]
end Finiteness2
section ArithmeticGeometry
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice2 n} {x : Vec2 n ℚ_[l]} {π : ℤ → SquareMatrix n ℚ_[l]}
end ArithmeticGeometry
section Alpoge
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K]
variable [CharZero K]
end Alpoge
instance [PureShimuraBounds2.T.Sc] {S : PureShimuraBounds2.T.KernelTestBounds} {i : ℕ} (levelExp thirdExp : ℕ) [PureShimuraBounds2.T.Control S (PureShimuraBounds2.T.Condition ((levelExp + 1) * thirdExp + ((levelExp + 1) * thirdExp + (levelExp + 1)))) i] :
    PureShimuraBounds2.T.Control S (PureShimuraBounds2.T.Condition (wordExponent2 levelExp thirdExp)) i := isLinearApproach_of_le (b := (levelExp + 1) * thirdExp + ((levelExp + 1) * thirdExp + (levelExp + 1))) le_rfl
instance [PureShimuraBounds2.T.Sc] {S : PureShimuraBounds2.T.KernelTestBounds} {i : ℕ} (baseExp levelExp thirdExp : ℕ) [PureShimuraBounds2.T.Control S (PureShimuraBounds2.T.Condition ((baseExp + (levelExp + 1)) * thirdExp + (baseExp + (levelExp + 1)))) i] :
    PureShimuraBounds2.T.Control S (PureShimuraBounds2.T.Condition (projectorExponent baseExp levelExp thirdExp)) i := isLinearApproach_of_le (b := (baseExp + (levelExp + 1)) * thirdExp + (baseExp + (levelExp + 1))) le_rfl
instance [PureShimuraBounds2.T.Sc] {S : PureShimuraBounds2.T.KernelTestBounds} {i : ℕ} (baseExp levelExp thirdExp : ℕ) [PureShimuraBounds2.T.Control S (PureShimuraBounds2.T.Condition (wordExponent2 levelExp thirdExp + (projectorExponent baseExp levelExp thirdExp + 1))) i] :
    PureShimuraBounds2.T.Control S (PureShimuraBounds2.T.Condition (combinedExponent2 baseExp levelExp thirdExp)) i := isLinearApproach_of_le (b := wordExponent2 levelExp thirdExp + (projectorExponent baseExp levelExp thirdExp + 1)) le_rfl
instance [PureShimuraBounds2.T.Sc] {S : PureShimuraBounds2.T.KernelTestBounds} {i : ℕ} (baseExp levelExp thirdExp : ℕ) [PureShimuraBounds2.T.Control S (PureShimuraBounds2.T.Condition (combinedExponent2 baseExp levelExp thirdExp * thirdExp + combinedExponent2 baseExp levelExp thirdExp)) i] :
    PureShimuraBounds2.T.Control S (PureShimuraBounds2.T.Condition (scaledExponent baseExp levelExp thirdExp)) i := isLinearApproach_of_le (b := combinedExponent2 baseExp levelExp thirdExp * thirdExp + combinedExponent2 baseExp levelExp thirdExp) le_rfl
instance [PureShimuraBounds2.T.Sc] {S : PureShimuraBounds2.T.KernelTestBounds} {i : ℕ} (baseExp levelExp thirdExp : ℕ) [PureShimuraBounds2.T.Control S (PureShimuraBounds2.T.Condition (scaledExponent baseExp levelExp thirdExp * thirdExp + scaledExponent baseExp levelExp thirdExp)) i] :
    PureShimuraBounds2.T.Control S (PureShimuraBounds2.T.Condition (doubleScaledExponent baseExp levelExp thirdExp)) i := isLinearApproach_of_le (b := scaledExponent baseExp levelExp thirdExp * thirdExp + scaledExponent baseExp levelExp thirdExp) le_rfl
instance [PureShimuraBounds2.T.Sc] {S : PureShimuraBounds2.T.KernelTestBounds} {i : ℕ} (baseExp levelExp thirdExp : ℕ) [PureShimuraBounds2.T.Control S (PureShimuraBounds2.T.Condition (doubleScaledExponent baseExp levelExp thirdExp + projectorExponent baseExp levelExp thirdExp + wordExponent2 levelExp thirdExp)) i] :
    PureShimuraBounds2.T.Control S (PureShimuraBounds2.T.Condition (totalExponent2 baseExp levelExp thirdExp)) i := isLinearApproach_of_le (b := doubleScaledExponent baseExp levelExp thirdExp + projectorExponent baseExp levelExp thirdExp + wordExponent2 levelExp thirdExp) le_rfl
theorem algebra_projection_bounds_of_inputs [PureShimuraBounds2.T.Sc] (intervalGrading : T.GoodReductionBound2) (fb : PureShimura2.PadicLevelBounds.T.factorization3) (hProjAux5 : PureShimura2.PadicLevelBounds.T.UnipotentWordTranslation) (hProjBound3 : PureShimura2.PadicLevelBounds.T.NilpotentExpEstimates) : PureShimura2.PadicLevelBounds.T.Sl2CaseConjugateBounded := by
  intro c
  obtain ⟨baseExp, hLocalDistanceBound⟩ := intervalGrading c
  obtain ⟨levelExp, hCF⟩ := fb c
  obtain ⟨thirdExp, hAuxBound⟩ := hProjAux5 c
  obtain ⟨errorConstant, hCE⟩ := hProjBound3 c
  refine ⟨0, fun C _ => ⟨4 * (levelExp + 2 * baseExp) + 2 * baseExp + totalExponent2 baseExp levelExp thirdExp, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB k hk g hg kappa hκ
  obtain ⟨T, hTEq⟩ : ∃ T, d.t₀ = T := ⟨_, rfl⟩
  rw [d.tt.2.1 hB, hTEq] at hκ ⊢
  have hT : ∀ i, ∀ y ∈ wt L d.x i, T.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y := by
    rw [← hTEq]; exact d.tt.2.2
  have hTMemG : T ∈ G L ℚ_[l] := by rw [← hTEq, ← d.tt.2.1 hB]; exact d.tt.1.1
  obtain ⟨b, hPowEqB⟩ : ∃ b : ℝ, (l : ℝ) ^ β = b := ⟨_, rfl⟩
  have hBCondition : withinBounds L (padicVal l) c b := by rw [← hPowEqB]; exact d.ok.1
  have hb1 : 1 ≤ b := one_le_of_within_bounds L (padicVal l) hBCondition
  have hBNonneg : 0 ≤ b := zero_le_one.trans hb1
  have hOneLtL : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have ty := d.ty.1
  have he := ty.main_of_bounds.1
  obtain ⟨hex, -, -, -, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, -, -⟩ := ty.isBounded_iff2
  have hTwoLeC : 2 ≤ c := by have := hBCondition.1; omega
  have hZc : residualTerm2 L c d.x := weightsSpan_mono hZ2 hTwoLeC
  have hxb : logT (padicVal l) b d.x := by rw [← hPowEqB]; exact d.rowSchedule.1 d.x (by simp)
  have hPiExists : ∀ j : ℤ, ∃ π : SquareMatrix n ℚ_[l], RationalPeriodMap (padicVal l) (b ^ baseExp) π ∧
      ∀ i (y : Vec2 n ℚ_[l]), y ∈ wt L d.x i → π *ᵥ y = if i = j then y else 0 := fun j => by
    obtain ⟨π, -, hPiCondition, hπ⟩ := hLocalDistanceBound n L ℚ_[l] (padicVal l) b hBCondition d.x hZc hxb {j}
    refine ⟨π, hPiCondition, fun i y hy => ?_⟩
    split_ifs with hij
    · exact (hπ i y hy).1 (by simp [hij])
    · exact (hπ i y hy).2 (by simpa using hij)
  choose π hPeriodMaps hπ using hPiExists
  have hB0 : 0 ≤ b ^ baseExp := pow_nonneg hBNonneg baseExp
  have hx0 : d.x ∈ wt L d.x 0 := by rw [mem_wt_iff3, PureShimura2.L.ad_mulVec_self]; simp
  have hTFixesX : T.1 *ᵥ d.x = d.x := by rw [hT 0 d.x hx0]; simp
  have hInvTFixesX : (T⁻¹).1 *ᵥ d.x = d.x := by
    conv_lhs => rw [← hTFixesX]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hAdXCommutesE : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] d.x := (ty.main_of_bounds.2.2 d.x hex).1
  have hECommutesT : d.e * T.1 = T.1 * d.e := matrix_ext_on_weights hZ2 fun i _ y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, mulVec_smul, hT i _ (mulVec_mem_weight_of_commute2 hAdXCommutesE hy)]
  have hECommutesInvT : d.e * (T⁻¹).1 = (T⁻¹).1 * d.e := (Commute.units_inv_right hECommutesT).eq
  have hKMem : k ∈ congruenceSubgroup3 L (padicVal l) ((l : ℝ) ^ (C * β))⁻¹ := hk.1.1.1.1
  have hKMemG : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hKMem).1
  obtain ⟨⟨hKCondition, hKBound⟩, ⟨hInvKCondition, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hKMem).2
  have hKMemCentralizer : (k : SquareMatrix n ℚ_[l]) ∈ Submonoid.centralizer {d.e, w.1} := hk.1.1.1.2.1
  have hECommutesK : d.e * k.1 = k.1 * d.e := Submonoid.mem_centralizer_iff.1 hKMemCentralizer _ (by simp)
  have hECommutesInvK : d.e * (k⁻¹).1 = (k⁻¹).1 * d.e := (Commute.units_inv_right hECommutesK).eq
  have hKHomogeneous : PureShimura2.L.harm L k.1 := hKMemG.1.1
  have hInvKHomogeneous : PureShimura2.L.harm L (k⁻¹).1 := hKMemG.1.2
  have hAbsInvPowLeOne : |((l : ℝ) ^ (C * β))⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_prime_real2)
  have hgV : ∀ y, d.e *ᵥ y = y → g.1 *ᵥ y = y := fun y hy => by rw [← hy, mulVec_mulVec, kappa]
  have hConjAgreeOnFixed : ∀ z, d.e *ᵥ z = z → (T⁻¹ * g * k * T).1 *ᵥ z = (T⁻¹ * k * T).1 *ᵥ z := fun z hz => by
    simp only [Units.val_mul, ← mulVec_mulVec]
    rw [hgV _ (idempotent_mulVec_fixed hECommutesK (idempotent_mulVec_fixed hECommutesT hz))]
  have hκ' : T⁻¹ * g * k * T ∈ congruenceSubgroup3 L (padicVal l) ‖(3 : ℚ_[l])‖ := hκ
  obtain ⟨⟨hKValMem, -⟩, ⟨hKInvValMem, -⟩⟩ := (Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hκ').2
  obtain ⟨V, hVRange⟩ : ∃ V, LinearMap.range d.e.mulVecLin = V := ⟨_, rfl⟩
  have hMemVIff : ∀ z, z ∈ V ↔ d.e *ᵥ z = z := fun z => by rw [← hVRange]; exact mem_range_idempotent_iff2 he
  have hVs : Lie.Sub L V := by rw [← hVRange]; exact range_idempotent_lieSub he fun a ha => (ty.main_of_bounds.2.2 a ha).1
  have hVc : ∀ a ∈ V, (∀ y ∈ V, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := by
    rw [← hVRange]; exact range_idempotent_centerless he fun a ha => (ty.main_of_bounds.2.2 a ha).2
  have hxV : d.x ∈ V := (hMemVIff _).2 hex
  by_cases hALe12 : a ≤ (levelExp + 2 * baseExp) * β
  · have hs := torus_conj_twoSided_bound hZ2 hπ hB0 hPeriodMaps hT hKCondition hInvKCondition
    have hz : (l : ℝ) ^ (2 * (a : ℤ)) = (l : ℝ) ^ (2 * a) := by
      rw [← _root_.zpow_natCast]; norm_cast
    have hle : (l : ℝ) ^ (2 * (a : ℤ)) * b ^ baseExp * 1 * ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ baseExp) ≤
        (l : ℝ) ^ ((4 * (levelExp + 2 * baseExp) + 2 * baseExp + totalExponent2 baseExp levelExp thirdExp) * β) := by
      rw [hz, ← hPowEqB, ← pow_mul, mul_one, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ one_le_prime_real2 (by nlinarith [hALe12, Nat.zero_le (totalExponent2 baseExp levelExp thirdExp * β)])
    exact ⟨matBound_mono2 hs.1 hle, matBound_mono2 hs.2 hle⟩
  have hlg : (levelExp + 2 * baseExp) * β < a := not_le.1 hALe12
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (l : ℝ) ^ (-(a : ℤ)) * (b ^ baseExp * b ^ baseExp) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact mul_nonneg (_root_.zpow_nonneg (by positivity) _) (mul_nonneg hB0 hB0)
  have hPowProdEq : b ^ levelExp * (b ^ baseExp * b ^ baseExp) = (l : ℝ) ^ ((levelExp + 2 * baseExp) * β) := by
    rw [← hPowEqB, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hρ : b ^ levelExp * r < 1 := by
    have e1 : b ^ levelExp * r = (l : ℝ) ^ ((levelExp + 2 * baseExp) * β) / (l : ℝ) ^ a := by
      rw [hrd, ← hPowProdEq, _root_.zpow_neg, _root_.zpow_natCast, div_eq_mul_inv]; ring
    rw [e1, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ hOneLtL hlg
  have hr1 : r ≤ 1 := le_trans (le_mul_of_one_le_left hr0 (one_le_pow₀ hb1)) hρ.le
  have hKxMemV : k.1 *ᵥ d.x ∈ V := (hMemVIff _).2 (idempotent_mulVec_fixed hECommutesK hex)
  have hKxLattice : residualTerm2 L c (k.1 *ᵥ d.x) := weightsSpan_conj hKHomogeneous hZc
  have hDiffLogBound : logT (padicVal l) b (k.1 *ᵥ d.x - d.x) := by
    have h1 := hKBound.mul_vec_eq_of_cm_fixed_torsion hxb (abs_nonneg _) hBNonneg
    rw [sub_mulVec, one_mulVec] at h1
    exact vecBound_mono h1 (mul_le_of_le_one_left hBNonneg hAbsInvPowLeOne)
  have hKActionFactor : ∀ z ∈ V, k.1 *ᵥ z = T.1 *ᵥ (T⁻¹ * g * k * T).1 *ᵥ (T⁻¹).1 *ᵥ z := fun z hz => by
    rw [hConjAgreeOnFixed _ (idempotent_mulVec_fixed hECommutesInvT ((hMemVIff z).1 hz))]
    have e1 : k = T * (T⁻¹ * k * T) * T⁻¹ := by group
    conv_lhs => rw [e1]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have hKInvMapsV : ∀ z ∈ V, (k⁻¹).1 *ᵥ z ∈ V := fun z hz => (hMemVIff _).2 (idempotent_mulVec_fixed hECommutesInvK ((hMemVIff z).1 hz))
  have hKInvKx : (k⁻¹).1 *ᵥ (k.1 *ᵥ d.x) = d.x := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hlo : ∀ i, ∀ z ∈ lo L (k.1 *ᵥ d.x) i, (k⁻¹).1 *ᵥ z ∈ lo L d.x i := fun i z hz => by
    have := mulVec_mem_lower_conj hInvKHomogeneous hz; rwa [hKInvKx] at this
  have hGradedLevelData : ∀ i, IsBoundedApproximation (padicVal l) r (V ⊓ lo L (k.1 *ᵥ d.x) i) (lo L d.x i) ∧
      Module.finrank ℚ_[l] ↥(V ⊓ lo L d.x i) ≤ Module.finrank ℚ_[l] ↥(V ⊓ lo L (k.1 *ᵥ d.x) i) := fun i => by
    refine ⟨?_, finrank_le_of_maps_into (g := k) fun y hy => Submodule.mem_inf.2
      ⟨(hMemVIff _).2 (idempotent_mulVec_fixed hECommutesK ((hMemVIff y).1 (Submodule.mem_inf.1 hy).1)), mulVec_mem_lower_conj hKHomogeneous (Submodule.mem_inf.1 hy).2⟩⟩
    have hn := controlledApprox_lower_conj hZ2 hπ hB0 hPeriodMaps hT hKValMem hKActionFactor hInvKCondition hKInvMapsV hlo (by rw [← hrd]; exact hr1) i
    rwa [← hrd] at hn
  obtain ⟨u, u', hu, hu', hkx⟩ := (hCF n L ℚ_[l] (padicVal l) b hBCondition V d.x (k.1 *ᵥ d.x) r b hZc hxb hVs hxV hr0
    (hr1.trans hb1) le_rfl).1 hVc hKxLattice hKxMemV hDiffLogBound hρ hGradedLevelData
  have hBLePowSucc : b ≤ b ^ (levelExp + 1) := le_self_pow₀ hb1 (by omega)
  have hPowMulNonneg : 0 ≤ b ^ levelExp * r := mul_nonneg (pow_nonneg hBNonneg _) hr0
  have hPowMulLe : b ^ levelExp * r ≤ b ^ (levelExp + 1) := hρ.le.trans (one_le_pow₀ hb1)
  have hNegXLattice : residualTerm2 L c (-d.x) := weightsSpan_neg hZc
  have hNegXLogBound : logT (padicVal l) b (-d.x) := vecBound_neg hxb
  have hNegXMemV : -d.x ∈ V := V.neg_mem hxV
  have hStepLe := (hAuxBound n L ℚ_[l] (padicVal l) (b ^ (levelExp + 1)) (withinBounds_mono4 hBCondition hBLePowSucc) V d.x (b ^ levelExp * r) hZc
    (vecBound_mono hxb hBLePowSucc) hVs hxV hPowMulNonneg hPowMulLe).2
  obtain ⟨huSpec, hUpperBound, huInvMem, huV, huAction, -⟩ := hStepLe u hu
  obtain ⟨-, huInvBound, -, -, -, -⟩ := hStepLe u⁻¹ huInvMem
  rw [← pow_succ] at hu'
  have hSubspaceBound := (hAuxBound n L ℚ_[l] (padicVal l) (b ^ (levelExp + 1)) (withinBounds_mono4 hBCondition hBLePowSucc) V (-d.x) (b ^ (levelExp + 1)) hNegXLattice
    (vecBound_mono hNegXLogBound hBLePowSucc) hVs hNegXMemV (pow_nonneg hBNonneg _) le_rfl).2
  obtain ⟨huPrimeSpec, huPrimeBound, huPrimeInvMem, huPrimeFixesV, -, -⟩ := hSubspaceBound u' hu'
  obtain ⟨-, huPrimeInvBound, -, -, -, -⟩ := hSubspaceBound u'⁻¹ huPrimeInvMem
  have hu1 : RationalPeriodMap (padicVal l) (b ^ ((levelExp + 1) * thirdExp)) u.1 := matBound_of_sub_one (matBound_mono2 hUpperBound (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg hBNonneg _) _) hρ.le)) (one_le_pow₀ hb1)
  have huInvPeriod : RationalPeriodMap (padicVal l) (b ^ ((levelExp + 1) * thirdExp)) (u⁻¹).1 := matBound_of_sub_one (matBound_mono2 huInvBound (by
    rw [pow_mul]; exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg hBNonneg _) _) hρ.le)) (one_le_pow₀ hb1)
  have huPrimePeriod : RationalPeriodMap (padicVal l) (b ^ ((levelExp + 1) * thirdExp + (levelExp + 1))) u'.1 :=
    matBound_of_sub_one (by rw [← pow_mul_pow_eq b (levelExp + 1) thirdExp]; exact huPrimeBound) (one_le_pow₀ hb1)
  have huPrimeInvPeriod : RationalPeriodMap (padicVal l) (b ^ ((levelExp + 1) * thirdExp + (levelExp + 1))) (u'⁻¹).1 :=
    matBound_of_sub_one (by rw [← pow_mul_pow_eq b (levelExp + 1) thirdExp]; exact huPrimeInvBound) (one_le_pow₀ hb1)
  have hKPeriod : RationalPeriodMap (padicVal l) (b ^ 0) k.1 := by rw [pow_zero]; exact hKCondition
  have hKInvPeriod : RationalPeriodMap (padicVal l) (b ^ 0) (k⁻¹).1 := by rw [pow_zero]; exact hInvKCondition
  obtain ⟨m, hMDef⟩ : ∃ m, m = (u * u')⁻¹ * k := ⟨_, rfl⟩
  have hUnitsInG := (hCE n L ℚ_[l] (padicVal l) b hBCondition).1
  have hMMemG : m ∈ G L ℚ_[l] := by rw [hMDef]; exact mul_mem (inv_mem (mul_mem (hUnitsInG huSpec) (hUnitsInG huPrimeSpec))) hKMemG
  have hMHomogeneous : PureShimura2.L.harm L m.1 := hMMemG.1.1
  have hMFixesX : m.1 *ᵥ d.x = d.x := by
    rw [hMDef, Units.val_mul, ← mulVec_mulVec, hkx, mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hTm : T * m = m * T := Units.ext (matrix_ext_on_weights hZ2 fun i _ y hy => by
    have hMyMemWt : m.1 *ᵥ y ∈ wt L d.x i := by have := mulVec_mem_weight_conj hMHomogeneous hy; rwa [hMFixesX] at this
    rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hT i y hy, hT i _ hMyMemWt, mulVec_smul])
  have hk' : k = u * u' * m := by rw [hMDef, mul_inv_cancel_left]
  have heq : T⁻¹ * k * T = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by
    calc T⁻¹ * k * T = T⁻¹ * u * u' * (m * T) := by rw [hk']; group
      _ = T⁻¹ * u * u' * (T * m) := by rw [hTm]
      _ = (T⁻¹ * u * T) * (T⁻¹ * u' * T) * m := by group
  have hmid : m⁻¹ = k⁻¹ * (u * u') := by rw [hMDef]; group
  have hm1 : RationalPeriodMap (padicVal l) (b ^ wordExponent2 levelExp thirdExp) m.1 := by
    rw [hMDef, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    exact matBound_pow_mono hb1 (le_of_eq (by unfold wordExponent2; ring))
      (matBound_pow_mul hBNonneg (matBound_pow_mul hBNonneg huPrimeInvPeriod huInvPeriod) hKPeriod)
  have hMInvPeriod : RationalPeriodMap (padicVal l) (b ^ wordExponent2 levelExp thirdExp) (m⁻¹).1 := by
    rw [hmid, Units.val_mul, Units.val_mul]
    exact matBound_pow_mono hb1 (le_of_eq (by unfold wordExponent2; ring))
      (matBound_pow_mul hBNonneg hKInvPeriod (matBound_pow_mul hBNonneg hu1 huPrimePeriod))
  have hMInvMapsV : ∀ y ∈ V, (m⁻¹).1 *ᵥ y ∈ V := fun y hy => by
    rw [hmid, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec]
    exact hKInvMapsV _ (mulVec_mem_of_map_eq huV (mulVec_mem_of_map_eq huPrimeFixesV hy))
  have hTInvChart := (hCE n L ℚ_[l] (padicVal l) b hBCondition).2.1
  have hTInvHomogeneous : PureShimura2.L.harm L (T⁻¹).1 := hTMemG.1.2
  have hTInvPreservesLo : ∀ (h : Vec2 n ℚ_[l]) (i : ℤ), (T⁻¹).1 *ᵥ h = h → ∀ y ∈ V ⊓ lo L h i, (T⁻¹).1 *ᵥ y ∈ V ⊓ lo L h i :=
    fun h i hh y hy => Submodule.mem_inf.2 ⟨(hMemVIff _).2 (idempotent_mulVec_fixed hECommutesInvT ((hMemVIff y).1 (Submodule.mem_inf.1 hy).1)),
      by have := mulVec_mem_lower_conj hTInvHomogeneous (Submodule.mem_inf.1 hy).2; rwa [hh] at this⟩
  have hTInvFixNegX : (T⁻¹).1 *ᵥ (-d.x) = -d.x := by rw [mulVec_neg, hInvTFixesX]
  have hU' : UniformResiduesBelowDepth L (padicVal l) c V (-d.x) (b ^ (baseExp + (levelExp + 1))) (T⁻¹ * u' * T) := by
    have := unipotentWord_conj (P := T⁻¹) (r' := b ^ (baseExp + (levelExp + 1))) hTInvChart hTInvHomogeneous (by rw [neg_neg]; exact hTInvPreservesLo d.x (-1) hInvTFixesX)
      (fun y hy hyr => by
        rw [neg_neg] at hy
        rw [pow_add]
        exact torus_inv_vecBound_lower_zero hZ2 hπ hB0 hPeriodMaps hT
          (lo_mono L d.x (by norm_num) (Submodule.mem_inf.1 hy).2) (pow_nonneg hBNonneg _) hyr) hu'
    rwa [_root_.inv_inv] at this
  have hConjEstimate := torus_matBound hZ2 hπ hB0 hPeriodMaps hT
  have hU : UniformResiduesBelowDepth L (padicVal l) c V d.x ((l : ℝ) ^ (2 * (a : ℤ)) * b ^ baseExp * (b ^ levelExp * r)) (T⁻¹ * u * T) := by
    have := unipotentWord_conj (P := T⁻¹) (r' := (l : ℝ) ^ (2 * (a : ℤ)) * b ^ baseExp * (b ^ levelExp * r)) hTInvChart hTInvHomogeneous (hTInvPreservesLo (-d.x) (-1) hTInvFixNegX)
      (fun y _ hyr => hConjEstimate.2.mul_vec_eq_of_cm_fixed_torsion hyr (mul_nonneg (_root_.zpow_nonneg (by positivity) _) hB0) hPowMulNonneg) hu
    rwa [_root_.inv_inv] at this
  have hb2 : b ≤ b ^ (baseExp + (levelExp + 1)) := le_self_pow₀ hb1 (by omega)
  have hNegStepLe := (hAuxBound n L ℚ_[l] (padicVal l) (b ^ (baseExp + (levelExp + 1))) (withinBounds_mono4 hBCondition hb2) V (-d.x) (b ^ (baseExp + (levelExp + 1))) hNegXLattice
    (vecBound_mono hNegXLogBound hb2) hVs hNegXMemV (pow_nonneg hBNonneg _) le_rfl).2
  obtain ⟨-, hConjUBound, hUPrimeInvMem, -, -, -⟩ := hNegStepLe _ hU'
  obtain ⟨-, hUPrimeInvBound, -, hUPrimeInvPreservesV, -, -⟩ := hNegStepLe _ hUPrimeInvMem
  have hV1 : RationalPeriodMap (padicVal l) (b ^ projectorExponent baseExp levelExp thirdExp) (T⁻¹ * u' * T).1 :=
    matBound_of_sub_one (by rw [projectorExponent, ← pow_mul_pow_eq]; exact hConjUBound) (one_le_pow₀ hb1)
  have hV1' : RationalPeriodMap (padicVal l) (b ^ projectorExponent baseExp levelExp thirdExp) (T⁻¹ * u' * T)⁻¹.1 :=
    matBound_of_sub_one (by rw [projectorExponent, ← pow_mul_pow_eq]; exact hUPrimeInvBound) (one_le_pow₀ hb1)
  obtain ⟨pulledVec, hPulledVecDef⟩ : ∃ pulledVec, pulledVec = (m⁻¹).1 *ᵥ ((T⁻¹ * u' * T)⁻¹.1 *ᵥ d.x) := ⟨_, rfl⟩
  have hwb : logT (padicVal l) (b ^ combinedExponent2 baseExp levelExp thirdExp) pulledVec := by
    rw [hPulledVecDef]; exact vecBound_pow_mulVec hBNonneg hMInvPeriod (vecBound_pow_mulVec hBNonneg hV1' (by rw [pow_one]; exact hxb))
  have hwV : d.e *ᵥ pulledVec = pulledVec := (hMemVIff _).1 (by rw [hPulledVecDef]; exact hMInvMapsV _ (mulVec_mem_of_map_eq hUPrimeInvPreservesV hxV))
  have hConjFactor : T⁻¹ * u * T = (T⁻¹ * k * T) * m⁻¹ * (T⁻¹ * u' * T)⁻¹ := by rw [heq]; group
  have hUx : (T⁻¹ * u * T).1 *ᵥ d.x = (T⁻¹ * g * k * T).1 *ᵥ pulledVec := by
    rw [hConjAgreeOnFixed pulledVec hwV, hPulledVecDef]
    conv_lhs => rw [hConjFactor]
    simp only [Units.val_mul, mulVec_mulVec, mul_assoc]
  have hBLePowAux : b ≤ b ^ combinedExponent2 baseExp levelExp thirdExp := le_self_pow₀ hb1 (by unfold combinedExponent2; positivity)
  have hConjUxLog : logT (padicVal l) (b ^ combinedExponent2 baseExp levelExp thirdExp) ((T⁻¹ * u * T).1 *ᵥ d.x) := by
    rw [hUx]; have := hKValMem.mul_vec_eq_of_cm_fixed_torsion hwb zero_le_one (pow_nonneg hBNonneg _); rwa [one_mul] at this
  have hConjUxSubLog : logT (padicVal l) (b ^ combinedExponent2 baseExp levelExp thirdExp) ((T⁻¹ * u * T).1 *ᵥ d.x - d.x) :=
    vecBound_sub2 hConjUxLog (vecBound_mono hxb hBLePowAux)
  have hXMemLoNeg : d.x ∈ lo L (-d.x) 0 := weight_le_lower le_rfl (by simpa using mem_weight_neg hx0)
  have hConjDiffEq : (T⁻¹ * u * T).1 *ᵥ d.x - d.x = (T⁻¹).1 *ᵥ (u.1 *ᵥ d.x - d.x) := by
    rw [mulVec_sub, hInvTFixesX]; simp only [Units.val_mul, ← mulVec_mulVec, hTFixesX]
  have hConjDiffMem : (T⁻¹ * u * T).1 *ᵥ d.x - d.x ∈ V ⊓ lo L (-d.x) (-1) := by
    rw [hConjDiffEq]
    refine hTInvPreservesLo (-d.x) (-1) hTInvFixNegX _ (Submodule.mem_inf.2 ⟨V.sub_mem (mulVec_mem_of_map_eq huV hxV) hxV, ?_⟩)
    have := huAction 0 d.x hXMemLoNeg; rwa [zero_sub] at this
  have hTildeStep := hAuxBound n L ℚ_[l] (padicVal l) (b ^ combinedExponent2 baseExp levelExp thirdExp) (withinBounds_mono4 hBCondition hBLePowAux) V d.x (b ^ combinedExponent2 baseExp levelExp thirdExp) hZc
    (vecBound_mono hxb hBLePowAux) hVs hxV (pow_nonneg hBNonneg _) le_rfl
  obtain ⟨ũ, huTilde, hUTildeAct⟩ := hTildeStep.1 _ hConjDiffMem hConjUxSubLog
  rw [pow_mul_pow_eq] at huTilde
  have hBLePowTilde : b ≤ b ^ scaledExponent baseExp levelExp thirdExp :=
    hBLePowAux.trans (pow_le_pow_right₀ hb1 (by unfold scaledExponent; exact Nat.le_add_left _ _))
  have hUAux := (hAuxBound n L ℚ_[l] (padicVal l) (b ^ scaledExponent baseExp levelExp thirdExp) (withinBounds_mono4 hBCondition hBLePowTilde) V d.x (b ^ scaledExponent baseExp levelExp thirdExp) hZc
    (vecBound_mono hxb hBLePowTilde) hVs hxV (pow_nonneg hBNonneg _) le_rfl).2
  obtain ⟨-, hUTildeBound, huTildeInvMem, -, -, huTildeUnique⟩ := hUAux ũ huTilde
  obtain ⟨-, huTildeInvBound, -, -, -, -⟩ := hUAux ũ⁻¹ huTildeInvMem
  have hUTildeEq : ũ = T⁻¹ * u * T := huTildeUnique _ _ hU (by rw [hUTildeAct, add_sub_cancel])
  have hConjUPeriod : RationalPeriodMap (padicVal l) (b ^ doubleScaledExponent baseExp levelExp thirdExp) (T⁻¹ * u * T).1 :=
    matBound_of_sub_one (by rw [← hUTildeEq, doubleScaledExponent, ← pow_mul_pow_eq]; exact hUTildeBound) (one_le_pow₀ hb1)
  have hUU' : RationalPeriodMap (padicVal l) (b ^ doubleScaledExponent baseExp levelExp thirdExp) (T⁻¹ * u * T)⁻¹.1 :=
    matBound_of_sub_one (by rw [← hUTildeEq, doubleScaledExponent, ← pow_mul_pow_eq]; exact huTildeInvBound) (one_le_pow₀ hb1)
  have hfin : b ^ totalExponent2 baseExp levelExp thirdExp ≤ (l : ℝ) ^ ((4 * (levelExp + 2 * baseExp) + 2 * baseExp + totalExponent2 baseExp levelExp thirdExp) * β) := by
    rw [← hPowEqB, ← pow_mul]
    exact pow_le_pow_right₀ one_le_prime_real2 (by nlinarith [Nat.zero_le ((4 * (levelExp + 2 * baseExp) + 2 * baseExp) * β)])
  rw [heq]
  refine ⟨matBound_mono2 ?_ hfin, matBound_mono2 ?_ hfin⟩
  · rw [Units.val_mul, Units.val_mul]
    exact matBound_pow_mul hBNonneg (matBound_pow_mul hBNonneg hConjUPeriod hV1) hm1
  · have hinv : ((T⁻¹ * u * T) * (T⁻¹ * u' * T) * m)⁻¹ = m⁻¹ * (T⁻¹ * u' * T)⁻¹ * (T⁻¹ * u * T)⁻¹ := by group
    rw [hinv, Units.val_mul, Units.val_mul]
    exact matBound_pow_mono hb1 (le_of_eq (by unfold totalExponent2; ring)) (matBound_pow_mul hBNonneg (matBound_pow_mul hBNonneg hMInvPeriod hV1') hUU')
end PureShimura2.PadicLevelBounds
