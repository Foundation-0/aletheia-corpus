/- Reading edition
Defines the moduli, height and error budgets, assembly constants, the good and bad slice
index splittings with their equivalence, and the bundled local realizability hypotheses
used for the final approximation step.
-/

module

public import P.Analytic.F.FiveModulePublicReexport
public import P.Zeta.C.CombinedBoundToWeightedApprox
public import P.Zeta.S.StageShiftExtensionOfWeights
public import P.Zeta.I.IntegralCoordinateToleranceAndEntry
public import P.Zeta.S.SaturatedLiftOverBaseField
public import P.Zeta.B.BaseUniformConeApproximation
public import P.Zeta.D.DyadicProfileSlicing
public import P.Zeta.C.ConjugateBoxPathApproximation
public import P.Zeta.C.ConjugateBoxSumApproximation
public import P.Zeta.A.ApproximationFromVanishingWeights
public import P.Zeta.E.EventualBaseMembershipAssembly
public import P.Zeta.D.DecreasingProfilesAndScalingOutput
public import P.Zeta.S.SlicedProfileFamilyAssembly
public import P.ZeroEstimates.L.LocalToGlobalApproximationDistance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def fiftyTimes (n : ℕ) : ℕ := 50 * n

def invSqrtGridCard (N n M : ℕ) : ℝ≥0 := Real.toNNReal (((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))

def liftModulus (q g : ℕ) (S : ℝ) : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * g)

def fullModulus (q g : ℕ) (S m : ℝ) : ℕ := liftModulus q g S * ⌈m⌉₊ * ⌈m⌉₊

def stageCount2 (d n : ℕ) : ℕ := d * (fiftyTimes n * (fiftyTimes n + 1) / 2 + (fiftyTimes n + 1) * n)

def heightBudget5 (d n : ℕ) (c₀ termVal S h ν auxWeight : ℝ) (eL : ℝ) : ℝ :=
  stageCount2 d n * (c₀ * termVal) + S ^ 30 + S ^ 31 +
    auxWeight * (h / c₀ * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40

def errorBudget3 (d n : ℕ) (errTerm S : ℝ) : ℝ := stageCount2 d n * (errTerm + 1 / S) + 1 / S + 1 / S + 1 / S + 1 / S

def heightConst (g : ℕ) (Θ c₀ offset16 S : ℝ) : ℝ := (2 : ℝ) ^ g / Θ * (offset16 + g * S ^ 46) / c₀

def scaledErrorBound (g : ℕ) (Θ c₀ eL S ρ : ℝ) : ℝ := 3 * ((2 : ℝ) ^ g / Θ * (eL + 3 * g / S) + 1 / S) / c₀ + ρ + 1

open Classical in
def assemblyConstant (w₀ : Setup2 L) (ϖ : 𝓞 L) : ℝ :=
  if hϖ : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧ (∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) ∧
      ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L) then
    Classical.choose (saturated_of_lift_base w₀ hϖ.1 hϖ.2.1 hϖ.2.2)
  else 0

open Classical in
def baseAssemblyConstant (w₀ : Setup2 L) (ϖ : 𝓞 L) : ℝ :=
  if hϖ : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤ ∧ ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ then
    Classical.choose (exists_uniform_primitive_element_bound w₀ hϖ.1 hϖ.2)
  else 0

abbrev GoodSliceIndex (n g : ℕ) : Type := {x : Fin (fiftyTimes n + 1) × Fin (2 ^ g) // x ∈ goodSliceSet n (fiftyTimes n) (2 ^ g) (64 * n)}

abbrev BadSliceIndex (n g : ℕ) : Type := {x : Fin (fiftyTimes n + 1) × Fin (2 ^ g) // x ∉ goodSliceSet n (fiftyTimes n) (2 ^ g) (64 * n)}

def goodSliceCard (N n M g : ℕ) : ℕ := Fintype.card ((Fin N × Fin n × Fin M) × GoodSliceIndex n g)

def badSliceCard (N n M g : ℕ) : ℕ := Fintype.card ((Fin N × Fin n × Fin M) × BadSliceIndex n g)

def goodShiftedProfiles {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) : Fin (goodSliceCard N n M g) → ℤ → ℕ := fun t k =>
  f ((Fintype.equivFin _).symm t).1.1 k - ((Fintype.equivFin _).symm t).1.2.1

def badSliceProfiles {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (η x : ℝ) : Fin (badSliceCard N n M g) → Bool → ℤ → ℕ :=
  fun t b =>
    fullSliceCount (slice (2 ^ g) (64 * n) (tiltedProfileWeights (n := n) f 1 η (fiftyTimes n) 1 ((Fintype.equivFin _).symm t).1
        (if b then ((Fintype.equivFin _).symm t).2.1.1 else Fin.rev ((Fintype.equivFin _).symm t).2.1.1))
      ((Fintype.equivFin _).symm t).2.1.2) 1 η ⌈x⌉₊

structure GridApproximationConditions (w : Setup2 L) (sc : InfiniteDepthScaling) (h : ℝ) (n N M : ℕ) (f : Fin N → ℤ → ℕ) (β₀ η : ℝ) (q g : ℕ)
    (S G : ℝ) (w₀ : Setup2 L) (ϖ : 𝓞 L) (m : ℝ) : Prop where
  host : w.toLocalExpansionData = w₀.toLocalExpansionData
  reg : w.GrowthScale sc.ω S G
  ST : S ≤ sc.T
  hErrorLe10 : sc.e ≤ S⁻¹ ^ 14
  hTauLe7 : sc.τ ≤ tau2 S
  hDLeScale : w.supportedSet ≤ sc.T
  joinShiftedUnit : UnitIntervalModel sc.ω sc.n n f β₀ h η
  hS : S ^ 12 ≤ h
  hG : h / (invSqrtGridCard N n M : ℝ) ≤ G
  card : ((N * n * M * (fiftyTimes n + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ (g + 1) ≤ S
  baseBound8 : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4)
  hTenLeG : 10 ≤ g
  eta_le : η ≤ 1 / (2 : ℝ) ^ g
  hundred_le_lam : PrimePowersSmallRelativeToModulus sc.ω S sc.n q
  hCardMulLogLe : ∀ P ∈ sc.ω.S, (Fintype.card w.D : ℝ) * Real.log (fullModulus q g S m) ≤ S
  hPrimeLowerBounds : ∀ P ∈ sc.ω.S, max (assemblyConstant w₀ ϖ) (baseAssemblyConstant w₀ ϖ) ≤ (P : ℝ) ∧ fiftyTimes n < (P : ℕ)
  hPowBoundsLeM : baseAssemblyConstant w₀ ϖ ^ fiftyTimes n * S ^ 30 ≤ m ∧ (4 : ℝ) ^ fiftyTimes n * S ^ 30 ≤ m
  gen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤
  conj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ
  node : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)

def sliceSplitEquiv (N n M g : ℕ) :
    ((Fin N × Fin n × Fin M) × Fin (fiftyTimes n + 1)) × Fin (2 ^ g) ≃ Fin (goodSliceCard N n M g) ⊕ Fin (badSliceCard N n M g) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _)
    (Equiv.sumCompl (· ∈ goodSliceSet n (fiftyTimes n) (2 ^ g) (64 * n))).symm).trans
    ((Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (Fintype.equivFin ((Fin N × Fin n × Fin M) × GoodSliceIndex n g))
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g)))))

theorem sliceSplitEquiv_of_mem {N n M g : ℕ} (y : ((Fin N × Fin n × Fin M) × Fin (fiftyTimes n + 1)) × Fin (2 ^ g))
    (hy : (y.1.2, y.2) ∈ goodSliceSet n (fiftyTimes n) (2 ^ g) (64 * n)) :
    sliceSplitEquiv N n M g y =
      Sum.inl (Fintype.equivFin ((Fin N × Fin n × Fin M) × GoodSliceIndex n g) (y.1.1, ⟨(y.1.2, y.2), hy⟩)) := by
  simp only [sliceSplitEquiv, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.sumCompl_symm_apply_of_pos (p := (· ∈ goodSliceSet n (fiftyTimes n) (2 ^ g) (64 * n))) hy,
    Equiv.prodSumDistrib_apply_left, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

theorem sliceSplitEquiv_of_not_mem {N n M g : ℕ} (y : ((Fin N × Fin n × Fin M) × Fin (fiftyTimes n + 1)) × Fin (2 ^ g))
    (hy : (y.1.2, y.2) ∉ goodSliceSet n (fiftyTimes n) (2 ^ g) (64 * n)) :
    sliceSplitEquiv N n M g y =
      Sum.inr (Fintype.equivFin ((Fin N × Fin n × Fin M) × BadSliceIndex n g) (y.1.1, ⟨(y.1.2, y.2), hy⟩)) := by
  simp only [sliceSplitEquiv, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.sumCompl_symm_apply_of_neg (p := (· ∈ goodSliceSet n (fiftyTimes n) (2 ^ g) (64 * n))) hy,
    Equiv.prodSumDistrib_apply_right, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

set_option maxHeartbeats 800000 in
open Classical in
theorem cmFieldPropertiesProof (w : Setup2 L) (sc : InfiniteDepthScaling) (h : ℝ) {n N M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η : ℝ} (q g : ℕ)
    [NeZero q] {S G : ℝ} (w₀ : Setup2 L) (ϖ : 𝓞 L) {m : ℝ}
    [NeZero (fullModulus q g S m)] (hr : GridApproximationConditions w sc h n N M f β₀ η q g S G w₀ ϖ m) (τ : L ≃ₐ[ℚ] L)
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 1 ≤ n)
    {disc termVal errTerm ν : ℝ} (hAnalytic23 : disc ≤ S ^ 7) (hErrNonneg9 : 0 ≤ errTerm) (hErrTermLeOne : errTerm ≤ 1) (hTermBound8 : 0 ≤ termVal) (hFinal8 : termVal ≤ G)
    (hν : 0 ≤ ν)
    (he : (2 : ℝ) ^ g * (errorBudget3 (Fintype.card (L ≃ₐ[ℚ] L)) n errTerm S + 3 * g / S) ≤ 1)
    (hGLarge2 : heightBudget5 (Fintype.card (L ≃ₐ[ℚ] L)) n (invSqrtGridCard N n M) termVal S h ν (assemblyConstant w₀ ϖ)
        (errorBudget3 (Fintype.card (L ≃ₐ[ℚ] L)) n errTerm S) + g * S ^ 46 ≤ G)
    (hBLeG : (2 : ℝ) ^ g / (64 * n) * (heightBudget5 (Fintype.card (L ≃ₐ[ℚ] L)) n (invSqrtGridCard N n M) termVal S h ν (assemblyConstant w₀ ϖ)
        (errorBudget3 (Fintype.card (L ≃ₐ[ℚ] L)) n errTerm S) + g * S ^ 46) ≤ G)
    (hLocal33 : ∀ P ∈ sc.ω.S, ∀ (s : ZMod ((P : ℕ) ^ sc.n))
      (E : ((Fin N × Fin n × Fin M) × Fin (fiftyTimes n + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n)),
      Uniform2 (fun o i => E i o) →
        norm2 (binomialConePoint w P sc.n (fun β i => invSqrtGridCard N n M • profileMonomialTable (n := n) f h η (fiftyTimes n) β i) (fun _ => s) E) ≤ ν)
    (sc' : InfiniteDepthScaling) (hEq15 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hT' : S ≤ sc'.T) (hOneLeE4 : sc'.e ≤ S⁻¹ ^ 14)
    (hτ' : sc'.τ ≤ tau2 S)
    (hAllAdmissible : ∀ J : ∀ α : Fin N × Fin n × Fin M, w.toBase5.VanishingWeights sc' (fullModulus q g S m)
        (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f α.1 k - α.2.1) h η),
      w.toBase5.CombinedApproxBound J disc termVal errTerm)
    (hNonzero : Nonempty (∀ α : Fin N × Fin n × Fin M, w.toBase5.VanishingWeights sc' (fullModulus q g S m)
        (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f α.1 k - α.2.1) h η)))
    (x : ℝ) (hnx : sc.n = ⌈x⌉₊)
    (J : ∀ ν : Fin (goodSliceCard N n M g) ⊕ Fin (badSliceCard N n M g),
      w.VanishingWeightsFamily sc q fun τ' => WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (ZetaTheory.combineProfiles L (goodShiftedProfiles f g) (badSliceProfiles f g η x) τ ν τ')) h η) :
    conjugateBoxSumApprox w J (S ^ 3 / invSqrtGridCard N n M)
      (heightConst g (64 * n) (invSqrtGridCard N n M)
        (heightBudget5 (Fintype.card (L ≃ₐ[ℚ] L)) n (invSqrtGridCard N n M) termVal S h ν (assemblyConstant w₀ ϖ) (errorBudget3 (Fintype.card (L ≃ₐ[ℚ] L)) n errTerm S))
        S)
      (scaledErrorBound g (64 * n) (invSqrtGridCard N n M) (errorBudget3 (Fintype.card (L ≃ₐ[ℚ] L)) n errTerm S) S
          (Real.sqrt (N * n * M * (fiftyTimes n + 1) * Fintype.card (L ≃ₐ[ℚ] L) * 4 * n)) /
        Real.sqrt (goodSliceCard N n M g + badSliceCard N n M g)) := by
  classical
  obtain ⟨hShiftAux, hEta, hFirstEstimate, hSecondEstimate2, hBetaBound9, hβ₀, hLower, hUpperBound21⟩ := hr.joinShiftedUnit
  have hHundredLeS : (100 : ℝ) ≤ S := hr.reg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hOneDivSNonneg : (0 : ℝ) ≤ 1 / S := div_nonneg zero_le_one hS0.le
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.weightSum3]; norm_num)
  have hCardDEqAut : Fintype.card w.D = Fintype.card (L ≃ₐ[ℚ] L) := by
    rw [← Nat.card_eq_fintype_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis w.b]
  have hOneLeAutCard : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hNodeChoiceEq : assemblyConstant w₀ ϖ = Classical.choose (saturated_of_lift_base w₀ hr.gen hr.conj hr.node) := by
    rw [assemblyConstant, dif_pos ⟨hr.gen, hr.conj, hr.node⟩]
  have hGenChoiceEq : baseAssemblyConstant w₀ ϖ = Classical.choose (exists_uniform_primitive_element_bound w₀ hr.gen hr.conj) := by
    rw [baseAssemblyConstant, dif_pos ⟨hr.gen, hr.conj⟩]
  have hNodeChoiceNonneg : 0 ≤ assemblyConstant w₀ ϖ := by rw [hNodeChoiceEq]; exact (Classical.choose_spec (saturated_of_lift_base w₀ hr.gen hr.conj hr.node)).1.le
  have h3 : fullModulus q g S m ≠ 0 := NeZero.ne _
  have h1 : liftModulus q g S ≠ 0 := fun h0 => h3 (by simp [fullModulus, h0])
  have hm0 : ⌈m⌉₊ ≠ 0 := fun h0 => h3 (by simp [fullModulus, h0])
  haveI : NeZero (liftModulus q g S) := ⟨h1⟩
  haveI : NeZero ⌈m⌉₊ := ⟨hm0⟩
  haveI : NeZero (q * ⌈S ^ 20⌉₊ ^ (2 * g)) := ⟨h1⟩
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hc1 : (1 : ℝ) ≤ (⌈S ^ 20⌉₊ : ℝ) ^ (2 * g) :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h0 => h1 (by simp [liftModulus, h0, zero_pow (show 2 * g ≠ 0 by have := hr.hTenLeG; omega)])))
  have hm1 : (1 : ℝ) ≤ (⌈m⌉₊ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  have hScaledQCastEq : ((liftModulus q g S : ℕ) : ℝ) = q * (⌈S ^ 20⌉₊ : ℝ) ^ (2 * g) := by simp [liftModulus]
  have hCardEq14 : ((fullModulus q g S m : ℕ) : ℝ) = (liftModulus q g S : ℝ) * ⌈m⌉₊ * ⌈m⌉₊ := by simp [fullModulus]
  have hqLeScaled : (q : ℝ) ≤ liftModulus q g S := by rw [hScaledQCastEq]; nlinarith
  have hScaledQLeBound : (liftModulus q g S : ℝ) ≤ fullModulus q g S m := by
    rw [hCardEq14]; have : (0 : ℝ) ≤ liftModulus q g S := Nat.cast_nonneg _; nlinarith [mul_le_mul hm1 hm1 zero_le_one (by linarith)]
  have hPZeroSpec := hr.hCardMulLogLe P₀ hP₀
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by rw [hCardDEqAut]; exact_mod_cast hOneLeAutCard
  have hLogBoundLeS : Real.log (fullModulus q g S m) ≤ S := by
    have : 0 ≤ Real.log (fullModulus q g S m) := Real.log_nonneg (by linarith)
    nlinarith
  have hCardDLogScaledQLeS : (Fintype.card w.D : ℝ) * Real.log (liftModulus q g S) ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hScaledQLeBound) (by linarith)) hPZeroSpec
  have hFourSPowTwentyLeEighty : 4 * S ^ 20 ≤ S ^ 80 := by
    have : (4 : ℝ) ≤ S ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hHundredLeS 60)
    have hSPowTwentyNonneg : 0 ≤ S ^ 20 := by positivity
    calc 4 * S ^ 20 ≤ S ^ 60 * S ^ 20 := mul_le_mul_of_nonneg_right this hSPowTwentyNonneg
      _ = S ^ 80 := by ring
  have hScaledQCondition : PrimePowersSmallRelativeToModulus sc.ω S sc.n (liftModulus q g S) := fun P hP => le_trans (hr.hundred_le_lam P hP) hqLeScaled
  have hPrimePowMulBound : ∀ P ∈ sc.ω.S, 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 ≤ fullModulus q g S m := by
    intro P hP
    have hPPowNonneg : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have := hr.hundred_le_lam P hP
    calc 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 = ((P : ℕ) : ℝ) ^ sc.n * (4 * S ^ 20) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * S ^ 80 := mul_le_mul_of_nonneg_left hFourSPowTwentyLeEighty hPPowNonneg
      _ ≤ q := this
      _ ≤ liftModulus q g S := hqLeScaled
      _ ≤ fullModulus q g S m := hScaledQLeBound
  have hOneLeProductCast : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos hN hn) hM)
  have hWeightEq8 : ((invSqrtGridCard N n M : ℝ≥0) : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hWidthDenomPos : 0 < invSqrtGridCard N n M := by
    have : (0 : ℝ) < (invSqrtGridCard N n M : ℝ) := by rw [hWeightEq8]; exact Real.rpow_pos_of_pos (by linarith) _
    exact_mod_cast this
  have hWeightLeOne3 : invSqrtGridCard N n M ≤ 1 := by
    have : (invSqrtGridCard N n M : ℝ) ≤ 1 := by
      rw [hWeightEq8]; exact Real.rpow_le_one_of_one_le_of_nonpos hOneLeProductCast (by norm_num)
    exact_mod_cast this
  have hWeightInvLe : (invSqrtGridCard N n M : ℝ)⁻¹ ≤ ((N * n * M : ℕ) : ℝ) := by
    rw [hWeightEq8, ← Real.rpow_neg (by linarith), neg_neg]
    calc ((N * n * M : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hOneLeProductCast (by norm_num)
      _ = _ := Real.rpow_one _
  have hX : ((N * n * M * (fiftyTimes n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * (2 ^ g * 2 ^ (g + 1)) ≤ S := by
    have e : ((N * n * M * (fiftyTimes n + 1) * 2 ^ g * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) =
        ((N * n * M * (fiftyTimes n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ g := by push_cast; ring
    have := hr.card
    rw [e] at this
    calc _ = ((N * n * M * (fiftyTimes n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 2 ^ g * 2 ^ (g + 1) := by ring
      _ ≤ S := this
  have hgg : (26 : ℝ) ≤ 2 ^ g * 2 ^ (g + 1) := by
    have a : (2 : ℝ) ^ 10 ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hr.hTenLeG
    have b : (1 : ℝ) ≤ 2 ^ (g + 1) := one_le_pow₀ (by norm_num)
    calc (26 : ℝ) ≤ 2 ^ 10 * 1 := by norm_num
      _ ≤ 2 ^ g * 2 ^ (g + 1) := mul_le_mul a b (by norm_num) (by positivity)
  have hRowProductNonneg : (0 : ℝ) ≤ ((N * n * M * (fiftyTimes n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hRowProductMulLeS : ((N * n * M * (fiftyTimes n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) * 26 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left hgg hRowProductNonneg) hX
  have hRowProductLeS : ((N * n * M * (fiftyTimes n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) ≤ S :=
    le_trans (le_mul_of_one_le_right hRowProductNonneg (by norm_num)) hRowProductMulLeS
  have hNnMLe : ((N * n * M : ℕ) : ℝ) ≤ ((N * n * M * (fiftyTimes n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity) |>.trans' (Nat.le_mul_of_pos_right _ (by omega))
  have hCardDRowCountEq : ((Fintype.card w.D * (fiftyTimes n * (fiftyTimes n + 1) / 2 + (fiftyTimes n + 1) * n) : ℕ) : ℝ) =
      (stageCount2 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) := by rw [hCardDEqAut]; rfl
  have hCountCastNonneg : (0 : ℝ) ≤ stageCount2 (Fintype.card (L ≃ₐ[ℚ] L)) n := Nat.cast_nonneg _
  have hWeightPosReal : (0 : ℝ) < (invSqrtGridCard N n M : ℝ) := hWidthDenomPos
  have h2g : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have hRatioNonneg10 : (0 : ℝ) ≤ 3 * g / S := by positivity
  have hMulSumNonneg := mul_nonneg hCountCastNonneg (add_nonneg hErrNonneg9 hOneDivSNonneg)
  have hErrorBoundNonneg : 0 ≤ errorBudget3 (Fintype.card (L ≃ₐ[ℚ] L)) n errTerm S := by unfold errorBudget3; linarith
  have hErrorBoundLeOne : errorBudget3 (Fintype.card (L ≃ₐ[ℚ] L)) n errTerm S ≤ 1 := by
    linarith [mul_nonneg (sub_nonneg.2 h2g) (add_nonneg hErrorBoundNonneg hRatioNonneg10)]
  have hLogWidthRatioNonneg : 0 ≤ Real.log (2 * h * S ^ 5 / (invSqrtGridCard N n M : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hWeightPosReal]
    have hOneLeSFifth : (1 : ℝ) ≤ S ^ 5 := one_le_pow₀ (by linarith)
    have := mul_le_mul hLower hOneLeSFifth zero_le_one (by linarith)
    have hWeightLeOneReal : (invSqrtGridCard N n M : ℝ) ≤ 1 := by exact_mod_cast hWeightLeOne3
    linarith
  have hsq : (ν + 3 * ((stageCount2 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (errTerm + 1 / S) + 1 / S + 1 / S) + 2) ^ 2 ≤
      (ν + 3 * errorBudget3 (Fintype.card (L ≃ₐ[ℚ] L)) n errTerm S + 2) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by unfold errorBudget3; linarith) 2
  have hMulLe30 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsq
    (div_nonneg hShiftAux.le hWeightPosReal.le)) (le_refl (S ^ 5 * Real.log (2 * h * S ^ 5 / (invSqrtGridCard N n M : ℝ))))) hNodeChoiceNonneg
  have hWeightedSumNonneg : 0 ≤ assemblyConstant w₀ ϖ * (h / (invSqrtGridCard N n M : ℝ) * (ν + 3 * errorBudget3 (Fintype.card (L ≃ₐ[ℚ] L)) n errTerm S + 2) ^ 2 +
      S ^ 5 * Real.log (2 * h * S ^ 5 / (invSqrtGridCard N n M : ℝ))) :=
    mul_nonneg hNodeChoiceNonneg (add_nonneg (mul_nonneg (div_nonneg hShiftAux.le hWeightPosReal.le) (sq_nonneg _))
      (mul_nonneg (by positivity) hLogWidthRatioNonneg))
  have hSPowThirtyOneNonneg : 0 ≤ S ^ 31 := by positivity
  have hSPowFortyNonneg : 0 ≤ S ^ 40 := by positivity
  have hGS46Nonneg : 0 ≤ (g : ℝ) * S ^ 46 := by positivity
  have hLeGUnfold := hGLarge2
  unfold heightBudget5 at hLeGUnfold
  have hfe : (stageCount2 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (errTerm + 1 / S) + 1 / S + 3 / S ≤ 1 := by
    have := hErrorBoundLeOne; unfold errorBudget3 at this
    have h3 : (3 : ℝ) / S = 1 / S + 1 / S + 1 / S := by ring
    linarith
  haveI : Nonempty w.D := Fintype.card_pos_iff.1 (by rw [hCardDEqAut]; exact hOneLeAutCard)
  have hQ := SliceAssembly.hasApprox_of_vanishing_weights (w := w.toBase5) (k := n) (r := fiftyTimes n) (D := w.D) (q := fullModulus q g S m)
    hr.reg.1 hr.ST hr.hErrorLe10 hr.hTauLe7 hN hM hn rfl f hr.joinShiftedUnit (by rw [hCardDEqAut]; exact hRowProductMulLeS) hLogBoundLeS hPrimePowMulBound hWeightEq8
    sc' hEq15 hn' hT' hOneLeE4 hτ' hAnalytic23 hErrNonneg9 hErrTermLeOne hTermBound8 hFinal8 (by rw [hCardDRowCountEq]; linarith)
    (by rw [hCardDRowCountEq]; unfold errorBudget3 at hErrorBoundLeOne; linarith) hAllAdmissible hNonzero
  have hF := SliceAssembly.eventual_base_mem w₀ hr.gen hr.conj hr.node w hr.host hr.reg (k := n) (r := fiftyTimes n) f h η hWidthDenomPos hWeightLeOne3
    (fun P hP => by rw [← hNodeChoiceEq, ← hGenChoiceEq]; exact hr.hPrimeLowerBounds P hP)
    (by have := hRowProductLeS; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast at this ⊢; linarith)
    hr.joinShiftedUnit hr.hS hr.hG (q₁ := liftModulus q g S) (m := ⌈m⌉₊)
    (by rw [← hGenChoiceEq]; exact hr.hPowBoundsLeM.1.trans (Nat.le_ceil m)) (hr.hPowBoundsLeM.2.trans (Nat.le_ceil m)) hScaledQCondition
    (by have := hPZeroSpec; rw [hCardEq14] at this; exact_mod_cast this)
    (by rw [hCardDRowCountEq]; linarith [mul_nonneg hCountCastNonneg (mul_nonneg hWeightPosReal.le hTermBound8), pow_nonneg hS0.le 30]) (by rw [hCardDRowCountEq]; linarith) hν
    (by rw [hCardDRowCountEq]; exact hfe) (by rw [hCardDRowCountEq, ← hNodeChoiceEq]; exact le_trans (add_le_add (add_le_add le_rfl hMulLe30) le_rfl) (le_trans (le_add_of_nonneg_right hGS46Nonneg) hLeGUnfold)) hLocal33 hQ τ
  rw [hCardDRowCountEq, ← hNodeChoiceEq, show (stageCount2 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℝ) * (errTerm + 1 / S) + 1 / S + 3 / S =
      errorBudget3 (Fintype.card (L ≃ₐ[ℚ] L)) n errTerm S by unfold errorBudget3; ring] at hF
  have hcard0 : (0 : ℝ) < (goodSliceCard N n M g : ℝ) + badSliceCard N n M g := by
    have h0 : 0 < goodSliceCard N n M g + badSliceCard N n M g := by
      have := Fintype.card_pos_iff.2 ⟨(sliceSplitEquiv N n M g) ((⟨⟨0, hN⟩, ⟨0, hn⟩, ⟨0, hM⟩⟩, 0), ⟨0, by positivity⟩)⟩
      simpa [Fintype.card_sum] using this
    exact_mod_cast h0
  unfold conjugateBoxSumApprox
  intro X hX
  have hfin : ((Fintype.card (Fin (goodSliceCard N n M g) ⊕ Fin (badSliceCard N n M g)) : ℕ) : ℝ) =
      goodSliceCard N n M g + badSliceCard N n M g := by simp [Fintype.card_sum]
  rw [hfin, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.2 hcard0)]
  refine ZeroEstimates.Field.Quantitative2.Setup2.PathApproximation.mono (h := SliceAssembly.outputMatrix (k := n) (r := fiftyTimes n) hr.reg hr.hDLeScale hr.ST hr.hErrorLe10 hr.hTauLe7 hN hM hn rfl hr.baseBound8 hr.card f hr.joinShiftedUnit
    hWidthDenomPos hWeightLeOne3 (hWeightInvLe.trans (hNnMLe.trans hRowProductLeS)) hr.hundred_le_lam
    (by have := hCardDLogScaledQLeS; rw [hScaledQCastEq] at this; exact_mod_cast this) hErrorBoundNonneg he (by linarith)
    (le_trans (mul_le_mul_of_nonneg_left (by unfold heightBudget5; linarith) (by positivity)) hBLeG) τ hF (sliceSplitEquiv N n M g) J
    (Real.sqrt_nonneg _) (fun P hP => ?_) X hX) (hR := le_rfl) (hB := ?_) (he := le_rfl)
  · rw [Real.sq_sqrt (by positivity), ← Equiv.sum_comp ((sliceSplitEquiv N n M g).prodCongr (Equiv.refl (L ≃ₐ[ℚ] L)))]
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Equiv.symm_apply_apply]
    exact SliceAssembly.sliced_profile_assembly (k := n) (r := fiftyTimes n) f hBetaBound9 hβ₀ hShiftAux hEta rfl hn (by positivity)
      (by exact_mod_cast hr.eta_le) (P : ℕ) sc.n hSecondEstimate2 τ
      (fun y τ' => WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (ZetaTheory.combineProfiles L (goodShiftedProfiles f g) (badSliceProfiles f g η x) τ ((sliceSplitEquiv N n M g) y) τ')) h η)
      (fun y hy => by simp only [sliceSplitEquiv_of_mem y hy, ZetaTheory.combineProfiles, ↓reduceIte]; unfold goodShiftedProfiles profile2; simp)
      (fun y τ' hy hNonzero => by simp [sliceSplitEquiv_of_mem y hy, ZetaTheory.combineProfiles, hNonzero])
      (fun y τ' hy => by rw [sliced_grid_profile_level_count (η := η) f hShiftAux, hnx]; simp [sliceSplitEquiv_of_not_mem y hy, ZetaTheory.combineProfiles, badSliceProfiles])
  · unfold heightConst
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by unfold heightBudget5; linarith) (by positivity))
      hWeightPosReal.le

end ZetaTheory.GridApproximation
