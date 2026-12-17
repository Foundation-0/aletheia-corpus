/- Reading edition
Proves mixed-radix injectivity in modular arithmetic and bounds the Gram pairing between
the low-digit partition element and the digit-lifted family gather by the profile weight
sum plus an inverse power error.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.M.MixedRadixShiftedAssembly
public import P.Zeta.T.TopAndReducedModulusSizeParams
public import P.Zeta.R.ReductionGramEstimates
public import P.Zeta.G.GatheredPointGramLowerBounds
public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.G.GramBoxIdentitiesForFixedPolar
public import P.ZeroEstimates.I.IndependentBoxSumPythagoreanIdentities
public import P.ZeroEstimates.I.IndependentLiftUpdateGramBound
public import P.ZeroEstimates.S.SelectorSlotGramMomentEstimates
public import P.ZeroEstimates.A.AdaptedPathOutputGeometry
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DigitDecoupling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PartitionBound

theorem zmod_mixed_radix_injective {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
    (he : ((z.val + a * h.val : ℕ) : ZMod N) = ((z'.val + a * h'.val : ℕ) : ZMod N)) : z = z' ∧ h = h' := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have bound : ∀ (y : ZMod a) (k : ZMod M), y.val + a * k.val < a * M := fun y k => by
    have hy := ZMod.val_lt y
    have hk := ZMod.val_lt k
    calc y.val + a * k.val < a + a * k.val := by omega
      _ = a * (k.val + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hk
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (bound z h), Nat.mod_eq_of_lt (bound z' h')] at he
  have hz : z.val = z'.val := by
    have := congrArg (· % a) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt z),
      Nat.mod_eq_of_lt (ZMod.val_lt z')] at this
    exact this
  have hh : h.val = h'.val := by
    have := congrArg (· / a) he
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt z),
      Nat.div_eq_of_lt (ZMod.val_lt z'), zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ hz, ZMod.val_injective _ hh⟩

theorem upper_companion_eq (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} (Y : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain) (j : E.w.D) :
    E.upper_companion r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.galoisConjugateBasis 1).repr (lift2 (E.w.galoisConjugateBasis 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [repr_integerLift]
  exact Int.cast_natCast _

end PartitionBound

theorem gram_partition_digit_lift_le : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → GaloisWeightFamily L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (D : ∀ i, SampleDomain → ResidueVector E.w.D (E.P ^ r))
      (H : ∀ i, SampleDomain → ResidueVector E.w.D (E.complementModulus r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.SizeParams m (b i) (q i)) → (∀ i, E.SizeParams m (c i) (q i)) →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      Uniform2 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      pairing2 (E.S.reduce2 (partitionValue E.w.W (fun ω (i : ι) => D i ω))) (E.S.reduce2 (E.combinedOutput c (fun _ => E.top) (fun i => E.liftWithHighMod r (D i) (H i) E.top))) ≤ ∑ i, totalWeightSum m (c i) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cF, hF⟩ := ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds.size_params_top (L := L)
  refine ⟨k + κ + 3 + cF, ?_⟩
  intro E hE ι _ _ m r b c q _ X D G hι hr _hb hc hqCond htop hU
  classical
  have hEF : E.withinBounds cF := hE.mono (by omega)
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hOneLeZ (by omega : k + κ + 3 + cF ≠ 0)) hE.2.1
  have hZPowKappaLeT : E.Z ^ κ ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ hOneLeZ (by omega : κ ≤ k + κ + 3 + cF)) hE.2.1
  have hTPos : 0 < E.sc.T := by linarith
  set dVec : SampleDomain → (ι → ResidueVector E.w.D (E.P ^ r)) := fun ω i => D i ω with hDNe
  set gVec : SampleDomain → (ι → ResidueVector E.w.D (E.complementModulus r)) := fun ω i => G i ω with hGAux4
  set D2 : ι → SampleDomain → ResidueVector E.w.D E.top := fun i => E.liftWithHighMod r (D i) (G i) E.top with hBoundD
  set Z := pair2 dVec gVec with blockMatrix
  have hXZ : Uniform2 (pair2 (fun ω (i : ι) => X i ω) Z) := hU
  have hZU : Uniform2 Z := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_snd_of_pair hXZ
  have hSwapNondeg : Uniform2 (pair2 Z (fun ω (i : ι) => X i ω)) := Uniform2.swap hXZ
  have hNondegenerate4 : Uniform2 gVec := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_snd_of_pair hZU
  have hrLeCeilZFifth : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have hZCubeLeFifth : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ hOneLeZ (by norm_num)
    exact_mod_cast (hr.trans hZCubeLeFifth).trans (Nat.le_ceil _)
  have hN : E.top = E.P ^ r * E.complementModulus r := by
    unfold ZeroDensityData2.top ZeroDensityData2.complementModulus
    rw [← pow_add, Nat.add_sub_cancel' hrLeCeilZFifth]
  let φ : (ι → ResidueVector E.w.D (E.P ^ r)) × (ι → ResidueVector E.w.D (E.complementModulus r)) → (ι → ResidueVector E.w.D E.top) :=
    fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨d, h⟩ ⟨d', h'⟩ he
      have key : ∀ i j, d i j = d' i j ∧ h i j = h' i j := fun i j =>
        PartitionBound.zmod_mixed_radix_injective hN (congrFun (congrFun he i) j)
      simp only [Prod.mk.injEq]
      exact ⟨funext fun i => funext fun j => (key i j).1, funext fun i => funext fun j => (key i j).2⟩
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN]
      ring
  have hDTwoFactor : ∀ ω, (fun i => D2 i ω) = φ (Z ω) := by
    intro ω
    funext i j
    show (((E.upper_companion r (D i) ω j).val + E.P ^ r * (G i ω j).val : ℕ) : ZMod E.top) =
      (((D i ω j).val + E.P ^ r * (G i ω j).val : ℕ) : ZMod E.top)
    rw [PartitionBound.upper_companion_eq, ZMod.natCast_zmod_val]
  have hDetermined : determinedBy (fun ω i => D2 i ω) Z := fun ω ω' h =>
    (hDTwoFactor ω).trans ((congrArg φ h).trans (hDTwoFactor ω').symm)
  have hZDeterminedByDTwo : determinedBy Z (fun ω i => D2 i ω) := fun ω ω' h =>
    hφ.1 ((hDTwoFactor ω).symm.trans (h.trans (hDTwoFactor ω')))
  have hDTwoNondeg : Uniform2 (fun ω i => D2 i ω) := by
    have h2 := Uniform2.comp hZU (uniform_fibers_equiv (Equiv.ofBijective φ hφ))
    convert h2 using 1
    funext ω
    exact hDTwoFactor ω
  obtain ⟨hDTwoEach, hDTwoIndep⟩ := (AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := D2)).1 hDTwoNondeg
  have hOneLeUps : 1 ≤ E.Υ :=
    Nat.one_le_iff_ne_zero.2 (by unfold ZeroDensityData2.Υ; exact pow_ne_zero _ E.p.1.P.prop.ne_zero)
  have hqt : ∀ i, q i ≤ E.top := fun i => le_trans (Nat.le_mul_of_pos_right _ hOneLeUps) (htop i)
  have hft : ∀ i, E.SizeParams m (c i) E.top := fun i => by
    have hs := hqCond i
    refine (hF E hEF m r (c i) (hc i).1 (hc i).2.2.1 (hc i).2.1 (hc i).2.2.2.1 hr ⟨?_, ?_, Or.inr rfl⟩).1
    · exact hs.1.trans (by exact_mod_cast hqt i)
    · exact hs.2.1.trans (hqt i)
  have hShiftChainOfSpec : ∀ {a : GaloisWeightFamily L} {qq : ℕ}, E.SizeParams m a qq → ShiftChainCondition E.w E.sc E.depth6 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.width_params_exist, E.hAdmit, hf.2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun i => E.ℛ.evalOrZero (c i) E.top (D2 i) with hy
  have hFixed : ∀ i, Invariant2 (D2 i) (y i) := fun i => E.ℛ.fix (D2 i) (hShiftChainOfSpec (hft i)) (hft i).2.2.2.2 (hDTwoEach i)
  have hInPolar : ∀ i, InFixedPolar (y i) := fun i => E.ℛ.outputNode (D2 i) (hShiftChainOfSpec (hft i)) (hft i).2.2.2.2 (hDTwoEach i)
  set β := coneSum Finset.univ y with hβ
  set F : ι → E.w.W.M.F := fun i => partitionValue E.w.W (D2 i) with hFEq5
  have hFFixed : ∀ i, Invariant2 (D2 i) (F i) := fun i => partitionElement_fixedByStabilizer (hDTwoEach i).1
  have hFPolar : ∀ i, InFixedPolar (F i) := fun i => (ZeroEstimates.Field.Quantitative2.partition_element_output (h := E.w.toLocalExpansionData) (hDTwoEach i).1).outputNode
  have hPartSumEq : partitionValue E.w.W Z = coneSum Finset.univ F := by
    rw [AuxiliaryTheory.PrimeCoordinates.partitionElement_eq_of_refines hZDeterminedByDTwo hDetermined]
    exact (ZeroEstimates.Field.Quantitative2.finset_box_sum_partition_eq_joint E.w.toLocalExpansionData hDTwoIndep fun i => (hDTwoEach i).1).symm
  have hGramLe : pairing2 β (partitionValue E.w.W Z) ≤
      ∑ i, totalWeightSum m (c i) + (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    rw [hPartSumEq, ZetaTheory.RealizationSystem.gram_finset_box_sum hDTwoNondeg y F hInPolar hFPolar hFixed hFFixed]
    have hi : ∀ i, pairing2 (y i) (F i) ≤ totalWeightSum m (c i) + E.sc.e * E.sc.T ^ 2 := fun i => by
      have h := ZetaTheory.RealizationSystem.ReductionGramEstimates.abs_gram_gather_partition_sub_mass_le E.ℛ (by have := hE.1; omega)
        (by have := hE.1; omega) (hShiftChainOfSpec (hft i)) (hft i).2.2.2.2 (hDTwoEach i)
      linarith [(abs_le.1 h).2]
    calc ∑ i, pairing2 (y i) (F i) ≤ ∑ i, (totalWeightSum m (c i) + E.sc.e * E.sc.T ^ 2) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hHLe : ∀ i : ι, H gVec ≤ E.sc.T ^ 2 := fun i => by
    have hcard : (Fintype.card (ι → ResidueVector E.w.D (E.complementModulus r)) : ℝ) =
        ((E.complementModulus r : ℝ) ^ Fintype.card E.w.D) ^ Fintype.card ι := by
      simp [Fintype.card_fun, ZMod.card]
    rw [Uniform2.H hNondegenerate4, hcard, Real.log_pow, Real.log_pow]
    have hLevelLeTop2 : E.complementModulus r ≤ E.top := by
      unfold ZeroDensityData2.complementModulus ZeroDensityData2.top
      exact Nat.pow_le_pow_right E.p.1.P.prop.pos (Nat.sub_le _ _)
    have hLevelPos : (0 : ℝ) < E.complementModulus r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hLogLeTop : Real.log (E.complementModulus r) ≤ Real.log E.top :=
      Real.log_le_log hLevelPos (by exact_mod_cast hLevelLeTop2)
    have hLogNonneg : 0 ≤ Real.log (E.complementModulus r) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
    have hdl : (Fintype.card E.w.D : ℝ) * Real.log (E.complementModulus r) ≤ E.sc.T :=
      le_trans (mul_le_mul_of_nonneg_left hLogLeTop (by positivity)) (hft i).2.2.2.2.2
    calc (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.complementModulus r)) ≤ E.sc.T * E.sc.T :=
          mul_le_mul (hι.trans hZPowKappaLeT) hdl (by positivity) hTPos.le
      _ = E.sc.T ^ 2 := by ring
  have hGramGe : -((Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ pairing2 (partitionValue E.w.W gVec) β := by
    have h1 := ZeroEstimates.Field.Quantitative2.PlainLimit.GramEstimates2.sum_gram_le_finsetBoxSum E.w (partitionValue E.w.W gVec) Finset.univ y
    have h2 : ∀ i, -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 (partitionValue E.w.W gVec) (y i) := fun i => by
      rw [MetricCone.inner_comm]
      exact ZetaTheory.RealizationSystem.GatheredGramLowerBounds.gram_partition_lower_bound E.ℛ (by have := hE.1; omega) (hShiftChainOfSpec (hft i))
        (hft i).2.2.2.2 (hDTwoEach i) hNondegenerate4.1 (hHLe i)
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    linarith
  obtain ⟨u₁, hu₁, ho₁, huSpec, -⟩ := ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hSwapNondeg (1 : ℝ≥0)
  simp only [one_smul] at ho₁ huSpec
  have hBetaFixed : Invariant2 Z β := ZeroEstimates.Field.Quantitative2.LowerBound.MainReduction11.fixed_by_stabilizer_finset_box_sum4 E.w _ fun i _ =>
    (hFixed i).mono (fun o o' h => congrFun (hDetermined o o' h) i)
  have hFiltCond : Filtration2.CancelsOnSteps (partitionValue E.w.W Z) u₁ β := huSpec _ hBetaFixed
  have hFieldProp : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (partitionValue E.w.W Z) := ZeroEstimates.Field.Quantitative2.partition_element_output hZU.1
  have R := ZetaTheory.ImportedHeightTransferSite.reduce_preserves_cancel_gram_box E.S hFieldProp hu₁ ho₁ hFiltCond
  have hSplitAux := (ZetaTheory.ImportedHeightTransferSite.reduced_pair_eq_boxAdd_and_gram_zero E.S hZU).1
  have e1 : pairing2 (E.S.reduce2 β) (E.S.reduce2 (partitionValue E.w.W dVec)) + pairing2 (E.S.reduce2 β) (E.S.reduce2 (partitionValue E.w.W gVec)) ≤
      pairing2 β (partitionValue E.w.W Z) := by
    calc _ ≤ pairing2 (E.S.reduce2 β) (E.S.reduce2 (partitionValue E.w.W dVec) ⊞₂ E.S.reduce2 (partitionValue E.w.W gVec)) :=
          MetricCone.inner_box_left_of_compatible (E.S.reduce2 β) (E.S.reduce2 (partitionValue E.w.W dVec)) (E.S.reduce2 (partitionValue E.w.W gVec))
      _ = pairing2 (E.S.reduce2 β) (E.S.reduce2 (partitionValue E.w.W Z)) := (congrArg (pairing2 (E.S.reduce2 β)) hSplitAux).symm
      _ = pairing2 β (partitionValue E.w.W Z) := R.2.1
  have hGramLeDecomp : pairing2 (partitionValue E.w.W gVec) β ≤ pairing2 (E.S.reduce2 (partitionValue E.w.W gVec)) (E.S.reduce2 β) :=
    (AuxiliaryTheory.Filtration2.inner_le_map_and_norm_map _ _ _ _ _).1
  have e2 : -((Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ pairing2 (E.S.reduce2 β) (E.S.reduce2 (partitionValue E.w.W gVec)) := by
    rw [MetricCone.inner_comm]
    exact hGramGe.trans hGramLeDecomp
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := by linarith
  have hTPowLe : E.sc.T ^ (k + κ + 1 + 2) ≤ E.sc.T ^ E.depth6 :=
    pow_le_pow_right₀ hOneLeT (by have := hE.1; omega)
  have hbound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + κ + 1))⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.width_params_exist.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (k + κ + 1 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hTPowLe) (by positivity)
      _ = (E.sc.T ^ (k + κ + 1))⁻¹ := by
          rw [pow_add _ (k + κ + 1) 2, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (k + κ + 1))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hZPos.le hZT _)
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.tPowInvPos; positivity
  have hn : (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ (k + 1))⁻¹ := by
    calc (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ :=
          mul_le_mul hι hbound he0 (pow_pos hZPos κ).le
      _ = (E.Z ^ (k + 1))⁻¹ := by
          rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (pow_pos hZPos κ).ne', one_mul]
  have hTwoInvLe : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have hInvZLeHalf : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.hundred_le])
    have : 0 ≤ (E.Z ^ k)⁻¹ := (inv_pos.2 (pow_pos hZPos k)).le
    nlinarith
  change pairing2 (E.S.reduce2 (partitionValue E.w.W dVec)) (E.S.reduce2 β) ≤ _
  rw [MetricCone.inner_comm]
  linarith

end ZetaTheory.ZeroDensityData2.DigitDecoupling

end
