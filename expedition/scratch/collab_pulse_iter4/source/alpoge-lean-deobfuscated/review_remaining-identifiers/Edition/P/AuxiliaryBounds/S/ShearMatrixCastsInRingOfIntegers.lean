/- Reading edition
Identifies integer unipotent shear matrices cast into a ring with their images from the
ring of integers, supporting an energy estimate for measurable profiles at good primes.
-/

module
public import P.AuxiliaryBounds.W.WindowCutoffAndShavingIntegrals
public import P.AuxiliaryBounds.F.FirstDigitEquivalenceAndShears
public import P.AuxiliaryBounds.R.ReducedProfileGramSumEstimate
public import P.AuxiliaryBounds.N.NumberFieldReductionRenamingInvariance
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.R.ReductionOfIntegerStepsAndJets
public import P.AuxiliaryBounds.G.GenericFibreDegreeEstimates
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.AuxiliaryBounds.P.PairedFamilyBoxOrderLemmas
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.AuxiliaryBounds.T.ThreePointChartDataAtSix

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem intMatrixCast_shear_eq_map {K : Type} [CommRing K] (ι : 𝓞 L →+* K) (v : ℕ) :
    intMatrixCast K !![1, ((v : ℕ) : ℤ); 0, 1] = (!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)).map ι := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [intMatrixCast]

private theorem toF_shear_eq_intMatrixCast (v : ℕ) :
    toF (𝔽 := L) (!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) =
      intMatrixCast L !![1, ((v : ℕ) : ℤ); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [intMatrixCast, toF]

theorem generic_fiber_dist_sq_le_integral_bound (w : Setup2 L) {β : L ≃ₐ[ℚ] L} {P : Nat.Primes} (hP : P ∈ w.SubFamily) {k : ℕ} (hk : 3 ≤ k)
    (hKLeP2 : k ≤ (P : ℕ))
    {f : ℝ → ℝ≥0} (hfm : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (hTwiceLLtP : 2 * l < P)
    (hPowLe49 : 4 * k * l * √(Real.log P) / P ≤ 1)
    {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : SampleDomain → ResidueVector w.D q₀} {Y : SampleDomain → ResidueVector w.D q'} (hX : Loc X) (hY : Loc Y)
    {τ f₀ : ℝ} (hf₀ : 0 ≤ f₀) {y : w.W.M.F}
    (hy : ∀ E : SampleDomain → ZMod ((P : ℕ) ^ 1), w.nearResidues P 1 τ E (w.galoisIntegerLift β X) →
      dist (w.reduce2 P y) (w.toBase5.digitCone P (fun μ => f μ / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E)) ≤ f₀)
    {z : w.W.M.F} (hz : dist z (l.toNNReal • y) ≤ 2)
    (g : Fin k → RenamingGroup) (hg : ∀ v : Fin k, rename2 (g v) X = w.shiftByIntegralVector β X fun o => -((v : ℕ) : 𝓞 L) * w.galoisIntegerLift β Y o)
    (E : w.ExpansionData k) (hZEq13 : ∀ v, E.z v = g v • z) (hLiftEq21 : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {R : ℕ} (hRConst : ∀ v, E.R v = R) {Q : ℕ} (hQ : 1 ≤ Q)
    (hReductions2 : ∀ E' : LocalModels.Data2 (w.A.res P).M k, E.IsReduction (w.primePoint P hP) E' →
      dist (w.reduce2 P ((E.h w.W.mass).eval2 (((Q : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).eval2 (((Q : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.reduce2 P ((E.h w.W.mass).eval2 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P).mass).eval2 (((-((v : ℕ) : ℤ) : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P))) ≤ 1)
    {E₁ E₂ : SampleDomain → ZMod ((P : ℕ) ^ 1)} (hE : Uniform2 (pair2 E₁ E₂))
    (hShifted2 : ∀ v : ℕ, v < k → w.nearResidues P 1 τ (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
      (w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => -(v : 𝓞 L) * w.galoisIntegerLift β Y o))) :
    dist (w.reduce2 P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.eval2 (((Q : ℤ) : L), ((1 : ℤ) : L))).center2))
        (w.toBase5.digitCone P (fun μ => reduceProfile k f μ / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E₁) ⊞₂
          w.toBase5.digitCone P (fun μ => (f μ - reduceProfile k f μ) / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E₂)) ≤ f₀ + 4 / l ∧
      ∑ v, pairing2 (E.z v) (E.supportFiltration.eval2 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))) -
          norm2 (E.eval2 (((Q : ℤ) : L), ((1 : ℤ) : L))) ^ 2 ≤
        k * (2 * (∫ μ, (reduceProfile k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by
  classical
  have hDecompEq : ∀ x : w.W.M.F, w.reduce2 P x = (w.res (w.primePoint P hP)).restrictValue x := fun x => by
    simp only [Setup2.reduce2, dif_pos hP]; rfl

  have hDecompSmul : ∀ (t : ℝ≥0) (x : w.W.M.F), w.reduce2 P (t • x) = t • w.reduce2 P x := fun t x => by
    rw [hDecompEq, hDecompEq]; exact (w.res (w.primePoint P hP)).reduce_smul t x
  have hDecompCentered : ∀ x : w.W.M.F, w.reduce2 P x.center2 = (w.reduce2 P x).center2 := fun x => by
    rw [hDecompEq, hDecompEq]; exact (w.res (w.primePoint P hP)).reduce_centered x
  have hDecompLipschitz : ∀ x x' : w.W.M.F, dist (w.reduce2 P x) (w.reduce2 P x') ≤ dist x x' := fun x x' => by
    rw [hDecompEq, hDecompEq]; exact (w.res (w.primePoint P hP)).reduceFiltration_dist_le x x'
  have hGramMono : ∀ x x' : w.W.M.F, pairing2 x x' ≤ pairing2 (w.reduce2 P x) (w.reduce2 P x') := fun x x' => by
    rw [hDecompEq, hDecompEq]; exact (w.res (w.primePoint P hP)).inner_le_inner_reduce x x'
  have hNormDecomp : ∀ x : w.W.M.F, norm2 (w.reduce2 P x) = norm2 x := fun x => by
    rw [hDecompEq]; exact ((w.res (w.primePoint P hP)).degree_reduce x).2
  set c := w.toBase5.core P
  set D := w.toBase5.digits P
  set F : ℝ → ℝ≥0 := cut2 P f with hFEq5
  have hSetEqIoo : AuxiliaryTheory.CoordinateModels.admissibleInterval (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.uniform_zilber_pink_of_reduction.1 P
  have hlPos : (0 : ℝ) < l := by linarith
  have hCoeToNNRealL : ((l.toNNReal : ℝ≥0) : ℝ) = l := Real.coe_toNNReal _ hlPos.le
  have hFLeSmallF : ∀ μ, F μ ≤ f μ := fun μ => Set.indicator_le_self _ _ μ
  have hFMeasurable : Measurable F := measurable_cut_out_in_weight hSetEqIoo hfm
  have hFLeL : ∀ μ, (F μ : ℝ) ≤ l := fun μ => le_trans (by exact_mod_cast hFLeSmallF μ) (hfl μ)
  have hFLeMu : ∀ μ, 0 ≤ μ → (F μ : ℝ) ≤ μ := fun μ h => le_trans (by exact_mod_cast hFLeSmallF μ) (hfμ μ h)
  have hFs : ∀ μ, F μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ h =>
    hsupp μ fun h0 => h (le_antisymm (h0 ▸ hFLeSmallF μ) bot_le)
  have hFLeToNNReal : ∀ μ, F μ ≤ l.toNNReal := fun μ => by
    rw [← NNReal.coe_le_coe, hCoeToNNRealL]; exact hFLeL μ
  have hFAdmissible : isAdmissibleWeight (P : ℕ) F := admissible_weight_of_measurable_bounded hFMeasurable hFLeToNNReal
  have hApproxAdmissible : isAdmissibleWeight (P : ℕ) (reduceProfile k F) :=
    admissible_weight_of_measurable_bounded (measurable_shaveStep k hFMeasurable) fun μ => le_trans (shaveStep_le k F μ) (hFLeToNNReal μ)
  have hDiffAdmissible : isAdmissibleWeight (P : ℕ) (F - reduceProfile k F) :=
    admissible_weight_of_measurable_bounded (hFMeasurable.sub (measurable_shaveStep k hFMeasurable)) fun μ => le_trans tsub_le_self (hFLeToNNReal μ)
  set e₁ : SampleDomain → ZMod (P : ℕ) := fun ω => slotCompression (P : ℕ) 0 (E₁ ω) - (Q : ZMod (P : ℕ)) * slotCompression (P : ℕ) 0 (E₂ ω)
  set e₂ : SampleDomain → ZMod (P : ℕ) := slotCompression (P : ℕ) 0 ∘ E₂
  have hd : Uniform2 (pair2 (slotCompression (P : ℕ) 0 ∘ E₁) e₂) := nondegenerate_digit_comp2 hE
  have he : Uniform2 (pair2 e₁ e₂) := nondegenerate_update_unimodular hd _
  have hint' : ∀ v, LocalModels.IsIntegerStep (w.reduce2 P (E.z v)) R := fun v => by
    rw [hDecompEq]; exact (w.res (w.primePoint P hP)).isIntegerStep_reduce (hRConst v ▸ E.int v)
  set E' : LocalModels.Data2 (w.A.res P).M k :=
    Branch2.chartData (Branch2.branch_space_injective (algClosureZMod P) (P : ℕ) hKLeP2) (fun v => w.reduce2 P (E.z v)) R hint'
  have hActivePair : E.IsReduction (w.primePoint P hP) E' := by
    refine ⟨fun v => ?_, fun v => hDecompEq _, funext fun v => (hRConst v).symm⟩
    show intMatrixCast (algClosureZMod P) !![1, ((v : ℕ) : ℤ); 0, 1] = (E.mappedLift v).map (w.primePoint P hP).1.ι
    rw [hLiftEq21 v]
    exact intMatrixCast_shear_eq_map _ v
  have hGDef : ∀ v, E'.g v = intMatrixCast _ !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  obtain ⟨goodData, hGoodSpec⟩ := hReductions2 E' hActivePair
  have hloc : ∀ v : ℕ, Loc (w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => -(v : 𝓞 L) * w.galoisIntegerLift β Y o)) := fun v =>
    (hX.pair2 hY).comp (fun x : ResidueVector w.D q₀ × ResidueVector w.D q' =>
      lift2 (w.galoisConjugateBasis β) (shiftByElement (w.galoisConjugateBasis β) x.1 (-(v : 𝓞 L) * lift2 (w.galoisConjugateBasis β) x.2)))
  have hDistBound : ∀ v : Fin k, dist (E'.z v) (c.shiftIncrement (D.digitCone F fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) ≤
      l * f₀ + 2 := by
    intro v
    set shiftedCombo : SampleDomain → ZMod ((P : ℕ) ^ 1) := fun o => E₁ o - ((Q + (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o
    have hSliceGood := hShifted2 v v.2
    have hCombEq : (fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω) = slotCompression (P : ℕ) 0 ∘ shiftedCombo := by
      funext ω
      simp only [e₁, e₂, shiftedCombo, Function.comp, slot_zero_sub_natCast_mul]
      push_cast
      ring
    have hCompNondeg : Uniform2 (slotCompression (P : ℕ) 0 ∘ shiftedCombo) := nondegenerate_slot_pair hSliceGood.1
    have hTwistInv : w.nearResidues P 1 τ (rename2 (g v)⁻¹ shiftedCombo) (w.galoisIntegerLift β X) := by
      have h1 := hSliceGood.rename2 (hloc v) (g v)⁻¹
      have h2 : rename2 (g v)⁻¹ (w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => -((v : ℕ) : 𝓞 L) * w.galoisIntegerLift β Y o)) = w.galoisIntegerLift β X := by
        rw [← hg v]
        funext ω
        simp only [rename2, Setup2.galoisIntegerLift, Function.comp_apply, InvMemClass.coe_inv, Equiv.Perm.inv_def,
          Equiv.symm_symm, Equiv.symm_apply_apply]
      rwa [h2] at h1
    have hFieldEq : w.toBase5.digitCone P f (slotCompression (P : ℕ) 0 ∘ rename2 (g v)⁻¹ shiftedCombo) =
        l.toNNReal • w.toBase5.digitCone P (fun μ => f μ / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ rename2 (g v)⁻¹ shiftedCombo) := by
      have hU : Uniform2 (slotCompression (P : ℕ) 0 ∘ rename2 (g v)⁻¹ shiftedCombo) := nondegenerate_slot_pair hTwistInv.1
      unfold ZeroEstimates.Setup2.digitCone
      rw [cut_out_in_weight_div_const, D.smul hFAdmissible hU, c.shift_increment_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [hCombEq]
    show dist (w.reduce2 P (E.z v)) (w.toBase5.digitCone P f (slotCompression (P : ℕ) 0 ∘ shiftedCombo)) ≤ l * f₀ + 2
    rw [hZEq13 v]
    rw [w.dist_smul_weighted_support_eq P hP (g v) z hFAdmissible hCompNondeg]
    calc dist (w.reduce2 P z) (w.toBase5.digitCone P f (slotCompression (P : ℕ) 0 ∘ rename2 (g v)⁻¹ shiftedCombo))
        ≤ dist (w.reduce2 P z) (w.reduce2 P (l.toNNReal • y)) +
            dist (w.reduce2 P (l.toNNReal • y)) (w.toBase5.digitCone P f (slotCompression (P : ℕ) 0 ∘ rename2 (g v)⁻¹ shiftedCombo)) :=
          dist_triangle _ _ _
      _ ≤ 2 + l * f₀ := by
          gcongr
          · exact le_trans (hDecompLipschitz z _) hz
          · rw [hDecompSmul, hFieldEq]
            refine (le_of_eq (MetricCone.dist_smul_smul ..)).trans ?_
            rw [hCoeToNNRealL]
            exact mul_le_mul_of_nonneg_left (hy _ hTwistInv) hlPos.le
      _ = l * f₀ + 2 := by ring
  have hδ : 0 ≤ l * f₀ + 2 := by positivity
  have hf2 := log_integral_cut_out_sq_le hSetEqIoo hfm hl hfl hfμ hsupp
  set h : ℤ → (w.A.res P).M.F := fun s => w.reduce2 P ((E.h w.W.mass).eval2 (((s : ℤ) : L), ((1 : ℤ) : L)))
    with hDef2
  have hQ' : dist (h Q) ((E'.h (w.A.res P).mass).eval2 (((Q : ℤ) : algClosureZMod P), 1)) ≤ 1 := by
    simpa [h] using goodData
  have hv' : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ)))
      ((E'.h (w.A.res P).mass).eval2 (((-((v : ℕ) : ℤ) : ℤ) : algClosureZMod P), 1)) ≤ 1 := fun v => by
    simpa [h] using hGoodSpec v
  obtain ⟨hA, hB⟩ := gram_sum_sub_norm_sq_le_profile_error c D hk hKLeP2 hFAdmissible hl hδ hFLeL hFLeMu hFs hf2 hPowLe49 he (fun v => E'.z v) E' rfl
    hGDef hDistBound (Q : ℤ) h hQ' hv'
  have hoff : E.IsAdapted (((Q : ℤ) : L), ((1 : ℤ) : L)) := by
    refine Branch2.is_adapted_of_cast_add_ne_zero E.toData2 (fun v => ?_) (Q := (Q : ℤ)) (fun v => ?_)
    · rw [E.cast v, hLiftEq21 v]
      exact toF_shear_eq_intMatrixCast v
    · have : (0 : ℤ) < (Q : ℤ) + ((v : ℕ) : ℤ) := by omega
      exact_mod_cast this.ne'
  have hDecompFiber : w.reduce2 P (E.eval2 (((Q : ℤ) : L), ((1 : ℤ) : L))) = h Q := by
    simp only [h]
    rw [show (E.h w.W.mass) = E.supportFiltration from rfl, LocalModels.Data2.supportFiltration_eval_of_adapted _ hoff]
  have hE1Nondeg : Uniform2 E₁ := nondegenerate_fst_of_pair hE
  have hE2Nondeg : Uniform2 E₂ := nondegenerate_snd_of_pair hE
  refine ⟨?_, ?_⟩
  · have hQMem : (Q : ℤ) ∈ insert (Q : ℤ) ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
      Finset.mem_insert_self _ _
    have hA1 := hA (Q : ℤ) hQMem
    have hQCombEq : (fun ω => e₁ ω + (((Q : ℤ) : ℤ) : ZMod (P : ℕ)) * e₂ ω) = slotCompression (P : ℕ) 0 ∘ E₁ := by
      funext ω
      simp only [e₁, e₂, Function.comp, Int.cast_natCast]
      ring
    rw [hQCombEq] at hA1
    set T' := c.shiftIncrement (D.digitCone (reduceProfile k F) (slotCompression (P : ℕ) 0 ∘ E₁) ⊞₂ D.digitCone (F - reduceProfile k F) e₂) with hTPrimeDef
    have hc1 : cut2 (P : ℕ) (reduceProfile k f) = reduceProfile k F := by
      simp only [F, cut2, shave_step_indicator]
    have hCutOutEq : cut2 (P : ℕ) (fun μ => f μ - reduceProfile k f μ) = F - reduceProfile k F := by
      funext μ
      simp only [F, cut2, shave_step_indicator, Pi.sub_apply]
      by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval (P : ℕ)
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    have hT : w.toBase5.digitCone P (fun μ => reduceProfile k f μ / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E₁) ⊞₂
        w.toBase5.digitCone P (fun μ => (f μ - reduceProfile k f μ) / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E₂) = l.toNNReal⁻¹ • T' := by
      unfold ZeroEstimates.Setup2.digitCone
      rw [cut_out_in_weight_div_const, cut_out_in_weight_div_const, hc1, hCutOutEq, D.smul hApproxAdmissible (nondegenerate_slot_pair hE1Nondeg), D.smul hDiffAdmissible (nondegenerate_slot_pair hE2Nondeg), c.shift_increment_smul,
        c.shift_increment_smul, hTPrimeDef, c.shift_increment_box, MetricCone.smul_box]
    have : c.W'.IsDense := c.dense
    have hFirstMomentZero : T'.mean2 = 0 := by
      rw [hTPrimeDef, (c.pushforward_law_and_first_moment _).2]
      exact InFixedPolar.mean2 (AuxiliaryTheory.CoordinateModels.ProjectiveAction.inFixedPolar_box (D.symmetric2 hApproxAdmissible) (D.symmetric2 hDiffAdmissible) hd)
    have hScaledMomentZero : (l.toNNReal⁻¹ • T').mean2 = 0 := by
      rw [Filtration2.degree_smul, hFirstMomentZero, mul_zero]
    have hAuxUnit : AuxiliaryTheory.mass2 ((w.A.res P).M.Sub Unit) = 1 := by
      rw [FiniteRankModel.lattice_unitDim_eq]
      exact (w.A.res P).mass
    erw [hT]
    rw [hDecompCentered, hDecompSmul, hDecompFiber]
    have hKNe : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hLNeZero : l.toNNReal ≠ 0 := by simp; linarith
    have hScaleEq : l.toNNReal⁻¹ • T' = ((k : ℝ≥0) * l.toNNReal)⁻¹ • ((k : ℝ≥0) • T') := by
      rw [smul_smul]
      congr 1
      field_simp
    calc dist ((((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q).center2) (l.toNNReal⁻¹ • T')
        ≤ dist (((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q) (l.toNNReal⁻¹ • T') := (dist_truncation_le hAuxUnit _ hScaledMomentZero).1
      _ = ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * dist (h Q) ((k : ℝ≥0) • T') := by
          rw [hScaleEq]; erw [MetricCone.dist_smul_smul]
      _ ≤ ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * (k * (l * f₀ + 2) + 2) := by
          gcongr
          exact hA1
      _ ≤ f₀ + 4 / l := by
          have hKGeOne : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          rw [NNReal.coe_inv, NNReal.coe_mul, hCoeToNNRealL, NNReal.coe_natCast]
          rw [inv_mul_le_iff₀ (by positivity)]
          have : k * l * (f₀ + 4 / l) = k * l * f₀ + 4 * k := by field_simp
          rw [this]
          nlinarith
  · have hint := integral_shave_cut_out_eq hSetEqIoo k hfm hfl hsupp hTwiceLLtP
    have hB' := hB
    rw [hint] at hB'
    have hsum : ∑ v, pairing2 (E.z v) (E.supportFiltration.eval2 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))) ≤
        ∑ v : Fin k, pairing2 (E'.z v) (h (-((v : ℕ) : ℤ))) :=
      Finset.sum_le_sum fun v _ => by
        show _ ≤ pairing2 (w.reduce2 P (E.z v)) (w.reduce2 P ((E.h w.W.mass).eval2 _))
        exact hGramMono _ _
    have hNormFiber : norm2 (E.eval2 (((Q : ℤ) : L), ((1 : ℤ) : L))) = norm2 (h Q) := by
      rw [← hDecompFiber, hNormDecomp]
    have hProdEq : 20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) =
        20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by ring
    have hGramSumLe : ∑ v : Fin k, pairing2 (E'.z v) (h (-((v : ℕ) : ℤ))) - norm2 (h Q) ^ 2 ≤
        k * (2 * (∫ μ, (reduceProfile k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) := hB'
    rw [hNormFiber]
    linarith

end ZeroEstimates.Field.Quantitative2
