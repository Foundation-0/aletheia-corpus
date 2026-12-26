/- Reading edition
Shows a square-root error scale is monotone and that the asymptotic modulus bound for
graded families is preserved by weakening, pullback, sums, scaling, reweighting, cut-outs,
pushes, saturation and restriction.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging
import P.Zeta.M.ModularAdditionApproximation
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.PrimeCoordinates.T.TowerInterpolationAndScaleEstimates
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationConstructionsAndMaps
import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.ZeroEstimates.E.EntropyBoundsForPartitionPerturbations
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.PrimeCoordinates.C.CutOutWeightProjections

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace TransferCertificate

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

private theorem errorScale_nonneg2 (τ h : ℝ) : 0 ≤ hKBound6 τ h := Real.sqrt_nonneg _

private theorem errorScale_mono {τ h h' : ℝ} (hτ : 0 ≤ τ) (hh : h ≤ h') : hKBound6 τ h ≤ hKBound6 τ h' := by
  unfold hKBound6
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hh hτ]

theorem asympMonotone_mono {y : StructuralData w Γ} {S Λ Λ' e e' : ℝ} (h : AsympMonotone y S Λ e) (hΛ : Λ ≤ Λ') (he : e ≤ e') :
    AsympMonotone y S Λ' e' := by
  intro X X' hX hX' τ h0 h1 hτ
  have := h X X' hX hX' τ h0 h1 hτ
  have hk := errorScale_nonneg2 τ S
  nlinarith [mul_le_mul_of_nonneg_right hΛ hk]

theorem asympMonotone_comap {f : Γ' → Γ} (hf : isBalancedMap f) {y : StructuralData w Γ} {S Λ e : ℝ} (h : AsympMonotone y S Λ e) :
    AsympMonotone (comap2 f hf y) S Λ e := by
  intro X X' hX hX' τ h0 h1 hτ
  refine h _ _ (nondegenerate_comp_balanced hf X hX) (nondegenerate_comp_balanced hf X' hX') τ h0 h1 ?_
  refine le_trans (FiniteProbability.prob_mono fun o ho => ?_) hτ
  intro hc
  exact ho (by rw [hc])

theorem asympMonotone_add3 {y y' : StructuralData w Γ} {S Λ Λ' e e' : ℝ} (h : AsympMonotone y S Λ e) (h' : AsympMonotone y' S Λ' e') :
    AsympMonotone (add y y') S (Λ + Λ') (e + e') := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  have b := h' X X' hX hX' τ h0 h1 hτ
  show dist (y.Y X ⊞₂ y'.Y X) (y.Y X' ⊞₂ y'.Y X') ≤ _
  refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
  linarith

theorem asympMonotone_smul3 (c : ℝ≥0) {y : StructuralData w Γ} {S Λ e : ℝ} (h : AsympMonotone y S Λ e) :
    AsympMonotone (y.smul c) S (c * Λ) (c * e) := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  show dist (c • y.Y X) (c • y.Y X') ≤ _
  rw [MetricCone.dist_smul_smul]
  have hc : (0 : ℝ) ≤ c := c.2
  nlinarith [mul_le_mul_of_nonneg_left a hc]

theorem asympMonotone_reweight (ρ : ℝ≥0) (φ : Γ → Θ) {y : StructuralData w Γ} {S Λ e : ℝ} (hS : Real.log (Fintype.card Θ) ≤ S)
    (h : AsympMonotone y S Λ e) : AsympMonotone (reweight ρ φ y) S (Λ + 2 * ρ) e := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  show dist (y.Y X ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X o))
    (y.Y X' ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => φ (X' o)) ≤ _
  have hp : (prob fun o => φ (X o) ≠ φ (X' o)) ≤ τ := by
    refine le_trans (FiniteProbability.prob_mono fun o ho => ?_) hτ
    intro hc
    exact ho (by rw [hc])
  have hN : ∀ Z : SampleDomain → Θ, (Set.range Z).ncard ≤ Fintype.card Θ := fun Z => by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  have b : dist (partitionValue w.A.toEquivariantModel fun o => φ (X o)) (partitionValue w.A.toEquivariantModel fun o => φ (X' o)) ≤
      2 * hKBound6 τ (Real.log (Fintype.card Θ)) := dist_partitionElement_le_of_prob_ne w.A.toEquivariantModel (Loc.comp hX.1 φ) (Loc.comp hX'.1 φ) (hN _) (hN _) h0 h1 hp
  have hk := errorScale_mono (h := Real.log (Fintype.card Θ)) h0 hS
  refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [MetricCone.dist_smul_smul]
  have hρ : (0 : ℝ) ≤ ρ := ρ.2
  have c := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left hk (by norm_num))) hρ
  nlinarith

theorem asympMonotone_zeroSet (θ : ℝ≥0) {y : StructuralData w Γ} {S Λ e : ℝ} (h : AsympMonotone y S Λ e) : AsympMonotone (cutOutInWeight θ y) S Λ e := by
  intro X X' hX hX' τ h0 h1 hτ
  exact (dist_weight_cut_le ((y.fix X hX).fixed_by_finite_coord_stabilizer hX.1) ((y.fix X' hX').fixed_by_finite_coord_stabilizer hX'.1) θ).trans
    (h X X' hX hX' τ h0 h1 hτ)

private theorem fixedByStabilizer_pair_swap {Γ₁ Γ₂ : Type} {Z₁ : SampleDomain → Γ₁} {Z₂ : SampleDomain → Γ₂} {u : w.A.M.F}
    (h : Invariant2 (pair2 Z₁ Z₂) u) : Invariant2 (pair2 Z₂ Z₁) u :=
  h.mono fun o o' he => by
    simp only [pair2, Prod.mk.injEq] at he ⊢
    exact ⟨he.2, he.1⟩

theorem asympMonotone_push [Nonempty Φ] {y : StructuralData w (Γ × Φ)} {S Λ e : ℝ} (h : AsympMonotone y S Λ e) : AsympMonotone (push y) S Λ e := by
  intro X X' hX hX' τ hTauLower hτ1 hpr
  obtain ⟨U, hU, hind⟩ := exists_nondegenerate_indep Φ (hX.1.pair2 hX'.1)
  have hiX : Indep X U := (hind.mono (Locality.factors_through_self U) (Locality.fst_factors_through_pair X X')).symm
  have hXPrimeUIndep : Indep X' U := (hind.mono (Locality.factors_through_self U) (Locality.snd_factors_through_pair X X')).symm
  have hPairXUNondegenerate : Uniform2 (pair2 X U) := nondegenerate_pair_iff.2 ⟨hX, hU, hiX⟩
  have hXPrimeUNondeg : Uniform2 (pair2 X' U) := nondegenerate_pair_iff.2 ⟨hX', hU, hXPrimeUIndep⟩
  show dist ((push y).Y X) ((push y).Y X') ≤ e + Λ * hKBound6 τ S
  rw [push_apply_of_nondegenerate_pair y X U hPairXUNondegenerate, push_apply_of_nondegenerate_pair y X' U hXPrimeUNondeg]
  have hf : Invariant2 (pair2 U X) (y.Y (pair2 X U)) := fixedByStabilizer_pair_swap (y.fix _ hPairXUNondegenerate)
  have hf' : Invariant2 (pair2 U X') (y.Y (pair2 X' U)) := fixedByStabilizer_pair_swap (y.fix _ hXPrimeUNondeg)
  rw [← EquivariantPartitions.proj_eq_of_indep_factor (W := w.A.toEquivariantModel) hind (Locality.fst_factors_through_pair X X') hf,
    ← EquivariantPartitions.proj_eq_of_indep_factor (W := w.A.toEquivariantModel) hind (Locality.snd_factors_through_pair X X') hf']
  refine (EquivariantPartitions.dist_proj_le2 _ _ _).trans (h _ _ hPairXUNondegenerate hXPrimeUNondeg τ hTauLower hτ1 ?_)
  refine le_trans (FiniteProbability.prob_mono fun o ho => ?_) hpr
  intro hx
  apply ho
  simp only [pair2, hx]

private theorem dist_normalizeTrunc_smul_le2 {u u' : w.A.M.F} (t : ℝ≥0) (R : ℕ) :
    dist (LocalModels.normalizeTrunc R (t • u)) (LocalModels.normalizeTrunc R (t • u')) ≤ t * dist u u' + 2 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have r1 : dist ((t • u).truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R (t • u)) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos ((t • u).truncate2 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have r2 : dist ((t • u').truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R (t • u')) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos ((t • u').truncate2 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c := (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul (t • u) (t • u')
  simp only [NNReal.coe_one, one_mul] at c
  rw [AuxiliaryTheory.MetricCone.dist_smul_smul] at c
  have h4 := dist_triangle4 (LocalModels.normalizeTrunc R (t • u)) ((t • u).truncate2 (R : ℝ≥0)) ((t • u').truncate2 (R : ℝ≥0))
    (LocalModels.normalizeTrunc R (t • u'))
  linarith [dist_comm (LocalModels.normalizeTrunc R (t • u)) ((t • u).truncate2 (R : ℝ≥0))]

theorem asympMonotone_saturated {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) {z : Fin k → StructuralData w Γ} {S Λ e : ℝ} (h : ∀ v, AsympMonotone (z v) S Λ e) :
    AsympMonotone (averagedStructuralData hν pt t R z) S Λ (e + 2 / t) := by
  intro X X' hX hX' τ hTauLower hτ1 hpr
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hTRealPos : (0 : ℝ) < t := by exact_mod_cast ht
  have hKRealPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hPtNeZero : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := hCoeffBound15.1
    rw [e1, e2] at hg
    norm_num at hg
  set E := e + Λ * hKBound6 τ S with hE
  have hip : ∀ v, dist (LocalModels.normalizeTrunc R (t • (z v).Y X)) (LocalModels.normalizeTrunc R (t • (z v).Y X')) ≤ t * E + 2 := by
    intro v
    have h1 := dist_normalizeTrunc_smul_le2 (u := (z v).Y X) (u' := (z v).Y X') t R
    have h2 : (t : ℝ) * dist ((z v).Y X) ((z v).Y X') ≤ t * E :=
      mul_le_mul_of_nonneg_left (h v X X' hX hX' τ hTauLower hτ1 hpr) t.2
    linarith
  have hGradedPointComparison := AuxiliaryTheory.LocalModels.dist_supportFiltration_eval_le (truncatedChartData hν t R z X) (truncatedChartData hν t R z X') rfl _ hPtNeZero
  have hsum : ∑ v, dist ((truncatedChartData hν t R z X).z v) ((truncatedChartData hν t R z X').z v) ≤ k * (t * E + 2) := by
    refine (Finset.sum_le_sum fun v _ => hip v).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  show dist (averagedFiberValue hν pt t R z X) (averagedFiberValue hν pt t R z X') ≤ e + 2 / t + Λ * hKBound6 τ S
  unfold averagedFiberValue
  rw [AuxiliaryTheory.MetricCone.dist_smul_smul]
  have hc := Filtration2.dist_truncation_le hm ((truncatedChartData hν t R z X).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
    ((truncatedChartData hν t R z X').supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hInvKTNonneg : (0 : ℝ) ≤ (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  calc ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) * dist ((truncatedChartData hν t R z X).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2
        ((truncatedChartData hν t R z X').supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2
      ≤ ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) * (k * (t * E + 2)) :=
        mul_le_mul_of_nonneg_left (hc.trans (hGradedPointComparison.trans hsum)) hInvKTNonneg
    _ = e + 2 / t + Λ * hKBound6 τ S := by
        rw [hE]
        push_cast
        field_simp
        ring

end One

section PrimeParameters3

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem asympMonotone_restrict (ρ : ℝ≥0) (y : StructuralData w (∀ α, ZMod (q α))) {S : ℝ}
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) : AsympMonotone (restrict2 ρ q' y) S (2 * ρ) 0 := by
  intro X X' hX hX' τ hTauLower hτ1 hpr
  obtain ⟨A₁, hA, hind⟩ := exists_nondegenerate_indep (∀ α, ZMod (q α)) (hX.1.pair2 hX'.1)
  let c : (∀ α, ZMod (q' α)) → ∀ α, ZMod (q α) := fun x α => ((x α).val : ZMod (q α))
  let B : SampleDomain → ∀ α, ZMod (q α) := fun o => A₁ o + c (X o)
  have hB : Uniform2 B ∧ Indep B (pair2 X X') :=
    Indep.shearMatrix hA hind fun p => Equiv.addRight (c p.1)
  let A₂ : SampleDomain → ∀ α, ZMod (q α) := fun o => B o - c (X' o)
  have hA₂ : Uniform2 A₂ ∧ Indep A₂ (pair2 X X') :=
    Indep.shearMatrix hB.1 hB.2 fun p => Equiv.subRight (c p.2)
  have hPairXAOneNondegenerate : Uniform2 (pair2 X A₁) :=
    nondegenerate_pair_iff.2 ⟨hX, hA, (hind.mono (Locality.factors_through_self _) (Locality.fst_factors_through_pair X X')).symm⟩
  have hXPrimeATwoNondeg : Uniform2 (pair2 X' A₂) :=
    nondegenerate_pair_iff.2 ⟨hX', hA₂.1,
      (hA₂.2.mono (Locality.factors_through_self _) (Locality.snd_factors_through_pair X X')).symm⟩
  show dist ((push (swapLiftModulusFamily ρ q' y)).Y X) ((push (swapLiftModulusFamily ρ q' y)).Y X') ≤ 0 + 2 * ρ * hKBound6 τ S
  rw [push_apply_of_nondegenerate_pair _ X A₁ hPairXAOneNondegenerate, push_apply_of_nondegenerate_pair _ X' A₂ hXPrimeATwoNondeg]
  have hf := fixedByStabilizer_pair_swap ((swapLiftModulusFamily ρ q' y).fix _ hPairXAOneNondegenerate)
  have hf' := fixedByStabilizer_pair_swap ((swapLiftModulusFamily ρ q' y).fix _ hXPrimeATwoNondeg)
  rw [← EquivariantPartitions.proj_eq_of_indep_factor (W := w.A.toEquivariantModel) hind (Locality.fst_factors_through_pair X X') hf,
    ← EquivariantPartitions.proj_eq_of_indep_factor (W := w.A.toEquivariantModel) hA₂.2 (Locality.snd_factors_through_pair X X') hf']
  refine (EquivariantPartitions.dist_proj_le2 _ _ _).trans ?_
  have hPairValuesEq : (fun o => liftAdd (A₂ o) (X' o)) = fun o => liftAdd (A₁ o) (X o) := by
    funext o α
    simp only [liftAdd, A₂, B, c, Pi.add_apply, Pi.sub_apply, sub_add_cancel]
  show dist (y.Y (fun o => liftAdd (A₁ o) (X o)) ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => A₁ o)
      (y.Y (fun o => liftAdd (A₂ o) (X' o)) ⊞₂ ρ • partitionValue w.A.toEquivariantModel fun o => A₂ o) ≤ _
  rw [hPairValuesEq]
  refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [dist_self, zero_add, MetricCone.dist_smul_smul]
  have hcard : (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
    simp [Fintype.card_pi, ZMod.card]
  have hrange : ∀ Z : SampleDomain → ∀ α, ZMod (q α), (Set.range Z).ncard ≤ Fintype.card (∀ α, ZMod (q α)) := by
    intro Z
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have hDisagreementLeTau : (prob fun o => A₁ o ≠ A₂ o) ≤ τ := by
    refine le_trans (FiniteProbability.prob_mono fun o ho => ?_) hpr
    intro hx
    apply ho
    simp only [A₂, B, hx, add_sub_cancel_right]
  have hF := ZeroEstimates.dist_partitionElement_le_of_prob_ne w.A.toEquivariantModel hA.1 hA₂.1.1 (hrange A₁) (hrange A₂) hTauLower hτ1 hDisagreementLeTau
  rw [hcard] at hF
  have hk := errorScale_mono (h := Real.log (∏ α, (q α : ℝ))) hTauLower hS
  have hρ : (0 : ℝ) ≤ ρ := ρ.2
  calc (ρ : ℝ) * dist (partitionValue w.A.toEquivariantModel fun o => A₁ o) (partitionValue w.A.toEquivariantModel fun o => A₂ o)
      ≤ ρ * (2 * hKBound6 τ (Real.log (∏ α, (q α : ℝ)))) := mul_le_mul_of_nonneg_left hF hρ
    _ ≤ ρ * (2 * hKBound6 τ S) := by gcongr
    _ = 0 + 2 * ρ * hKBound6 τ S := by ring

theorem restrict_le_stack_local (ρ : ℝ≥0) (y : StructuralData w (∀ α, ZMod (q α))) {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) (hS' : Real.log (∏ α, (q' α : ℝ)) ≤ S)
    (hq : ∑ α, (q'' α : ℝ) / q' α ≤ 1) :
    Le (fun (a : ∀ α, ZMod (q' α)) (d : ∀ α, ZMod (q'' α)) => liftAdd a d) (restrict2 ρ q' y)
      (StructuralData.stack fun α => (StructuralData.scaledPartitionFamily ρ : StructuralData w (ZMod (q'' α))))
      (2 * ρ * hKBound6 (∑ α, (q'' α : ℝ) / q' α) S) :=
  ModularAdditionComparison.restrict_le_stack_of_modular_add ρ y hS

end PrimeParameters3

end TransferCertificate

end ZetaTheory
