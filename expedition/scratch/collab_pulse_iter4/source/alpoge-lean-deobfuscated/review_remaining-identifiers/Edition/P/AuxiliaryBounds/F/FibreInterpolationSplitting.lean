/- Reading edition
Splits a weight function into low and high parts by a linear threshold, proves
admissibility and orthogonality, and bounds fibre interpolation errors of rescaled weights
by an explicit logarithmic term.
-/

module
public import P.AuxiliaryBounds.S.ShavingEnergyIdentity
public import P.ZeroEstimates.I.IdentityScoreAndLimitSlopeFixedPoints
public import P.AuxiliaryBounds.L.LogWindowEnergyDecomposition
public import P.PrimeCoordinates.I.InterpolationFormulaForAdmissibleWeights
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.FibreInterpolation2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ImportedGap

variable {p : ℕ} [Fact p.Prime]

def lowPart (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (f μ : ℝ)}.indicator f

def highPart (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ.indicator f

theorem measurableSet_low_region (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    MeasurableSet {μ : ℝ | 2 * μ ≤ k * (f μ : ℝ)} :=
  measurableSet_le (measurable_const.mul measurable_id) (measurable_const.mul hf.coe_nnreal_real)

theorem admissible_lowPart (k : ℕ) {f : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f) : isAdmissibleWeight p (lowPart k f) :=
  hf.indicator3 (measurableSet_low_region k hf.1)

theorem admissible_highPart (k : ℕ) {f : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f) : isAdmissibleWeight p (highPart k f) :=
  hf.indicator3 (measurableSet_low_region k hf.1).compl

theorem lowPart_add_highPart (k : ℕ) (f : ℝ → ℝ≥0) : lowPart k f + highPart k f = f := by
  funext μ
  simp only [Pi.add_apply, lowPart, highPart]
  exact Set.indicator_self_add_compl_apply _ _ _

theorem lowPart_mul_highPart (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : lowPart k f μ * highPart k f μ = 0 := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [lowPart, highPart, h]

theorem halve_split_add (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    reduceProfile k f μ = reduceProfile k (lowPart k f) μ + reduceProfile k (highPart k f) μ := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [lowPart, highPart, h, reduceProfile]

theorem sub_halve_split_add (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (f - reduceProfile k f) μ = (lowPart k f - reduceProfile k (lowPart k f)) μ + (highPart k f - reduceProfile k (highPart k f)) μ := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [lowPart, highPart, h, reduceProfile]


theorem integral_le_of_bounded {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) {g : ℝ → ℝ} {C : ℝ} (h0 : ∀ μ, 0 ≤ g μ)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ C) : ∫ μ, g μ ∂B.m ≤ C * B.m.real Set.univ := by
  have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall h0) (integrable_const C)
    ((ae_mem_interval (TransportedFamily.measure_compl_support_eq_zero B)).mono fun μ hμ => h μ hμ)
  simpa [integral_const, mul_comm] using hle

theorem dist_zero_le_of_sq_le {X' : Type*} [MetricSpace X'] [Zero X'] {x : X'} {X L : ℝ} (hX : 0 ≤ X)
    (h : dist x 0 ^ 2 ≤ X ^ 2 * L) : dist x 0 ≤ X * √L := by
  calc dist x 0 = √(dist x 0 ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(X ^ 2 * L) := Real.sqrt_le_sqrt h
    _ = X * √L := by rw [Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX]

section TransportedFamily
variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M)

theorem line_eq_standard : pencilLine p (e p 0) (e p 1) = projectiveVector := by
  funext v
  cases v <;> rfl

theorem linIndep_basis_pair : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  have h := projectiveVectors_independent (p := p) (s := ((0 : ZMod p) : OnePoint (ZMod p))) (t := OnePoint.infty)
    (OnePoint.coe_ne_infty 0)
  simpa [projectiveVector] using h

theorem fibreInterp_lowPart_eq (N : Finset (OnePoint (ZMod p))) (hk : N.card ≠ 0) (s : ZMod p) {f : ℝ → ℝ≥0}
    (hf : isAdmissibleWeight p f) (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) :
    fibreInterp p N (ratio_scalar_descends B (lowPart N.card f)) s = (N.card : ℝ≥0) • (ratio_scalar_descends B (reduceProfile N.card (lowPart N.card f)) s ⊞₂
      ratio_scalar_descends B (lowPart N.card f - reduceProfile N.card (lowPart N.card f)) OnePoint.infty) := by
  set k := N.card with hKEqCard
  have hCardNe2 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hkPos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hd := linIndep_basis_pair (p := p)
  have h1 := admissible_lowPart k hf
  have he1 := admissible_shave_step k h1
  have hr1 := admissible_sub_shave_step k h1
  have hTermDichotomy : ∀ μ ∈ Set.Ico (1 : ℝ) p, lowPart k f μ = 0 ∨
      2 * μ ≤ k * (lowPart k f μ : ℝ) ∧ (lowPart k f μ : ℝ) ≤ μ := by
    intro μ hμ
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · right
      have hb : lowPart k f μ = f μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
      rw [hb]
      exact ⟨h, hfμ μ hμ⟩
    · left
      exact Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
  have hc := TransportedFamily.fibre_interp_pencil_line_eq_add B hd h1 N hTermDichotomy (s := (s : OnePoint (ZMod p)))
    (t := OnePoint.infty) (OnePoint.coe_ne_infty s)
  rw [line_eq_standard] at hc
  refine hc.trans ?_
  rw [smul_box, ← TransportedFamily.F_smul_weight B he1 _ (projective_vector_ne_zero _), ← TransportedFamily.F_smul_weight B hr1 _ (projective_vector_ne_zero _)]
  have hLargeMassCase : ∀ μ, 0 < μ → 2 * μ ≤ k * (f μ : ℝ) →
      lowPart k f μ = f μ ∧ (reduceProfile k (lowPart k f) μ : ℝ) = f μ - μ / k ∧ (μ : ℝ) ≤ k * (f μ : ℝ) := by
    intro μ hμ h
    have hb : lowPart k f μ = f μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
    refine ⟨hb, ?_, by linarith⟩
    have h2 : μ / k ≤ (f μ : ℝ) / 2 := by
      rw [div_le_div_iff₀ hkPos two_pos]
      linarith
    have hle : Real.toNNReal μ / k ≤ f μ := by
      rw [← NNReal.coe_le_coe]
      push_cast [Real.coe_toNNReal _ hμ.le]
      linarith [(f μ).2]
    simp only [reduceProfile, hb]
    rw [NNReal.coe_max, NNReal.coe_sub hle]
    push_cast [Real.coe_toNNReal _ hμ.le]
    exact max_eq_left (by linarith)
  have hTermZeroOfNotLe : ∀ μ, ¬ 2 * μ ≤ k * (f μ : ℝ) → lowPart k f μ = 0 :=
    fun μ h => Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
  congr 1
  · refine F_congr_ae B (h1.smul _ |>.sub2 measurable_real_toNNReal) (he1.smul _) (projective_vector_ne_zero _) fun μ hμ => ?_
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · obtain ⟨hb, he, hl⟩ := hLargeMassCase μ hμ0 h
      apply NNReal.eq
      have hle : Real.toNNReal μ ≤ (k : ℝ≥0) * lowPart k f μ := by
        rw [← NNReal.coe_le_coe, hb]
        push_cast [Real.coe_toNNReal _ hμ0.le]
        exact hl
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [NNReal.coe_sub hle]
      push_cast [Real.coe_toNNReal _ hμ0.le]
      rw [he, hb]
      field_simp
    · have hb := hTermZeroOfNotLe μ h
      simp [hb, reduceProfile]
  · refine F_congr_ae B ((isAdmissibleWeight.id2).indicator3 ?_) (hr1.smul _) (projective_vector_ne_zero _) fun μ hμ => ?_
    · exact (h1.1 (measurableSet_singleton 0)).compl
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · obtain ⟨hb, he, hl⟩ := hLargeMassCase μ hμ0 h
      have hTermNeZero : lowPart k f μ ≠ 0 := by
        rw [hb]
        intro h0
        rw [h0] at h
        simp at h
        linarith
      apply NNReal.eq
      have hle : reduceProfile k (lowPart k f) μ ≤ lowPart k f μ := shaveStep_le k _ μ
      rw [Set.indicator_of_mem (show μ ∈ {μ | lowPart k f μ ≠ 0} from hTermNeZero)]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast [NNReal.coe_sub hle, Real.coe_toNNReal _ hμ0.le]
      rw [he, hb]
      field_simp
      ring
    · have hb := hTermZeroOfNotLe μ h
      simp [hb, reduceProfile]

theorem dist_fibreInterp_highPart_le (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f) {hi : ℝ} (hhi : 0 ≤ hi)
    (hVanishAbove : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (fibreInterp p N (ratio_scalar_descends B (highPart N.card f)) s) ((N.card : ℝ≥0) • (ratio_scalar_descends B (reduceProfile N.card (highPart N.card f)) s ⊞₂
      ratio_scalar_descends B (highPart N.card f - reduceProfile N.card (highPart N.card f)) OnePoint.infty)) ≤
      2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card with hKEqCard
  have hCardNe2 : k ≠ 0 := by omega
  have hkPos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hCardNe2)
  have h2 : isAdmissibleWeight p (highPart k f) := admissible_highPart k hf
  set f₂ := highPart k f with hf2Def
  have hPointAux := admissibleScale_weightTarget N (s : OnePoint (ZMod p)) h2
  set σ := weightTarget N (s : OnePoint (ZMod p)) f₂
  set a := hom (base_proof N) f₂ with hAEq7
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => hom (fiberDensity N (s : OnePoint (ZMod p)) t) f₂ with hbDef
  set h₂ : ℝ → ℝ≥0 := (1 / 2 : ℝ≥0) • f₂ with hEDef2
  have hh₂ : isAdmissibleWeight p h₂ := h2.smul _
  set g₂ : ℝ → ℝ≥0 := (k : ℝ≥0) • h₂ with hgTwoDef
  have hg₂ : isAdmissibleWeight p g₂ := hh₂.smul _
  set D : ℝ → ℝ≥0 := fun μ => uniformLimitDensity N (f₂ μ / Real.toNNReal μ) with hDDef
  set X : ℝ := hi * k / p with hLiftEq
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hX : 0 ≤ X := by positivity
  have hNonzero : (s : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty s
  have hFTwoCases : ∀ μ, f₂ μ = 0 ∨ (f₂ μ = f μ ∧ (k : ℝ) * f μ < 2 * μ) := by
    intro μ
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · left
      exact Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ) (by simpa using h) f
    · right
      exact ⟨Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ) h f, by linarith [not_le.1 h]⟩
  have hMuDLeX : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ * (D μ : ℝ) ≤ X := by
    intro μ hμ
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases hz : f₂ μ = 0
    · simp [hDDef, hz, uniformLimitDensity_zero, hX]
    obtain ⟨hfe, hlt⟩ := (hFTwoCases μ).resolve_left hz
    have hMuLeHi : μ ≤ hi := by
      by_contra hc
      exact hz (hfe.trans (hVanishAbove μ hμ (lt_of_not_ge hc)))
    have hCardMulRatioLeTwo : (N.card : ℝ) * ((f₂ μ / Real.toNNReal μ : ℝ≥0) : ℝ) ≤ 2 := by
      rw [coe_div_toNNReal hμ0.le, hfe, ← mul_div_assoc, div_le_iff₀ hμ0]
      linarith
    have hD := ZeroEstimates.WeightSum.uniformLimitDensity_le_card_div_prime N hk hCardMulRatioLeTwo
    calc μ * (D μ : ℝ) ≤ hi * ((N.card : ℝ) / p) :=
          mul_le_mul hMuLeHi hD (D μ).2 hhi
      _ = X := by rw [hLiftEq]; ring
  have hMuDNonneg : ∀ μ ∈ Set.Ico (1 : ℝ) p, 0 ≤ μ * (D μ : ℝ) := fun μ hμ =>
    mul_nonneg (zero_le_one.trans hμ.1) (D μ).2
  have hale : ∀ μ, a μ ≤ g₂ μ := by
    intro μ
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [hAEq7, hom, Real.toNNReal_of_nonpos hμ]
    rw [← NNReal.coe_le_coe, hAEq7, coe_hom_of_nonneg hμ.le, coe_baseCoeff, coe_div_toNNReal hμ.le]
    simp only [hgTwoDef, hEDef2, Pi.smul_apply, smul_eq_mul]
    push_cast
    have hD0 : (0 : ℝ) ≤ uniformLimitDensity N (f₂ μ / Real.toNNReal μ) := (uniformLimitDensity N _).2
    have : μ * (((k : ℝ) * (f₂ μ / μ) - uniformLimitDensity N (f₂ μ / Real.toNNReal μ)) / 2) =
        (k * f₂ μ - μ * uniformLimitDensity N (f₂ μ / Real.toNNReal μ)) / 2 := by field_simp
    rw [this]
    nlinarith [hμ]
  set c : ℝ → ℝ≥0 := g₂ - a with hcEq
  have hc : isAdmissibleWeight p c := hg₂.sub2 hPointAux.base.1
  have hac : a + c = g₂ := funext fun μ => add_tsub_cancel_of_le (hale μ)
  have hCEqMuDHalf : ∀ μ ∈ Set.Ico (1 : ℝ) p, (c μ : ℝ) = μ * D μ / 2 := by
    intro μ hμ
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    simp only [hcEq, Pi.sub_apply]
    rw [NNReal.coe_sub (hale μ), hAEq7, coe_hom_of_nonneg hμ0.le, coe_baseCoeff, coe_div_toNNReal hμ0.le]
    simp only [hgTwoDef, hEDef2, hDDef, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have hAdmissibleAZero : AdmissibleScale σ a (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) :=
    ⟨hPointAux.base, fun _ => isAdmissibleWeight.const 0, fun t μ h => (h rfl).elim⟩
  have hAdmissibleZeroB : AdmissibleScale σ (0 : ℝ → ℝ≥0) b := ⟨isAdmissibleWeight.const 0, hPointAux.fiberAdmissible, hPointAux.supp⟩
  have hAdmissibleCZero : AdmissibleScale σ c (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) :=
    ⟨hc, fun _ => isAdmissibleWeight.const 0, fun t μ h => (h rfl).elim⟩
  have hFieldSplit : field B a b = field B a 0 ⊞₂ field B 0 b := by
    have h := AdmissibleScale.field_add B hAdmissibleAZero hAdmissibleZeroB
    simpa using h
  have hFieldGTwoSplit : field B g₂ 0 = field B a 0 ⊞₂ field B c 0 := by
    have h := AdmissibleScale.field_add B hAdmissibleAZero hAdmissibleCZero
    rwa [hac, add_zero] at h
  have hV : field B g₂ 0 = V B g₂ := by
    unfold field
    have hz : (coneSum Finset.univ fun t => ratio_scalar_descends B ((0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t) t) = 0 :=
      DigitPartitions.finsetBoxSum_eq_zero fun t _ => F_eq_zero_of_zero_on_interval B (isAdmissibleWeight.const 0) (projective_vector_ne_zero t) (fun _ _ => rfl)
    rw [hz, box_zero]
  have hT : (k : ℝ≥0) • (ratio_scalar_descends B (reduceProfile k f₂) s ⊞₂ ratio_scalar_descends B (f₂ - reduceProfile k f₂) OnePoint.infty) = V B g₂ := by
    have hBothPartsEqHTwo : ∀ μ, reduceProfile k f₂ μ = h₂ μ ∧ (f₂ - reduceProfile k f₂) μ = h₂ μ := by
      intro μ
      rcases hFTwoCases μ with h0 | ⟨hfe, hlt⟩
      · simp [reduceProfile, h0, hEDef2]
      have hμ0 : 0 ≤ μ := by
        by_contra hn
        push_neg at hn
        nlinarith [mul_nonneg hkPos.le (f μ).2]
      have hle : f₂ μ - Real.toNNReal μ / k ≤ f₂ μ / 2 := by
        rw [tsub_le_iff_right, ← NNReal.coe_le_coe]
        push_cast [Real.coe_toNNReal _ hμ0]
        rw [hfe]
        have : (f μ : ℝ) / 2 ≤ μ / k := by
          rw [div_le_div_iff₀ two_pos hkPos]
          linarith
        linarith
      have he : reduceProfile k f₂ μ = f₂ μ / 2 := by
        simp only [reduceProfile]
        exact max_eq_right hle
      refine ⟨by rw [he]; simp [hEDef2, div_eq_inv_mul], ?_⟩
      rw [Pi.sub_apply, he]
      apply NNReal.eq
      rw [NNReal.coe_sub (half_le_self (f₂ μ).2)]
      simp [hEDef2]
      ring
    have e1 : ratio_scalar_descends B (reduceProfile k f₂) s = ratio_scalar_descends B h₂ s :=
      F_congr_ae B (admissible_shave_step k h2) hh₂ (projective_vector_ne_zero _) fun μ _ => (hBothPartsEqHTwo μ).1
    have e2 : ratio_scalar_descends B (f₂ - reduceProfile k f₂) OnePoint.infty = ratio_scalar_descends B h₂ OnePoint.infty :=
      F_congr_ae B (admissible_sub_shave_step k h2) hh₂ (projective_vector_ne_zero _) fun μ _ => (hBothPartsEqHTwo μ).2
    rw [e1, e2, smul_box, ← TransportedFamily.F_smul_weight B hh₂ _ (projective_vector_ne_zero _),
      ← TransportedFamily.F_smul_weight B hh₂ _ (projective_vector_ne_zero _)]
    exact ((plane_pair_eq_projective_sums B hg₂ hNonzero).1).symm
  have hL : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hn1 : dist (field B 0 b) 0 ≤ X * √(Real.log p) := by
    apply dist_zero_le_of_sq_le hX
    have hsq := AdmissibleScale.norm_field_sq_eq_integral B hAdmissibleZeroB
    unfold norm2 at hsq
    rw [hsq, ← hm]
    refine integral_le_of_bounded B (fun μ => ?_) (fun μ hμ => ?_)
    · simp only [fieldEnergy]
      positivity
    · classical
      have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
      have hsum : fieldEnergy ((0 : ℝ → ℝ≥0) μ) (fun t => b t μ) = (μ * D μ) ^ 2 := by
        have ht : ∀ t, ((b t μ : ℝ≥0) : ℝ) * b t μ =
            if squareInterp N (f₂ μ / Real.toNNReal μ) (s : OnePoint (ZMod p)) = t then (μ * D μ) ^ 2 else 0 := by
          intro t
          simp only [hbDef, hom, fiberDensity, hDDef]
          split_ifs <;> push_cast [Real.coe_toNNReal _ hμ0.le] <;> ring
        simp only [fieldEnergy, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_mul, add_zero, zero_add]
        simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [hsum]
      exact pow_le_pow_left₀ (hMuDNonneg μ hμ) (hMuDLeX μ hμ) 2
  have hn2 : dist (field B c 0) 0 ≤ X * √(Real.log p) := by
    apply dist_zero_le_of_sq_le hX
    have hsq := AdmissibleScale.norm_field_sq_eq_integral B hAdmissibleCZero
    unfold norm2 at hsq
    rw [hsq, ← hm]
    refine integral_le_of_bounded B (fun μ => ?_) (fun μ hμ => ?_)
    · simp only [fieldEnergy]
      positivity
    · have hden : fieldEnergy (c μ) (fun t => (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t μ) = 2 * (c μ : ℝ) ^ 2 := by
        simp [fieldEnergy, sq]
      rw [hden, hCEqMuDHalf μ hμ]
      have h1 := hMuDNonneg μ hμ
      have h2' := hMuDLeX μ hμ
      nlinarith
  rw [fibreInterp_eq_interpField B N _ h2, hT]
  show dist (field B a b) (V B g₂) ≤ _
  rw [hFieldSplit, ← hV, hFieldGTwoSplit]
  calc dist (field B a 0 ⊞₂ field B 0 b) (field B a 0 ⊞₂ field B c 0)
      ≤ dist (field B a 0) (field B a 0) + dist (field B 0 b) (field B c 0) := dist_box_eq_of_compatible _ _ _ _
    _ = dist (field B 0 b) (field B c 0) := by rw [dist_self, zero_add]
    _ ≤ dist (field B 0 b) 0 + dist (field B c 0) 0 := dist_triangle_right _ _ 0
    _ ≤ X * √(Real.log p) + X * √(Real.log p) := add_le_add hn1 hn2
    _ = 2 * N.card * hi * √(Real.log p) / p := by rw [hLiftEq]; ring

theorem dist_fibreInterp_le (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (hVanishAbove : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (fibreInterp p N (ratio_scalar_descends B f) s) ((N.card : ℝ≥0) • (ratio_scalar_descends B (reduceProfile N.card f) s ⊞₂
      ratio_scalar_descends B (f - reduceProfile N.card f) OnePoint.infty)) ≤ 2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card with hKEqCard
  have hd := linIndep_basis_pair (p := p)
  have h1 := admissible_lowPart k hf
  have h2 := admissible_highPart k hf
  have hsplit : fibreInterp p N (ratio_scalar_descends B f) s = fibreInterp p N (ratio_scalar_descends B (lowPart k f)) s ⊞₂ fibreInterp p N (ratio_scalar_descends B (highPart k f)) s := by
    have h := TransportedFamily.fibre_interp_add_weights_of_disjoint B hd h1 h2 (lowPart_mul_highPart k f) N s
    rw [lowPart_add_highPart, line_eq_standard] at h
    exact h
  have he1 := admissible_shave_step k h1
  have hSecondLeft := admissible_shave_step k h2
  have hr1 := admissible_sub_shave_step k h1
  have hSecondRight := admissible_sub_shave_step k h2
  have hNonzero : (s : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty s
  have htarget : ratio_scalar_descends B (reduceProfile k f) s ⊞₂ ratio_scalar_descends B (f - reduceProfile k f) OnePoint.infty =
      (ratio_scalar_descends B (reduceProfile k (lowPart k f)) s ⊞₂ ratio_scalar_descends B (lowPart k f - reduceProfile k (lowPart k f)) OnePoint.infty) ⊞₂
        (ratio_scalar_descends B (reduceProfile k (highPart k f)) s ⊞₂ ratio_scalar_descends B (highPart k f - reduceProfile k (highPart k f)) OnePoint.infty) := by
    rw [box_point_pairs_add B he1 hr1 hSecondLeft hSecondRight hNonzero]
    congr 1
    · exact F_congr_ae B (admissible_shave_step k hf) (he1.add hSecondLeft) (projective_vector_ne_zero _)
        fun μ _ => halve_split_add k f μ
    · exact F_congr_ae B (admissible_sub_shave_step k hf) (hr1.add hSecondRight) (projective_vector_ne_zero _)
        fun μ _ => sub_halve_split_add k f μ
  rw [hsplit, htarget, smul_box, fibreInterp_lowPart_eq B N (by omega) s hf hfμ]
  calc _ ≤ dist ((k : ℝ≥0) • (ratio_scalar_descends B (reduceProfile k (lowPart k f)) s ⊞₂
          ratio_scalar_descends B (lowPart k f - reduceProfile k (lowPart k f)) OnePoint.infty))
        ((k : ℝ≥0) • (ratio_scalar_descends B (reduceProfile k (lowPart k f)) s ⊞₂
          ratio_scalar_descends B (lowPart k f - reduceProfile k (lowPart k f)) OnePoint.infty)) +
        dist (fibreInterp p N (ratio_scalar_descends B (highPart k f)) s) ((k : ℝ≥0) • (ratio_scalar_descends B (reduceProfile k (highPart k f)) s ⊞₂
          ratio_scalar_descends B (highPart k f - reduceProfile k (highPart k f)) OnePoint.infty)) := dist_box_eq_of_compatible _ _ _ _
    _ ≤ _ := by
      rw [dist_self, zero_add]
      exact dist_fibreInterp_highPart_le B N hk s hm hf hhi hVanishAbove

end TransportedFamily

end ZeroEstimates.FibreInterpolation2
