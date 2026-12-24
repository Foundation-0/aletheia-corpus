/- Reading edition
Proves superadditivity of depth-weighted Busemann sums, Lipschitz-type bounds and limits
for normalized pairings of representative sequences, and identifies these limits through
Busemann slopes or zero when the rank depth vanishes.
-/

module
public import P.Auxiliary.F.FiniteAndInfiniteStageSelection
import P.Auxiliary.V.ValuationPairingPrimeSums
import P.Auxiliary.R.RankDistancePrimeSlopeEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
theorem neg_D_add_sum_pairing_superadd {ι : Type} [Fintype ι] (𝔭 : ι → Place2) (p : ∀ a, (S.stageFactor (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).withinBounds R) (hd : Pairwise fun a a' => (𝔭 a).IsCoprime2 R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.stageFactor _).busemannSlope x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.stageFactor _).busemannSlope z (p a)) ≤
      -S.D (x ⊞ z) + ∑ a, (𝔭 a).depth R * (S.stageFactor _).busemannSlope (x ⊞ z) (p a) := by
  have key := sum_weighted_defects_le h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at key
  linarith

theorem dist_prod_place_map_le (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (Place2.fin fun i => ∏ P ∈ Ps i, P).withinBounds R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.stageFactor (.fin P)).ν x) ((S.stageFactor (.fin P)).ν y) ≤ e) :
    dist ((S.stageFactor (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.stageFactor (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, hPSpec, hle⟩ := S.exists_prime_dist_ge h (fun i => squarefree_prod_primes (hP i)) x y
  refine hle.trans (he P ?_)
  filter_upwards [hPSpec] with i hi
  rwa [Nat.primeFactors_prod (hP i)] at hi

private theorem exists_pairing_difference_bound {v : ℕ → ℕ} (hWitness : R.ExpBounded (constantLift v)) {x z x' z' : S.X} {y w y' w' : ℕ → S.A.M.F}
    (hy : S.DegreeCompatible y x.1) (hw : S.DegreeCompatible w z.1) (hy' : S.DegreeCompatible y' x'.1) (hw' : S.DegreeCompatible w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((Place2.fin v).depth R * (dist x x' * norm2 z + norm2 x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.valuationPairingSum (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.valuationPairingSum (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  have hLogRatioTendsto : Tendsto (fun i => Real.log (v i) / R.J i) (R.U : Filter ℕ) (𝓝 ((Place2.fin v).depth R)) :=
    hWitness.tendsto_log_div.1
  refine ⟨_, hLogRatioTendsto.mul (((DegreeCompatible.tendsto_dist_div_lam hy hy').mul (DegreeCompatible.tendsto_norm_div_lam hw)).add
    ((DegreeCompatible.tendsto_norm_div_lam hy').mul (DegreeCompatible.tendsto_dist_div_lam hw hw'))), ?_⟩
  filter_upwards [S.eventually_one_le_lam_and_J] with i hi
  have hl : (S.lam i : ℝ) ≠ 0 := by linarith [hi.1]
  have hIndexJ : R.J i ≠ 0 := by linarith [hi.2]
  have h := S.A.valuation_pairing_sub_le (v i) (y i) (y' i) (w i) (w' i)
  rw [Int.cast_natCast, Nat.abs_cast] at h
  rw [← sub_div, div_le_iff₀ (mul_pos (pow_pos (by linarith [hi.1]) 2) (by linarith [hi.2]))]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem tendsto_finitePair_limit {v : ℕ → ℕ} (hWitness : R.ExpBounded (constantLift v)) {x z : S.X} {y y'} (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' z.1) :
    Tendsto (fun i => S.A.valuationPairingSum (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.normalizedPairLimit v x z)) := by
  have hr := S.rep_spec2 x
  have hr' := S.rep_spec2 z
  have h0 : S.DegreeCompatible (fun _ => 0) (0 : S.X).1 := S.zero_represents_zero
  obtain ⟨f₁, t₁, b₁⟩ := exists_pairing_difference_bound S hWitness hr hr' h0 h0
  obtain ⟨f₂, t₂, b₂⟩ := exists_pairing_difference_bound S hWitness h0 h0 hr hr'
  obtain ⟨C₁, hC₁⟩ : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), f₁ i ≤ C :=
    ⟨_, (t₁.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), f₂ i ≤ C :=
    ⟨_, (t₂.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le⟩
  have hlim : Tendsto (fun i => S.A.valuationPairingSum (v i) (S.rep x i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.normalizedPairLimit v x z)) := by
    refine GrowthScale.tendsto_ultralimit_of_bounded (C := max C₁ C₂) ?_
    filter_upwards [b₁, b₂, hC₁, hC₂] with i h1 h2 h3 h4
    simp only [ArithmeticModel.valuation_pairing_zero_left, zero_div, sub_zero, zero_sub] at h1 h2
    exact abs_le.2 ⟨by linarith [le_max_right C₁ C₂], by linarith [le_max_left C₁ C₂]⟩
  obtain ⟨f₃, t₃, b₃⟩ := exists_pairing_difference_bound S hWitness h h' hr hr'
  obtain ⟨f₄, t₄, b₄⟩ := exists_pairing_difference_bound S hWitness hr hr' h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at t₃ t₄
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using hlim.sub t₄)
    (by simpa only [add_zero] using hlim.add t₃) ?_ ?_
  · filter_upwards [b₄] with i hi
    linarith
  · filter_upwards [b₃] with i hi
    linarith

theorem finitePair_sub_le (v) (y z y' z' : S.X) (hWitness : R.ExpBounded (constantLift v)) : S.normalizedPairLimit v y z - S.normalizedPairLimit v y' z' ≤
    (Place2.fin v).depth R * (dist y y' * norm2 z + norm2 y' * dist z z') := by
  obtain ⟨f, hf, hb⟩ := exists_pairing_difference_bound S hWitness (S.rep_spec2 y) (S.rep_spec2 z) (S.rep_spec2 y') (S.rep_spec2 z')
  exact le_of_tendsto_of_tendsto ((S.tendsto_finitePair_limit hWitness (S.rep_spec2 y) (S.rep_spec2 z)).sub
    (S.tendsto_finitePair_limit hWitness (S.rep_spec2 y') (S.rep_spec2 z'))) hf hb

theorem finitePair_mul_pow_eq (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (Place2.fin u).withinBounds R)
    (hd : (Place2.fin v').depth R = 0) (hWitness : R.ExpBounded (constantLift v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.normalizedPairLimit v y z = (Place2.fin u).depth R * (S.stageFactor _).busemannSlope y ((S.stageFactor (.fin u)).ν ((r : ℝ≥0) • z)) := by
  have hRepY := S.rep_spec2 y
  have hu2 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := hu.1
  obtain ⟨w, hw, -, hSmulApprox, -⟩ := DegreeCompatible.smul (S.rep_spec2 z) (r : ℝ≥0)
  have hL := S.finite_stage_factor_spec hu
  obtain ⟨hEventually34, hν⟩ := hL.hBounded18 ((r : ℝ≥0) • z) w hw
  have hRepRelation := hL.hTendsto15 y (S.rep y) _ hRepY hEventually34
  rw [← hν] at hRepRelation
  have hAuxLimit := S.tendsto_div_lam_sq_J hu (f := fun i => S.A.valuationPairingSum (u i) (S.rep y i) (w i)) (hRepRelation.congr' (by
    filter_upwards [hu2] with i hi
    have hCastUNeZero : ((u i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show u i ≠ 0 by omega)
    rw [ArithmeticModel.valuationPairing_eq_finite_sum hCastUNeZero _ _ (supportFunction (u i)) fun ℓ hℓ =>
      mem_primeSupport_iff.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, by omega⟩)]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [ArithmeticModel.localValuationPairing, padicValInt.of_nat, ← Nat.factorization_def _ ℓ.2]))
  have t₁ : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have := hWitness.tendsto_log_div.1
    rwa [show R.budget (fun i => Real.log (v' i : ℝ)) = 0 from hd] at this
  have t₂ : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((Place2.fin u).depth R)) :=
    hu.tendsto_log_div_J
  have hNormYLimit := DegreeCompatible.tendsto_norm_div_lam hRepY
  have hNormZLimit := DegreeCompatible.tendsto_norm_div_lam (S.rep_spec2 z)
  have hScaledDistTendstoZero : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun i => div_le_div_of_nonneg_right (hSmulApprox i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.tendsto_lam_atTop2)
  have hb := (t₁.mul (hNormYLimit.mul hNormZLimit)).add (t₂.mul (hNormYLimit.mul hScaledDistTendstoZero))
  rw [zero_mul, mul_zero, mul_zero, add_zero] at hb
  have hdiff : Tendsto (fun i => S.A.valuationPairingSum (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
      S.A.valuationPairingSum (u i) (S.rep y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hu2, h0, S.eventually_one_le_lam_and_J] with i hi hNz2 hs
    have hl : (S.lam i : ℝ) ≠ 0 := by linarith [hs.1]
    have hIndexJ : R.J i ≠ 0 := by linarith [hs.2]
    have hpos : (0 : ℝ) < (S.lam i : ℝ) ^ 2 * R.J i := mul_pos (by positivity) (by linarith [hs.2])
    have key := S.A.valuation_pairing_mul_pow_diff_le (v' := v' i) (u := u i) (by exact_mod_cast hNz2)
      (by exact_mod_cast (show u i ≠ 0 by omega)) r (S.rep y i) (S.rep z i) (w i)
    rw [Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast] at key
    rw [e i, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    push_cast
    refine key.trans (le_of_eq ?_)
    field_simp
  have hsum := hAuxLimit.add hdiff
  rw [add_zero] at hsum
  exact (hsum.congr fun i => by ring).limUnder_eq

theorem finitePair_eq_zero_of_depth_zero (v) (y z : S.X) (hd : (Place2.fin v).depth R = 0) (hWitness : R.ExpBounded (constantLift v)) : S.normalizedPairLimit v y z = 0 := by
  have h0 : S.normalizedPairLimit v 0 z = 0 := tendsto_nhds_unique (S.tendsto_finitePair_limit hWitness (x := 0) S.zero_represents_zero (S.rep_spec2 z))
    (by simpa only [ArithmeticModel.valuation_pairing_zero_left, zero_div] using tendsto_const_nhds)
  have h1 := S.finitePair_sub_le v y z 0 z hWitness
  have h2 := S.finitePair_sub_le v 0 z y z hWitness
  rw [hd, zero_mul] at h1 h2
  linarith

private theorem eventually_base_sequence_bounds :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ 2 ≤ u₀ R i ∧
      R.J i ≤ Real.log (u₀ R i) ∧ Real.log (u₀ R i) ≤ R.J i + 1 := by
  filter_upwards [R.hU (R.hIndexJ.eventually_ge_atTop 1)] with i hi
  have hle : Real.exp (R.J i) ≤ (u₀ R i : ℝ) := Nat.le_ceil _
  have hlt : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h1 := Real.add_one_le_exp (R.J i)
  have h2 : Real.exp (R.J i) + 1 ≤ Real.exp (R.J i + 1) := by
    rw [Real.exp_add]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨hi, by exact_mod_cast (show (2 : ℝ) ≤ u₀ R i by linarith), ?_, ?_⟩
  · simpa using Real.log_le_log (Real.exp_pos _) hle
  · simpa using Real.log_le_log (by linarith) (hlt.le.trans h2)

theorem inf_u0_withinBounds_and_depth : (Place2.inf (u₀ R)).withinBounds R ∧ (Place2.inf (u₀ R)).depth R = 1 := by
  have hIndexJ : Tendsto (fun i => (R.J i)⁻¹) (R.U : Filter ℕ) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp R.hIndexJ).mono_left R.hU
  have hInfDepthOne : (Place2.inf (u₀ R)).depth R = 1 := by
    refine GrowthScale.ultralimit_eq_of_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using hIndexJ.const_add (1 : ℝ)) ?_ ?_) <;>
      filter_upwards [eventually_base_sequence_bounds] with i hi <;> simp only [Place2.u]
    · rw [le_div_iff₀ (by linarith [hi.1])]; linarith [hi.2.2.1]
    · rw [div_le_iff₀ (by linarith [hi.1]), add_mul, one_mul, inv_mul_cancel₀ (by linarith [hi.1])]
      linarith [hi.2.2.2]
  refine ⟨⟨?_, ⟨2, ?_⟩, fun _ _ => by rw [hInfDepthOne]; exact one_pos⟩, hInfDepthOne⟩ <;>
    filter_upwards [eventually_base_sequence_bounds] with i hi
  · exact hi.2.1
  · have hpos : (0 : ℝ) < u₀ R i := Nat.cast_pos.2 (by omega)
    have := (Real.log_le_iff_le_exp hpos).1 (show Real.log (u₀ R i) ≤ 2 * R.J i by linarith)
    simpa [Place2.u] using this

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.ExpBounded (constantLift c))
include hac hc

private theorem tendsto_log_div_and_budget_nonneg :
    Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ) (𝓝 (R.budget fun i => Real.log (c i / a i))) ∧
      0 ≤ R.budget fun i => Real.log (c i / a i) := by
  obtain ⟨C, hC⟩ := hc
  have hEventually34 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧ Real.log (c i / a i) / R.J i ≤ C := by
    filter_upwards [hC, R.hU (R.hIndexJ.eventually_gt_atTop 0)] with i hi hIndexJ
    have ha : (1 : ℝ) ≤ a i := by exact_mod_cast (hac i).1
    have hCastALeC : (a i : ℝ) ≤ c i := by exact_mod_cast (hac i).2
    have hc1 : (0 : ℝ) < c i := by linarith
    refine ⟨div_nonneg (Real.log_nonneg ((one_le_div (by linarith)).2 hCastALeC)) hIndexJ.le, (div_le_iff₀ hIndexJ).2 ?_⟩
    calc Real.log (c i / a i) ≤ Real.log (c i) := Real.log_le_log (by positivity) (div_le_self hc1.le ha)
      _ ≤ C * R.J i := (Real.log_le_log hc1 (by simpa using hi)).trans_eq (Real.log_exp _)
  have ht := GrowthScale.tendsto_ultralimit_of_bounded (hEventually34.mono fun i hi => abs_le.2 ⟨by linarith [hi.1], hi.2⟩)
  exact ⟨ht, ge_of_tendsto ht (hEventually34.mono fun i hi => hi.1)⟩

omit hc in
private theorem tendsto_normalized_log_ratio_pairing {u : ℕ → ℕ} (hu : (Place2.inf u).withinBounds R) {ξ : ℝ≥0}
    (hlim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ) (𝓝 (ξ * (Place2.inf u).depth R)))
    {x z : S.X} {w w' : ℕ → S.A.M.F} {ρ ρ' : ℕ → ℕ} {C : ℝ} (hw : S.DegreeCompatible w x.1) (hw' : S.DegreeCompatible w' z.1)
    (hCover18 : ∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (w i) (ρ i) ∧ LocalModels.IsIntegerStep (w' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ C * S.lam i ∧ (ρ' i : ℝ) ≤ C * S.lam i) :
    Tendsto (fun i => S.d.laurentVolumeCorrection (w i) (w' i) (ρ i) (ρ' i) ((c i : ℚ) / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((Place2.inf u).depth R * (S.stageFactor (.inf u)).busemannSlope x ((S.stageFactor (.inf u)).ν (ξ • z)))) := by
  have hpos : 0 < (Place2.inf u).depth R := hu.2.2 u rfl
  have hLogQuotientLimit : Tendsto (fun i => Real.log |(((c i : ℚ) / a i : ℚ) : ℝ)| / Real.log (u i))
      (R.U : Filter ℕ) (𝓝 (ξ : ℝ)) := by
    have := hlim.div hu.tendsto_log_div_J hpos.ne'
    rw [mul_div_cancel_right₀ _ hpos.ne'] at this
    refine this.congr' ?_
    filter_upwards [R.hU (R.hIndexJ.eventually_gt_atTop 0)] with i hIndexJ
    have hq : |(((c i : ℚ) / a i : ℚ) : ℝ)| = (c i : ℝ) / a i := by
      push_cast; exact abs_of_nonneg (by positivity)
    simp only [Pi.div_apply, hq, div_div_div_cancel_right₀ hIndexJ.ne']
    rfl
  have hEventuallyBoth : ∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (w i) (ρ i) ∧ LocalModels.IsIntegerStep (w' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ C * S.lam i ∧ (ρ' i : ℝ) ≤ C * S.lam i ∧ 1 ≤ |((c i : ℚ) / a i)| := by
    filter_upwards [hCover18] with i h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ((one_le_div (by exact_mod_cast (hac i).1)).2
      (by exact_mod_cast (hac i).2)).trans (le_abs_self _)⟩
  refine S.tendsto_div_lam_sq_J hu (f := fun i => S.d.laurentVolumeCorrection (w i) (w' i) (ρ i) (ρ' i) ((c i : ℚ) / a i))
    (((S.infinite_stage_factor_spec hu).laurentVolumeCorrection x z w w' ρ ρ' C (fun i => (c i : ℚ) / a i) ξ hw hw' hEventuallyBoth hLogQuotientLimit).congr fun i => ?_)
  show _ / _ = _ / _
  rw [mul_comm]
  rfl

theorem tendsto_laurent_correction_limit {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (y i) (ρ i) ∧ LocalModels.IsIntegerStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.laurentVolumeCorrection (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.logRatioPairing a c x z)) := by
  obtain ⟨-, hs0⟩ := tendsto_log_div_and_budget_nonneg hac hc
  obtain ⟨hUPos, hd₀⟩ := inf_u0_withinBounds_and_depth (R := R)
  have := tendsto_normalized_log_ratio_pairing S hac hUPos (ξ := (R.budget fun i => Real.log (c i / a i)).toNNReal)
    (by rw [hd₀, mul_one, Real.coe_toNNReal _ hs0]; exact (tendsto_log_div_and_budget_nonneg hac hc).1) h h' hρ
  rwa [hd₀, one_mul] at this

theorem laurent_limit_eq_depth_mul_pairing (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (Place2.inf u).withinBounds R)
    (hξ : R.budget (fun i => Real.log (c i / a i)) = ξ * (Place2.inf u).depth R) :
    S.logRatioPairing a c y z = (Place2.inf u).depth R * (S.stageFactor _).busemannSlope y ((S.stageFactor (.inf u)).ν (ξ • z)) := by
  obtain ⟨hs, hs0⟩ := tendsto_log_div_and_budget_nonneg hac hc
  obtain ⟨hUPos, hd₀⟩ := inf_u0_withinBounds_and_depth (R := R)
  set s := R.budget fun i => Real.log (c i / a i)
  have hScaleCond (A : ℝ≥0) : (S.stageFactor (.inf (u₀ R))).busemannSlope (S.truncate2 A y)
      ((S.stageFactor (.inf (u₀ R))).ν (s.toNNReal • S.truncate2 A z)) =
      (Place2.inf u).depth R * (S.stageFactor (.inf u)).busemannSlope (S.truncate2 A y) ((S.stageFactor (.inf u)).ν (ξ • S.truncate2 A z)) := by
    obtain ⟨w, hw, -, hwl⟩ := exists_rep_integer_step (truncate_mem A y) (Nat.le_ceil (2 * A))
    obtain ⟨w', hw', -, hApproxSpec⟩ := exists_rep_integer_step (truncate_mem A z) (Nat.le_ceil (2 * A))
    have hCover18 : ∀ᶠ i in (R.U : Filter ℕ),
        LocalModels.IsIntegerStep (w i) (⌈2 * A⌉₊ * S.lam i) ∧ LocalModels.IsIntegerStep (w' i) (⌈2 * A⌉₊ * S.lam i) ∧
          ((⌈2 * A⌉₊ * S.lam i : ℕ) : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * S.lam i ∧
          ((⌈2 * A⌉₊ * S.lam i : ℕ) : ℝ) ≤ (⌈2 * A⌉₊ : ℝ) * S.lam i :=
      Eventually.of_forall fun i => ⟨hwl i, hApproxSpec i, by push_cast; rfl, by push_cast; rfl⟩
    have := tendsto_nhds_unique
      (tendsto_normalized_log_ratio_pairing S hac hUPos (by rwa [hd₀, mul_one, Real.coe_toNNReal _ hs0]) hw hw' hCover18)
      (tendsto_normalized_log_ratio_pairing S hac hu (by rwa [← hξ]) hw hw' hCover18)
    rwa [hd₀, one_mul] at this
  have hl := (S.additionLawsExistIff hUPos).tendsto_pairing_truncate s.toNNReal y z
  simp only [hScaleCond] at hl
  exact tendsto_nhds_unique hl (((S.additionLawsExistIff hu).tendsto_pairing_truncate ξ y z).const_mul _)
end FinitePlace2

end AuxiliaryTheory.GrowthScaleModels
