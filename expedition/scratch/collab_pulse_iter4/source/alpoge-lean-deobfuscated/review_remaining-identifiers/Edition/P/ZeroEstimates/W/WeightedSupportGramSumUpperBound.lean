/- Reading edition
Bounds the total Gram pairing of a k-tuple of filtrations against a test family minus a
squared norm by an integral of truncated admissible weights plus a quadratic error in k,
δ, and l.
-/

module
public import P.ZeroEstimates.U.UnipotentFibreInterpolationApproximation
public import P.ZeroEstimates.S.ShearedWeightedSupportOrthogonality

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem gram_sum_sub_norm_sq_le_profile_error {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} (c : Core W) (D : WeightedSupportSystem c.W') {k : ℕ}
    (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f) {l δ : ℝ} (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (hfl : ∀ μ, (f μ : ℝ) ≤ l) (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ)
    (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (hf2 : ∫ μ, (f μ : ℝ) ^ 2 ∂logMeasure p ≤ 4 * l ^ 2)
    (hCoeffLeC : 4 * k * l * √(Real.log p) / p ≤ 1) {e₁ e₂ : SampleDomain → ZMod p} (he : Uniform2 (pair2 e₁ e₂))
    (z : Fin k → W.M.F) (E' : LocalModels.Data2 W.M k) (hz : E'.z = z)
    (hg : ∀ v, E'.g v = intMatrixCast _ !![1, ((v : ℕ) : ℤ); 0, 1])
    (hDistLeDelta : ∀ v : Fin k, dist (z v) (c.shiftIncrement (D.digitPartition f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ δ)
    (Q : ℤ) (h : ℤ → W.M.F) (hQ : dist (h Q) ((E'.h W.mass).eval2 ((Q : PrimeFieldClosure p), 1)) ≤ 1)
    (hWitness : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ))) ((E'.h W.mass).eval2 (((-((v : ℕ) : ℤ) : ℤ) : PrimeFieldClosure p), 1)) ≤ 1) :
    (∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.shiftIncrement (D.digitPartition (reduceProfile k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.digitPartition (f - reduceProfile k f) e₂)) ≤ k * δ + 2) ∧
    ∑ v : Fin k, pairing2 (z v) (h (-((v : ℕ) : ℤ))) - norm2 (h Q) ^ 2 ≤
      k * (∫ μ in Set.Ico (1 : ℝ) p, (2 * (reduceProfile k f μ : ℝ) - f μ)) + 20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
  classical
  have hp3 : 3 ≤ p := le_trans hk hkp
  have hOneLeKCast : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hf' : isAdmissibleWeight p (reduceProfile k f) := WeightProfileAndTransport.admissible_shave_step k hf
  have hr : isAdmissibleWeight p (f - reduceProfile k f) := WeightProfileAndTransport.admissible_sub_shave_step k hf
  have hm : D.m = logMeasure p := D.measure_eq_canonical hp3
  have hShiftEq : ∀ v : Fin k, (fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) =
      fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω := by
    intro v
    funext ω
    push_cast
    ring
  have hDistBound : ∀ s : ℤ, dist ((E'.h W.mass).eval2 ((s : PrimeFieldClosure p), 1))
      ((k : ℝ≥0) • c.shiftIncrement (D.digitPartition (reduceProfile k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.digitPartition (f - reduceProfile k f) e₂)) ≤ k * δ + 1 := by
    intro s
    have h1 := dist_genericFiber_shift_le c hkp E' hg s fun v => D.digitPartition f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω
    rw [hz] at h1
    have hsum : ∑ v : Fin k, dist (z v) (c.shiftIncrement (D.digitPartition f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤
        k * δ := by
      calc _ ≤ ∑ _v : Fin k, δ := Finset.sum_le_sum fun v _ => hDistLeDelta v
        _ = k * δ := by simp
    have hFLe : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ := fun μ hμ => hfμ μ (by linarith [hμ.1])
    have hFZero : ∀ μ ∈ Set.Ico (1 : ℝ) p, 2 * l < μ → f μ = 0 := by
      intro μ _ hμ
      by_contra hNonzero
      linarith [(hsupp μ hNonzero).2]
    have h2 := fibreInterpInt_dist_le D hk hkp hf hFLe (show (0 : ℝ) ≤ 2 * l by linarith) hFZero he s
    have h3 : 2 * (k : ℝ) * (2 * l) * √(Real.log p) / p ≤ 1 := by
      have : 2 * (k : ℝ) * (2 * l) * √(Real.log p) / p = 4 * k * l * √(Real.log p) / p := by ring
      linarith
    have h4 : dist (c.shiftIncrement (hDataZ p (LevelStepLifting.branchSpace k)
          (fun v => D.digitPartition f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s))
        ((k : ℝ≥0) • c.shiftIncrement (D.digitPartition (reduceProfile k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.digitPartition (f - reduceProfile k f) e₂)) ≤ 1 := by
      rw [← c.pushforward_smul, c.isometry_pushforward.dist_eq]
      linarith
    linarith [dist_triangle ((E'.h W.mass).eval2 ((s : PrimeFieldClosure p), 1)) (c.shiftIncrement (hDataZ p (LevelStepLifting.branchSpace k)
          (fun v => D.digitPartition f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s))
        ((k : ℝ≥0) • c.shiftIncrement (D.digitPartition (reduceProfile k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.digitPartition (f - reduceProfile k f) e₂))]
  have hForallS : ∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.shiftIncrement (D.digitPartition (reduceProfile k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.digitPartition (f - reduceProfile k f) e₂)) ≤ k * δ + 2 := by
    intro s hs
    rcases Finset.mem_insert.1 hs with hsEq | hs
    · rw [hsEq]
      linarith [dist_triangle (h Q) ((E'.h W.mass).eval2 ((Q : PrimeFieldClosure p), 1))
        ((k : ℝ≥0) • c.shiftIncrement (D.digitPartition (reduceProfile k f) (fun ω => e₁ ω + (Q : ZMod p) * e₂ ω) ⊞₂
          D.digitPartition (f - reduceProfile k f) e₂)), hDistBound Q]
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      linarith [hWitness v, hDistBound (-((v : ℕ) : ℤ)), dist_triangle (h (-((v : ℕ) : ℤ)))
        ((E'.h W.mass).eval2 (((-((v : ℕ) : ℤ) : ℤ) : PrimeFieldClosure p), 1))
        ((k : ℝ≥0) • c.shiftIncrement (D.digitPartition (reduceProfile k f) (fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω) ⊞₂
          D.digitPartition (f - reduceProfile k f) e₂))]
  refine ⟨hForallS, ?_⟩
  obtain ⟨T, hTSpec⟩ : ∃ T : ℤ → c.W'.M.F, ∀ s : ℤ,
      T s = D.digitPartition (reduceProfile k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂ D.digitPartition (f - reduceProfile k f) e₂ :=
    ⟨_, fun _ => rfl⟩
  simp only [← hTSpec] at hForallS
  have hint : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, g μ ≤ f μ) →
      Integrable (fun μ => (g μ : ℝ) ^ 2) (logMeasure p) := by
    intro g hgm hgf
    refine Integrable.mono' (integrable_const (l ^ 2)) (hgm.coe_nnreal_real.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    have h1 : (g μ : ℝ) ≤ f μ := by exact_mod_cast hgf μ
    have h0 : (0 : ℝ) ≤ g μ := (g μ).2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [hfl μ]
  have hIntF := hint _ hf'.1 (WeightProfileAndTransport.shaveStep_le k f)
  have hIntR := hint _ hr.1 fun μ => (tsub_le_self : f μ - reduceProfile k f μ ≤ f μ)
  have hsq : ∫ μ, (reduceProfile k f μ : ℝ) ^ 2 ∂logMeasure p + ∫ μ, ((f - reduceProfile k f) μ : ℝ) ^ 2 ∂logMeasure p ≤ 4 * l ^ 2 := by
    rw [← integral_add hIntF hIntR]
    refine le_trans (integral_mono (hIntF.add hIntR) (hint f hf.1 fun _ => le_rfl) fun μ => ?_) hf2
    have hCutLe := WeightProfileAndTransport.shaveStep_le k f μ
    have h0 : (0 : ℝ) ≤ reduceProfile k f μ := (reduceProfile k f μ).2
    have h1 : (reduceProfile k f μ : ℝ) ≤ f μ := by exact_mod_cast hCutLe
    simp only [Pi.add_apply, Pi.sub_apply, NNReal.coe_sub hCutLe]
    nlinarith
  have hNormSq : ∀ s : ℤ, norm2 (T s) ^ 2 =
      ∫ μ, (reduceProfile k f μ : ℝ) ^ 2 ∂logMeasure p + ∫ μ, ((f - reduceProfile k f) μ : ℝ) ^ 2 ∂logMeasure p := by
    intro s
    rw [hTSpec, ShearedWeightedPairing.norm_sq_shear_box_eq_integrals D he (s : ZMod p) hf' hr, hm]
  have hNormLe : ∀ s : ℤ, norm2 (T s) ≤ 2 * l := by
    intro s
    have := hNormSq s
    nlinarith [normOf_nonneg (T s)]
  have hNormV : ∀ v : Fin k, norm2 (c.shiftIncrement (D.digitPartition f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ 2 * l := by
    intro v
    rw [(c.gram_norm_pushforward _ 0).2, hShiftEq v]
    have key : norm2 (D.digitPartition f fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω) ^ 2 ≤ 4 * l ^ 2 := by
      rw [← inner_self, D.inner_eq_integral_mul hf hf (ShearedWeightedPairing.nondegenerate_shear he ((((-((v : ℕ) : ℤ)) : ℤ) : ZMod p))).toPaired, hm]
      calc ∫ μ, ((f μ : ℝ) * f μ) ∂logMeasure p = ∫ μ, (f μ : ℝ) ^ 2 ∂logMeasure p := by simp only [sq]
        _ ≤ 4 * l ^ 2 := hf2
    nlinarith [normOf_nonneg (D.digitPartition f fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω)]
  have hGramV : ∀ v : Fin k, pairing2 (c.shiftIncrement (D.digitPartition f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω))
      ((k : ℝ≥0) • c.shiftIncrement (T (-((v : ℕ) : ℤ)))) = k * ∫ μ, ((f μ : ℝ) * reduceProfile k f μ) ∂logMeasure p := by
    intro v
    rw [inner_smul_right2, (c.gram_norm_pushforward _ _).1, hShiftEq v, hTSpec, ShearedWeightedPairing.gram_shear_box_eq_integral D he _ hf hf' hr, hm,
      NNReal.coe_natCast]
  have hNormSmulSq : norm2 ((k : ℝ≥0) • c.shiftIncrement (T Q)) ^ 2 =
      (k : ℝ) ^ 2 * (∫ μ, (reduceProfile k f μ : ℝ) ^ 2 ∂logMeasure p + ∫ μ, ((f - reduceProfile k f) μ : ℝ) ^ 2 ∂logMeasure p) := by
    rw [normOf_smul, (c.gram_norm_pushforward _ 0).2, mul_pow, hNormSq, NNReal.coe_natCast]
  have hNormSmulLe : ∀ s : ℤ, norm2 ((k : ℝ≥0) • c.shiftIncrement (T s)) ≤ k * (2 * l) := by
    intro s
    rw [normOf_smul, (c.gram_norm_pushforward _ 0).2, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left (hNormLe s) (by positivity)
  have gen : ∀ (xPoint hh X Y : W.M.F) (I : ℝ), pairing2 X Y = I → dist xPoint X ≤ δ → dist hh Y ≤ k * δ + 2 →
      norm2 X ≤ 2 * l → norm2 Y ≤ k * (2 * l) →
      pairing2 xPoint hh ≤ I + ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) := by
    intro xPoint hh X Y I hI hIBound hDistY4 hYBound hDistLe19
    have e1 := inner_sub_le_norm_mul_dist xPoint hh Y
    have e2 := inner_sub_le_norm_mul_dist Y xPoint X
    rw [inner_comm Y xPoint, inner_comm Y X] at e2
    have hnz : norm2 xPoint ≤ 2 * l + δ := by
      have : norm2 xPoint ≤ norm2 X + dist xPoint X := by
        unfold norm2
        linarith [dist_triangle xPoint X 0]
      linarith
    have p1 : norm2 xPoint * dist hh Y ≤ (2 * l + δ) * (k * δ + 2) :=
      mul_le_mul hnz hDistY4 dist_nonneg (by linarith)
    have p2 : norm2 Y * dist xPoint X ≤ k * (2 * l) * δ :=
      mul_le_mul hDistLe19 hIBound dist_nonneg (by positivity)
    linarith
  have hClose : ∀ hh Y : W.M.F, dist hh Y ≤ k * δ + 2 → norm2 Y ≤ k * (2 * l) →
      norm2 Y ^ 2 - norm2 hh ^ 2 ≤ 2 * (k * δ + 2) * (k * (2 * l)) := by
    intro hh Y hDistY4 hDistLe19
    have ha := normOf_nonneg Y
    have hb := normOf_nonneg hh
    have ht : norm2 Y - norm2 hh ≤ k * δ + 2 := by
      have : norm2 Y ≤ norm2 hh + dist Y hh := by
        unfold norm2
        linarith [dist_triangle Y hh 0]
      rw [dist_comm] at this
      linarith
    have hMulLe44 := mul_le_mul_of_nonneg_left ht ha
    have complement_mul_add := mul_le_mul_of_nonneg_left hDistLe19 (by positivity : (0 : ℝ) ≤ 2 * (k * δ + 2))
    nlinarith [sq_nonneg (norm2 Y - norm2 hh)]
  have hVMem : ∀ v : Fin k, -((v : ℕ) : ℤ) ∈
      insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
    fun v => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hSumGram : ∑ v : Fin k, pairing2 (z v) (h (-((v : ℕ) : ℤ))) ≤
      ∑ _v : Fin k, (k * ∫ μ, ((f μ : ℝ) * reduceProfile k f μ) ∂logMeasure p +
        ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ)) :=
    Finset.sum_le_sum fun v _ =>
      gen _ _ _ _ _ (hGramV v) (hDistLeDelta v) (hForallS _ (hVMem v)) (hNormV v) (hNormSmulLe _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSumGram
  have hQEst := hClose (h Q) _ (hForallS Q (Finset.mem_insert_self _ _)) (hNormSmulLe Q)
  rw [hNormSmulSq] at hQEst
  have hWeightBound := reduceProfile_integral_identity k hf
  have hnum : (k : ℝ) * ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) + 2 * (k * δ + 2) * (k * (2 * l)) ≤
      20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
    have hA : (k : ℝ) * δ + 2 ≤ k * (δ + 2) := by nlinarith
    have hMulLe44 : (k : ℝ) * (2 * l + δ) * (k * δ + 2) ≤ k * (2 * l + δ) * (k * (δ + 2)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have complement_mul_add : (k * δ + 2) * (2 * (k * (2 * l))) ≤ (k * (δ + 2)) * (2 * (k * (2 * l))) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    have hPolyLe : (2 * l + δ) * (δ + 2) + 2 * l * δ + 4 * l * (δ + 2) ≤ 20 * (δ + 2) * (l + δ + 2) := by
      nlinarith
    have hMulSq := mul_le_mul_of_nonneg_left hPolyLe (sq_nonneg (k : ℝ))
    nlinarith
  linarith

end ZeroEstimates
