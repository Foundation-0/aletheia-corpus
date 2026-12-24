/- Reading edition
Proves that list folding preserves approximate boundedness linearly in length, then
derives approximate boundedness of scaled filtration families from injective integer
encodings under logarithmic size and parameter bounds.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates
public import P.ZeroEstimates.R.RationalApproximationOfLatticeVectors
public import P.Zeta.E.EntropyBoundForEncodings
public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ImportedBelow

open ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem exists_bounded_approx_foldr {w : ZeroEstimates.Setup2} {R δ : ℝ}
    (l : List w.A.M.F) (h : ∀ x ∈ l, ∃ u : w.A.M.F, IsBoundedBy u R ∧ dist u x ≤ δ) :
    ∃ u : w.A.M.F, IsBoundedBy u (l.length * R) ∧ dist u (l.foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  induction l with
  | nil => exact ⟨0, by simpa using GenericFiberSampling.isBoundedBy_zero (le_refl (0:ℝ)), by simp⟩
  | cons a t ih =>
    obtain ⟨u, hu, hd⟩ := h a (by simp)
    obtain ⟨u', hu', hd'⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨u ⊞₂ u', ?_, ?_⟩
    · have := hu.box hu'
      simp only [List.length_cons, Nat.cast_succ]
      convert this using 1; ring
    · simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
      calc dist (u ⊞₂ u') (a ⊞₂ t.foldr (· ⊞₂ ·) 0) ≤ dist u a + dist u' (t.foldr (· ⊞₂ ·) 0) := MetricCone.dist_box_eq_of_compatible _ _ _ _
        _ ≤ δ + t.length * δ := add_le_add hd hd'
        _ = (t.length + 1) * δ := by ring

theorem exists_const_filtered_shift {w : ZeroEstimates.Setup2} {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (c : ℝ≥0) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hH : ∀ X : SampleDomain → Γ, Uniform2 X → ∀ i < m, H (fun o => prefixRows v i (T (X o))) ≤ σ ^ 2) :
    TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul c (filterFamily (w := w) m v T)) (c * (m * (20 * σ * (1 + Real.log (σ / δ))))) (c * (m * δ)) := by
  intro X hX
  have hl : ∀ x ∈ ((Finset.range m).toList.map fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o))),
      ∃ u : w.A.M.F, IsBoundedBy u (20 * σ * (1 + Real.log (σ / δ))) ∧ dist u x ≤ δ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' : i < m := by simpa using hi
    obtain ⟨y, hy, hYProp, -⟩ := exists_rat_near_partition w.additionLawsExistIff (Z := fun o => prefixRows v i (T (X o)))
      (Loc.comp hX.1 (fun x => prefixRows v i (T x))) hσ hδ hδ₁ (hH X hX i hi')
    exact ⟨y, hy.range, hYProp⟩
  obtain ⟨u, hu, hd⟩ := exists_bounded_approx_foldr _ hl
  have hlen : (((Finset.range m).toList.map fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o))).length : ℝ) = m := by
    simp
  rw [hlen] at hu hd
  refine ⟨c • u, ?_, ?_⟩
  · simpa [mul_assoc] using hu.smul c
  · show dist (c • u) (c • filterSum v T X) ≤ _
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left hd c.2

theorem approx_bounded_of_encoding_bound {w : ZeroEstimates.Setup2} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (CoordIndex2 κ m → ℤ)}
    (hinj : Function.Injective (gridLiftInt 𝓔 N)) {radius9 : ℝ} (h1 : 1 ≤ radius9) (hR : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9)
    (v : IntegralProjectivePoint) (c : ℝ≥0) {σ δ : ℝ} (hσ : 1 ≤ σ) (hKappaLogLeSq : κ * (m + 1) * Real.log (3 * radius9) ≤ σ ^ 2)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul c (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) (c * (m * (20 * σ * (1 + Real.log (σ / δ)))))
      (c * (m * δ)) :=
  exists_const_filtered_shift v _ c hσ hδ hδ₁ fun X hX i _ =>
    (entropy_le_of_measurable hX.1 (fun ω ω' h => by simp only [h])).trans
      ((EntropyEstimate.entropy_le_log_three_bound hinj h1 hR X hX).trans hKappaLogLeSq)

theorem approx_bounded_of_param_bounds {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} (hc : 1 ≤ c)
    {ε Θ : ℝ} {r κ m N : ℕ} [NeZero N] {ϖ : ℝ≥0} {i₀ kl logTwoSteps : ℕ}
    (hSetup16 : FilterParameterBounds 8 c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps)
    {𝓔 : Finset (CoordIndex2 κ m → ℤ)} (hinj : Function.Injective (gridLiftInt 𝓔 N))
    {radius9 : ℝ} (hEntryBound14 : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) (hLogBoundLe3 : Real.log radius9 ≤ Θ ^ 2)
    {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ 8 ≤ R) (hϖ : 0 < (ϖ : ℝ))
    {sc' : InfiniteDepthScaling} (hT : sc'.T = sc.T) (v : IntegralProjectivePoint) :
    TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) (R / ϖ) (PrimePowerApproximation.lowDigitSum sc' 2) := by
  have hΘ : (100 : ℝ) ≤ Θ := hSetup16.theta_ge_hundred
  have hm1 : 1 ≤ m := hSetup16.one_le_m3
  have hOneLeM : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hMLeTheta : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hSetup16.mLeR) hSetup16.r_le
  have hKappaLe : (κ : ℝ) ≤ Θ := hSetup16.kappaLe
  have hTGe : (100 : ℝ) ≤ sc'.T := sc'.hundred_le_T
  have hTPos : (0 : ℝ) < sc'.T := by linarith
  have hLogTLe : Real.log sc'.T ≤ Θ := by
    have hε0 : 0 < ε := hSetup16.ε_pos
    have hEpsLe : ε ≤ 1 / 10 := hSetup16.epsBound
    have hOneLeDiv : (1 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hp : (1 : ℝ) ≤ (8 / ε) ^ r := one_le_pow₀ hOneLeDiv
    have hTLePow2 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by rw [← hT]; linarith) (by omega)
    have hN := hSetup16.alphaSizeBound
    push_cast at hN
    have hTLeN : sc'.T ≤ (N : ℝ) := by
      rw [hT]
      have : sc.T ^ c ≤ (8 / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by rw [← hT] at *; positivity) hp
      linarith
    exact (Real.log_le_log hTPos hTLeN).trans hSetup16.logNLe
  set maxBound : ℝ := max radius9 1 with hMaxBound3
  have h1 : 1 ≤ maxBound := le_max_right _ _
  have hR' : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ maxBound := fun x α => (hEntryBound14 x α).trans (le_max_left _ _)
  have hLogMaxBoundLeThetaSq : Real.log maxBound ≤ Θ ^ 2 := by
    rcases le_total radius9 1 with h | h
    · rw [hMaxBound3, max_eq_right h, Real.log_one]; positivity
    · rw [hMaxBound3, max_eq_left h]; exact hLogBoundLe3
  set σ : ℝ := 2 * Θ ^ 2 with hSigmaEq6
  have hσ : 1 ≤ σ := by nlinarith
  have hKappaLogLeSq : (κ : ℝ) * (m + 1) * Real.log (3 * maxBound) ≤ σ ^ 2 := by
    have hLogBound : Real.log (3 * maxBound) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hLogNonneg : 0 ≤ Real.log (3 * maxBound) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hKappaLe (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * maxBound) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
      mul_le_mul e1 hLogBound hLogNonneg (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have hProdBound : Θ * (Θ + 1) * (Θ ^ 2 + 2) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul f1 f2 (by positivity) (by positivity)
    have hSqEq : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [hSigmaEq6]; ring
    linarith
  have he0 : 0 < PrimePowerApproximation.lowDigitSum sc' 2 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have he1 : PrimePowerApproximation.lowDigitSum sc' 2 ≤ 1 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hLogDigit : Real.log (PrimePowerApproximation.lowDigitSum sc' 2) = -((1 / 3 : ℝ) ^ 2) * Real.log sc'.T := by
    unfold PrimePowerApproximation.lowDigitSum; rw [Real.log_rpow hTPos]
  set δ : ℝ := PrimePowerApproximation.lowDigitSum sc' 2 / (4 * m) with hDeltaDef
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [hDeltaDef, div_le_one (by positivity)]; nlinarith
  have h := approx_bounded_of_encoding_bound (w := w) hinj h1 hR' v (nodeWeight v) hσ hKappaLogLeSq hδ hδ₁
  have hFactorLeFour : ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [nodeWeight]
  have hFactorNonneg : (0 : ℝ) ≤ ((nodeWeight v : ℝ≥0) : ℝ) := (nodeWeight v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + (1 / 9) * Real.log sc'.T := by
    have : σ / δ = σ * (4 * m) / PrimePowerApproximation.lowDigitSum sc' 2 := by rw [hDeltaDef]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), hLogDigit]
    ring
  have hLogSigmaLeSubOne : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hLogFourMLe : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hLogSigmaNonneg : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have hLogFourMNonneg : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have hLogTNonneg : 0 ≤ Real.log sc'.T := Real.log_nonneg (by linarith)
  have hLogNonneg2 : 0 ≤ 1 + Real.log (σ / δ) := by rw [hL]; positivity
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 2 := by
    rw [hL]; rw [hSigmaEq6] at hLogSigmaLeSubOne; nlinarith
  have hrange : ((nodeWeight v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have hMulBound : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have hMBound : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (3 * Θ ^ 2)) :=
      mul_le_mul hMLeTheta hMulBound (by positivity) (by positivity)
    have hCeilBound : ((nodeWeight v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) :=
      mul_le_mul hFactorLeFour hMBound (by positivity) (by norm_num)
    have hEqPow : 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) = 480 * Θ ^ 5 := by rw [hSigmaEq6]; ring
    have hPowLe : 480 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (480 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 480 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have hPowLeRatio : Θ ^ 8 ≤ (R : ℝ) / ϖ := by rw [le_div_iff₀ hϖ]; linarith
    linarith
  have hFinalBound : ((nodeWeight v : ℝ≥0) : ℝ) * (m * δ) ≤ PrimePowerApproximation.lowDigitSum sc' 2 := by
    have : (m : ℝ) * δ = PrimePowerApproximation.lowDigitSum sc' 2 / 4 := by rw [hDeltaDef]; field_simp
    rw [this]; nlinarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, IsBoundedBy.mono hu hrange, hd.trans hFinalBound⟩

end ZetaTheory.ImportedBelow
