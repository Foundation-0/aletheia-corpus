/- Reading edition
Assuming band approximants exist, shows there are thresholds C0 and c0 beyond which
window-indicator families with large moduli satisfy a refinement estimate for level
vectors.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.S.StackedFamilyShiftAndGramBounds
public import P.Zeta.W.WindowIndicatorProductCompatibility
public import P.Zeta.S.ShiftedCellGramSmallness

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.CommonSupportRefinement

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem exists_window_filter_refinement (hH : BandApproximantExists) (c₁ : ℕ) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (B : SampleDomain → ResidueBox (κ := κ) Q) (X : SampleDomain → weightedSimplex 𝓔 N), Uniform2 (pair2 B X) →
      pairing2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (B o) (X o)))
        (partitionValue w.A.toEquivariantModel B) ≤ (sc.T ^ c₁)⁻¹ := by
  classical
  obtain ⟨cF, hCF⟩ := ZetaTheory.SelectedCoordinatePairs.gram_shifted_cell_partition_small hH (c₁ + 1)
  refine ⟨10, cF + c₁ + 100, ?_⟩
  intro C c hC hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hAbsBound hLogBound Q _ hQ hLogQ J B X hU
  have hε := hS.ε_pos
  have hC10 : (10 : ℝ) ≤ C := by exact_mod_cast hC
  obtain ⟨q₀, hQ0Prime, hQ0Lower, hQ0Upper⟩ : ∃ q₀ : ℕ, q₀.Prime ∧ 4 / ε ≤ q₀ ∧ (q₀ : ℝ) ≤ 10 / ε := by
    have hn : ⌈4 / ε⌉₊ ≠ 0 := by
      have : 0 < 4 / ε := by positivity
      exact (Nat.ceil_pos.2 this).ne'
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
    refine ⟨p, hp, ?_, ?_⟩
    · have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 / ε⌉₊ : ℝ) < p := by exact_mod_cast hlt
      linarith
    · have h1 : (⌈4 / ε⌉₊ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (p : ℝ) ≤ 2 * ⌈4 / ε⌉₊ := by exact_mod_cast hle
      have h3 : 2 ≤ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith [hS.epsBound]
      have h4 : (10 : ℝ) / ε = 2 * (4 / ε) + 2 / ε := by ring
      linarith
  have hZetaAux : ∀ α : CoordIndex2 κ m, ZetaTheory.ProductCompatibleRescaling.ProductCompatibility cF sc g q₀ (i₀ - kl) (kl + logTwoSteps) m (windowIndicatorSum g i₀ kl logTwoSteps α) N :=
    fun α => ZetaTheory.MultiLevelApprox.productCompatibility_windowIndicator hE hS hC (by omega) hQ0Prime hQ0Lower hQ0Upper α
  have hTBig : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.prime_power_scale_of_bounds.1
  have hTGeOne : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTBig
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hTGeOne
  have hPowLe : sc.T ^ 100 ≤ sc.T ^ c := pow_le_pow_right₀ hTGeOne (by omega)
  have hTwoPowLe : 2 * sc.T ^ 10 ≤ sc.T ^ 100 := by
    have h1 : sc.T ^ 100 = sc.T ^ 90 * sc.T ^ 10 := by rw [← pow_add]
    have h2 : (2 : ℝ) ≤ sc.T ^ 90 := le_trans (by norm_num) (le_trans hTBig (le_self_pow₀ hTGeOne (by norm_num)))
    rw [h1]; nlinarith [pow_pos hTPos 10]
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      linarith [hS.epsBound]
    have h2 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ hTGeOne (by omega)
    have h4 := hS.alphaSizeBound
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) hTBig
    have h6 : sc.T ^ c ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by positivity) h2
    linarith
  have hNHalfLe : (N : ℝ) / 2 ≤ radius9 := by
    obtain ⟨basePoint⟩ : Nonempty SampleDomain := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.hKeyEq]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : CoordIndex2 κ m := (⟨0, hκ'⟩, 0)
    let e := (X basePoint).1
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have hValEq : (((N - 1 : ℕ) : ZMod N)).val = N - 1 := ZMod.val_natCast_of_lt (by omega)
    have h1 := hAbsBound (e, fun _ => 0) α₁
    have h2 := hAbsBound (e, fun _ => ((N - 1 : ℕ) : ZMod N)) α₁
    simp only [gridLiftInt, ZMod.val_zero, hValEq] at h1 h2
    push_cast [Nat.cast_sub hN1] at h1 h2
    set z : ℤ := (e : CoordIndex2 κ m → ℤ) α₁
    rcases le_or_gt 0 z with hz | hz
    · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
      have h3 := le_abs_self ((N : ℝ) * z + ((N : ℝ) - 1))
      have h4 : (0 : ℝ) ≤ N * z := by positivity
      linarith
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      rw [add_zero] at h1
      have h3 := neg_le_abs ((N : ℝ) * z)
      have h4 : (N : ℝ) * z ≤ -N := by nlinarith
      linarith
  have hQLower : ∀ i, (N : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans ?_ (hQ i)
    have hNNonneg : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) * sc.T ^ 10 = (N / 2) * (2 * sc.T ^ 10) := by ring
      _ ≤ radius9 * sc.T ^ c := by
        apply mul_le_mul hNHalfLe (hTwoPowLe.trans hPowLe) (by positivity) (by linarith)
  have hLogQLe : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (hLogQ i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hTGeOne (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have hNondegImp : ∀ α (B₀ : SampleDomain → ZMod (Q α.2)) (X₀ : SampleDomain → ZMod N), Uniform2 (pair2 B₀ X₀) →
      pairing2 ((J α).toRationalApproximantFamily.toStructuralData.Y (shift2 B₀ (lift2 X₀))) (partitionValue w.A.toEquivariantModel B₀) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
    intro α B₀ X₀ hu
    obtain ⟨hR, hGAux, hp, hFourth, hlLeL, hExp, hmn, hst, hLeOne, hon, hsupp, hqAux, -⟩ := hZetaAux α
    exact hCF w sc g hR hGAux q₀ hp hFourth (i₀ - kl) (kl + logTwoSteps) hlLeL hExp (windowIndicatorSum g i₀ kl logTwoSteps α) m hmn hst hLeOne hon
      hsupp N hqAux (Q α.2) (hQLower α.2) (hLogQLe α.2) (J α) B₀ X₀ hu
  have hApplyAux := ZetaTheory.MultiLevelApprox.gram_stacked_shifted_le_card_mul w (fun α => (J α).toRationalApproximantFamily.toStructuralData) (N := N) (B := B)
    (E := fun ω => (X ω).1) (Ξ := fun ω => (X ω).2) hU (fun e α => (N : ℤ) * e.1 α) hNondegImp
  have hV : (fun ω α => B ω α + (((N : ℤ) * ((X ω).1 : CoordIndex2 κ m → ℤ) α + (((X ω).2 α).val : ℤ) : ℤ) :
      ZMod (Q α.2))) = fun o => shiftModVector 1 (B o) (X o) := by
    funext ω α
    simp [shiftModVector, gridLiftInt]
  rw [hV] at hApplyAux
  have hΘ := hS.theta_ge_hundred
  have hCardLe : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ sc.T := by
    have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by
      simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.kappaLe
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.baseLe2
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have h6 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hlast : sc.T * (sc.T ^ (c₁ + 1))⁻¹ = (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ]
    field_simp
  calc _ ≤ (Fintype.card (CoordIndex2 κ m) : ℝ) * (sc.T ^ (c₁ + 1))⁻¹ := hApplyAux
    _ ≤ sc.T * (sc.T ^ (c₁ + 1))⁻¹ := mul_le_mul_of_nonneg_right hCardLe (by positivity)
    _ = (sc.T ^ c₁)⁻¹ := hlast

end ZetaTheory.Filter.CommonSupportRefinement
