/- Reading edition
For a single marked plane, defines the top and merged-low coordinates of a scaled box,
shows both are balanced maps, and asserts an exponent bounding the resulting combined
family error.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.ZeroEstimates.R.ReducedSupportFiberComparison
public import P.Zeta.A.ApproximationAdditivityAndConeReduction
public import P.Zeta.F.FiberLimitDistanceAverage
public import P.Zeta.S.SinglePlaneExpansionDistribution
public import P.Zeta.R.ReductionMismatchUnionBounds
public import P.Zeta.S.SinglePlaneCopyDecomposition
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
public import P.Zeta.B.BalancedBoxProjectionsAndMoments
import P.Auxiliary.F.FiltrationDiscretizationEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.PairDecomposition

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def topCoordinate (e : PairDecomposition Unit Empty σ) {Q : σ → ℕ} (a : ℕ) (X' : Box (e.scaledModuli a Q)) : ZMod (e.scaledModuli a Q (e.up ())) :=
  X' (e.up ())

theorem topCoordinate_balanced (e : PairDecomposition Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a Q) : isBalancedMap (e.topCoordinate (Q := Q) a) := by
  exact BalancedBoxProjections.proj_balanced (Q := e.scaledModuli a Q) (e.up ())

def mergedLowCoord (e : PairDecomposition Unit Empty σ) {Q : σ → ℕ} (a : ℕ) (X' : Box (e.scaledModuli a Q)) : ZMod (Q (e.lo ())) :=
  ((e.recoveredLowerValue a X' () : ℕ) : ZMod (Q (e.lo ())))

theorem mergedLowCoord_balanced (e : PairDecomposition Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a Q) : isBalancedMap (e.mergedLowCoord (Q := Q) a) := by
  exact BalancedBoxProjections.lower_residue_proj_balanced e ha ()

set_option maxHeartbeats 800000 in
open Classical in
theorem exists_single_plane_expansion_bound : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} (e : PairDecomposition Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a Q), a ≤ 2 →
    ∀ {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → ∀ {Hn : ℝ},
    (∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) → ∀ wi : ℤ, 0 ≤ wi → (wi : ℝ) ≤ Hn →
    (∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) → Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ) →
    Hn * sc.T ^ 4 * Q (e.lo ()) ≤ Q (e.up ()) → ∀ t : ℝ≥0, 1 ≤ t → ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → ∀ R : ℕ, (t : ℝ) * (2 * sc.G + 1) + 4 ≤ R →
    ∀ {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {X Y : ℕ → ℝ → ℝ≥0}
      (hXVanishing : w.VanishingWeights sc (e.scaledModuli a Q (e.up ())) X) (hVanishing : w.VanishingWeights sc (Q (e.lo ())) Y) (δ₀ : ℝ),
    sc.ω.ForMostGoodPrimes (1 / 8) (fun P =>
      ∀ E₁ E₂ : SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (pair2 E₁ E₂) →
        (Function.Injective fun v => ((ν v : ℤ) : algClosureZMod P)) → ((a : ℕ) : algClosureZMod P) ≠ 0 →
        (∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : algClosureZMod P) ≠ 0) →
        ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F,
          (∀ v, z (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) =
            t • (w.cone2 P sc.n (st (e.up ())) (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
              w.cone2 P sc.n (st (e.lo ())) E₂)) →
          dist (((k : ℝ≥0) * t)⁻¹ • supportFiberLimit (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))) z
              ((((wi : ℤ) : algClosureZMod P) + ((a : ℕ) : algClosureZMod P)⁻¹ : algClosureZMod P) : OnePoint (algClosureZMod P)))
            (w.cone2 P sc.n X (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.cone2 P sc.n Y E₂) ≤ δ₀) →
    sc.e ≤ (sc.T ^ c)⁻¹ →
      ControlledApprox (comap2 (e.ex a wi) (e.ex_balanced ha wi)
          (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
            comap2 (e.shearMatrix (ν v)) (e.shear_matrix_balanced (ν v)) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)))
        (add (comap2 (e.topCoordinate a) (e.topCoordinate_balanced ha) hXVanishing.toRationalApproximantFamily.toStructuralData)
          (comap2 (e.mergedLowCoord a) (e.mergedLowCoord_balanced ha) hVanishing.toRationalApproximantFamily.toStructuralData))
        (δ₀ + sc.T ^ (-((1 / 3 : ℝ) ^ 5)) + 30 / t) := by
  refine ⟨1000, ?_⟩
  intro w sc e Q _ a _ ha haBound k ν hν hKCube hkLeT Hn hNuBounds wi hw0 hwH hoff hLogHLe hQ t ht hΛ R hR st J hNearlyUniform sY hXVanishing hVanishing δ₀
    hyp he X' hX'
  open Approximation15 in
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hTPos : 0 < sc.T := by linarith
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hOneLeT : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htPos : 0 < t := lt_of_lt_of_le one_pos ht
  have hkPos2 : 0 < k := by omega
  have hOneLeA : 1 ≤ a := ha.1
  have hOneLeHn : 1 ≤ Hn := le_trans (by exact_mod_cast (hNuBounds ⟨0, hkPos2⟩).1) (hNuBounds ⟨0, hkPos2⟩).2
  have hTSqLePow : sc.T ^ 2 ≤ sc.T ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have heLeInvTSq : sc.e ≤ (sc.T ^ 2)⁻¹ := he.trans (inv_anti₀ (by positivity) hTSqLePow)
  obtain ⟨hFirstBound, -, -, hLastBound⟩ := scale_bounds_of_large_lambda hT hTLeG hOneLeT hΛ
  set shiftedX : SampleDomain → Box Q := fun o => e.ex a wi (X' o) with hShiftedXDef
  have hShiftedNondeg : Uniform2 shiftedX := nondegenerate_comp_balanced (e.ex_balanced ha wi) X' hX'
  obtain ⟨hShiftSpec2, hLow, hShiftBound, hShiftAux⟩ := expansion_pair_properties e ha haBound hw0 hOneLeHn hwH (T := sc.T) (by linarith) hQ hX'
  set z : Fin k → StructuralData w (Box Q) := fun v =>
    comap2 (e.shearMatrix (ν v)) (e.shear_matrix_balanced (ν v)) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) with hzDef
  set pt : ℤ × ℤ := ((a : ℤ) * wi + 1, (a : ℤ)) with offset10
  have hPtValid : admissiblePoint ν pt :=
    ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by simp [offset10]; ring⟩,
      fun v h => hoff v (by simp only [offset10] at h; linear_combination h)⟩
  set S₁ : ℝ := sc.G * sc.T ^ 2 with hS₁
  have hTCubeLeSOne : sc.T ^ 3 ≤ S₁ := by rw [hS₁, pow_succ']; nlinarith [pow_pos hTPos 2]
  have hHundredLeSOne : 100 ≤ S₁ := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 3]
  have hGLeSOne : sc.G ≤ S₁ := by rw [hS₁]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 2]
  set R₁ : ℝ := sc.G + sc.G + 1 / S₁ with hR₁
  set D₁ : ℝ := sc.G + sc.G + 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S₁ with hDOneNonneg2
  set o : ℝ := sc.e + sc.e + 1 / S₁ with ho
  have hVanishingProp : ∀ {modulusA monomialFamily : ℕ} [NeZero modulusA] [NeZero monomialFamily] {a' c' : ℕ → ℝ → ℝ≥0} (hAVanishing : w.VanishingWeights sc modulusA a')
      (hCVanishing : w.VanishingWeights sc monomialFamily c') {B : SampleDomain → ZMod modulusA} {V : SampleDomain → ZMod monomialFamily}, Uniform2 B → Uniform2 V →
      w.PathApproximation (hAVanishing.Y B ⊞₂ hCVanishing.Y V) R₁ D₁ o := by
    intro modulusA monomialFamily _ _ a' c' hAVanishing hCVanishing B V hB hV
    exact pathApprox_add sc.ω hHundredLeSOne hGLeSOne hGLeSOne hGLeSOne hGLeSOne (hFirstBound.trans' (by rw [hS₁])) (hAVanishing.approx _ hB) (hCVanishing.approx _ hV)
  have hZYProp : ∀ X : SampleDomain → Box Q, Uniform2 X → ∀ v, w.PathApproximation ((z v).Y X) R₁ D₁ o := by
    intro X hX v
    rw [hzDef, comap_shear_stack_y_eq_box e J (ν v) X]
    exact hVanishingProp (J _) (J _) (nondegenerate_coord_family (nondegenerate_comp_balanced (e.shear_matrix_balanced (ν v)) X hX) _)
      (nondegenerate_coord_family hX _)
  have hSOnePos : 0 < S₁ := by linarith
  have hInvSOneLe : 1 / S₁ ≤ (sc.T ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by rw [hS₁]; exact le_mul_of_one_le_left (by positivity) (by linarith))
  have hInvTSqLe : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by
    rw [one_div]; refine inv_anti₀ (by norm_num) ?_
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2; norm_num at this ⊢; linarith
  have hInvSOneNonneg : 0 ≤ 1 / S₁ := by positivity
  have hoNonneg : 0 ≤ o := by rw [ho]; linarith
  have hoLeInvTSq : o ≤ 3 * (sc.T ^ 2)⁻¹ := by rw [ho]; linarith
  have hoLeOne : o ≤ 1 := by linarith
  have hOneLeROne : 1 ≤ R₁ := by rw [hR₁]; linarith
  have hLogSOneNonneg : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have hDOneNonneg : 0 ≤ D₁ := by
    rw [hDOneNonneg2]; have : 0 ≤ 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S₁ := mul_nonneg (by linarith) hLogSOneNonneg
    linarith
  have hROneAddOBound : R₁ + o ≤ 2 * sc.G + 1 := by
    have h1 : sc.e ≤ 1 / 100 := sc.power_bound.trans (by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT)
    rw [hR₁, ho]; linarith
  set R₀ : ℕ := ⌈(t : ℝ) * (R₁ + o) + 4⌉₊ with hR₀
  have hRZeroLower : (t : ℝ) * (R₁ + o) + 4 ≤ R₀ := Nat.le_ceil _
  have hRZeroUpper : (R₀ : ℝ) ≤ t * (R₁ + o) + 5 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (t : ℝ) * (R₁ + o) + 4); linarith
  have hRZeroLeR : R₀ ≤ R := by
    apply Nat.ceil_le.2
    have : (t : ℝ) * (R₁ + o) ≤ t * (2 * sc.G + 1) := mul_le_mul_of_nonneg_left hROneAddOBound (by positivity)
    linarith
  have hzProp : ∀ v, HasUniformBoundedApproximation (z v) ((R₀ : ℝ) / t) o := by
    intro v Z hZ
    obtain ⟨u, hu, hdu⟩ := hZYProp Z hZ v
    refine ⟨u, IsBoundedBy.mono hu.range ?_, hdu⟩
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < t)]
    have h1 : (0 : ℝ) ≤ t * o := mul_nonneg (by positivity) hoNonneg
    linarith
  have hShiftedResult := averaged_close_of_radius_le hν hPtValid hkPos2 htPos hRZeroLeR z hzProp shiftedX hShiftedNondeg
  set u : ℝ := sc.T ^ (1 / 100 : ℝ) with hu
  have hu3 : 3 ≤ u := le_trans (by exact_mod_cast hKCube) hkLeT
  have huPowEqT : u ^ (100 : ℕ) = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hHundredLeUPow : (100 : ℝ) ≤ u ^ (99 : ℕ) := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu3 99)
  have hHundredULeT : 100 * u ≤ sc.T := by
    rw [← huPowEqT, show (100 : ℕ) = 99 + 1 from rfl, pow_succ]
    have := mul_le_mul_of_nonneg_right hHundredLeUPow (by linarith : (0 : ℝ) ≤ u); linarith
  have hkLeT2 : (k : ℝ) ≤ sc.T := by linarith
  set heightBound : ℝ := 3 * Hn with hHessianSum
  have hOneLeHeight : 1 ≤ heightBound := by rw [hHessianSum]; linarith
  have hNuAbsBound : ∀ v, |(ν v : ℝ)| ≤ heightBound := fun v => by
    have h0 : (0 : ℝ) ≤ ν v := by exact_mod_cast (by linarith [(hNuBounds v).1] : (0 : ℤ) ≤ ν v)
    rw [abs_of_nonneg h0, hHessianSum]; linarith [(hNuBounds v).2]
  have hLogThreeLeTwo : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hLogHeightLeT : Real.log heightBound ≤ sc.T := by
    rw [hHessianSum, Real.log_mul (by norm_num) (by linarith)]; linarith
  have hwiNonneg : (0 : ℝ) ≤ wi := by exact_mod_cast hw0
  have hOneLeACast : (1 : ℝ) ≤ a := by exact_mod_cast hOneLeA
  have haLeTwo : (a : ℝ) ≤ 2 := by exact_mod_cast haBound
  have hPointAbsBound : |(pt.1 : ℝ)| ≤ heightBound ∧ |(pt.2 : ℝ)| ≤ heightBound := by
    have hAWiNonneg : (0 : ℝ) ≤ a * wi := mul_nonneg (by linarith) hwiNonneg
    have hAWiLeTwoHn : (a : ℝ) * wi ≤ 2 * Hn := (mul_le_mul_of_nonneg_right haLeTwo hwiNonneg).trans (by linarith)
    show |((((a : ℤ) * wi + 1 : ℤ)) : ℝ)| ≤ 3 * Hn ∧ |(((a : ℤ)) : ℝ)| ≤ 3 * Hn
    push_cast
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨r, hrSpec2, hr1, hrSpec⟩ := fiber_limit_dist_le_average (w := w) (sc := sc) (Γ := Box Q) hkPos2 hkLeT2 hν hOneLeHeight hNuAbsBound
    hLogHeightLeT hPtValid hPointAbsBound ht hOneLeROne hDOneNonneg hoNonneg hoLeOne hRZeroLower hRZeroUpper (scale_bounds_of_large_lambda hT hTLeG hOneLeT hΛ).2.1 z shiftedX hShiftedNondeg (hZYProp shiftedX hShiftedNondeg)
  have hUp : Uniform2 fun o => e.topCoordinate a (X' o) := nondegenerate_comp_balanced (e.topCoordinate_balanced ha) X' hX'
  have hMapNondeg : Uniform2 fun o => e.mergedLowCoord a (X' o) := nondegenerate_comp_balanced (e.mergedLowCoord_balanced ha) X' hX'
  set tgt := hXVanishing.Y (fun o => e.topCoordinate a (X' o)) ⊞₂ hVanishing.Y (fun o => e.mergedLowCoord a (X' o)) with hTarget
  have hPathApprox2 : w.PathApproximation tgt R₁ D₁ o := hVanishingProp hXVanishing hVanishing hUp hMapNondeg
  have hShiftedCoordEq : (fun o => e.mergedLowCoord a (X' o)) = fun o => shiftedX o (e.lo ()) := funext fun o => hLow o
  have hB : ∀ v, Uniform2 fun o => e.shearMatrix (ν v) (shiftedX o) (e.up ()) := fun v =>
    nondegenerate_coord_family (nondegenerate_comp_balanced (e.shear_matrix_balanced (ν v)) shiftedX hShiftedNondeg) _
  have hShiftedCoordNondeg : Uniform2 fun o => shiftedX o (e.lo ()) := nondegenerate_coord_family hShiftedNondeg _
  have hUnivBound := sc.ω.forMostGoodPrimes_finset_conj Finset.univ (fun _ => 3 / sc.T) _ (fun v _ =>
    most_primes_cone_sum_close heLeInvTSq (J (e.up ())) (J (e.lo ())) (hB v) hShiftedCoordNondeg)
  have hUpBound := most_primes_cone_sum_close heLeInvTSq hXVanishing hVanishing hUp hMapNondeg
  have hOmegaProp := reduction_injective_and_nonzero sc.ω hν hOneLeHn hNuBounds hOneLeA haBound hw0 hwH hoff
  have hτ : sc.τ ≤ (sc.T ^ 4)⁻¹ / 16 := by
    have heLeHalf : sc.e ≤ 1 / 2 := sc.power_bound.trans (by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith))
    have h1 : sc.e / sc.T ≤ 1 / (2 * sc.T) := by
      rw [div_le_div_iff₀ hTPos (by positivity)]; nlinarith only [heLeHalf, hTPos]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tauBound2
      _ ≤ (1 / (2 * sc.T)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = (sc.T ^ 4)⁻¹ / 16 := by field_simp; ring
  have hInvTPowNonneg : 0 ≤ (sc.T ^ 4)⁻¹ := by positivity
  haveI : Nonempty (Fin k) := ⟨⟨0, hkPos2⟩⟩
  have hForMostPrimes := PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω
      (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hrSpec hyp) hUnivBound) hUpBound) hOmegaProp) le_rfl (Q' := fun P =>
      dist (w.A.restrictValue P r) (w.A.restrictValue P tgt) ≤ 15 / sc.T + o + 10 / t + δ₀) (by
    rintro P hPIn ⟨⟨⟨⟨hP1, hP2⟩, hPowLe⟩, hPLower⟩, hinj, haAux, hLinearFormNotDvd⟩
    obtain ⟨E₁, E₂, hE, hEProp, hESpec⟩ := exists_good_reductions_up_lo e J hShiftedNondeg hPIn
    have hETwoNondeg : Uniform2 E₂ := nondegenerate_snd_of_pair hE
    set y : Fin k → (w.A.res P).M.F := fun v =>
      w.cone2 P sc.n (st (e.up ())) (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
        w.cone2 P sc.n (st (e.lo ())) E₂ with hy
    have hyv : ∀ v, dist (w.A.restrictValue P ((z v).Y shiftedX)) (y v) ≤ 5 / sc.T := by
      intro v
      have hZYEq := comap_shear_stack_y_eq_box e J (ν v) shiftedX
      rw [show (z v).Y shiftedX = _ from hZYEq]
      refine hPowLe v (Finset.mem_univ _) _ E₂ ?_ hETwoNondeg ?_ (hESpec.trans (by linarith))
      · have := nondegenerate_unit_matrix_transform hE (c₁ := 1) ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) isUnit_one
        simpa only [one_mul] using this
      · have h1 := prob_linear_combo_mismatch_le (M := (P : ℕ) ^ sc.n) (E₁ := E₁) (E₂ := E₂) (V₁ := lift2 fun o => shiftedX o (e.up ()))
          (V₂ := lift2 fun o => shiftedX o (e.lo ())) (W := lift2 fun o => e.shearMatrix (ν v) (shiftedX o) (e.up ())) 1 (ν v)
        have h3 : prob (fun o => lift2 (fun o => e.shearMatrix (ν v) (shiftedX o) (e.up ())) o ≠
            1 * lift2 (fun o => shiftedX o (e.up ())) o + ν v * lift2 (fun o => shiftedX o (e.lo ())) o) ≤ (sc.T ^ 4)⁻¹ := by
          simp only [one_mul]
          exact hShiftAux (ν v) (by linarith [(hNuBounds v).1]) (hNuBounds v).2
        simp only [Int.cast_one, one_mul] at h1 h3
        linarith
    have hFirstMomentLe : ∀ v, |(y v).mean2| ≤ 5 / sc.T := by
      intro v
      have h0 : (w.A.restrictValue P ((z v).Y shiftedX)).mean2 = 0 := by
        rw [BalancedBoxProjections.first_moment_reduce_filtration]; exact (z v).mean shiftedX hShiftedNondeg
      have := Filtration2.abs_degree_sub_le_dist (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass)
        (w.A.restrictValue P ((z v).Y shiftedX)) (y v)
      rw [h0, zero_sub, abs_neg] at this
      exact this.trans (hyv v)
    have hNuInjective : Function.Injective fun v : Fin k => (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) :=
      fun v v' h => hinj (OnePoint.coe_injective h)
    set z' : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun p =>
      t • y (Function.invFun (fun v : Fin k => (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))) p) with hz'
    have hZPrimeEval : ∀ v, z' (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) = t • y v := fun v =>
      congrArg (fun x => t • y x) (Function.leftInverse_invFun hNuInjective v)
    set s : algClosureZMod P := ((wi : ℤ) : algClosureZMod P) + ((a : ℕ) : algClosureZMod P)⁻¹ with hs
    have hsNeNu : ∀ v, s ≠ ((ν v : ℤ) : algClosureZMod P) := by
      intro v h
      apply hLinearFormNotDvd v
      push_cast
      rw [← h, hs]
      field_simp
      ring
    have hsMulEq : s * (pt.2 : algClosureZMod P) = (pt.1 : algClosureZMod P) := by
      rw [offset10, hs]; push_cast; field_simp
    have hA := hP1 hinj s hsNeNu hsMulEq y z' hZPrimeEval
    have hH := hP2 E₁ E₂ hE hinj haAux hLinearFormNotDvd z' hZPrimeEval
    have hunit : IsUnit ((a : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := by
      have hnd : ¬ (P : ℕ) ∣ a := fun hd => haAux ((CharP.cast_eq_zero_iff (algClosureZMod P) (P : ℕ) a).2 hd)
      have hcop : Nat.Coprime a ((P : ℕ) ^ sc.n) :=
        Nat.Coprime.pow_right sc.n ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd).symm
      rw [Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime a _).2 hcop
    have hMulNondeg : Uniform2 fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
        (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω := by
      have := nondegenerate_unit_matrix_transform hE (((a : ℤ) * wi + 1 : ℤ) : ZMod ((P : ℕ) ^ sc.n)) hunit
      convert this using 2 with ω
      push_cast; ring
    have hBaseChange2 : prob (fun o => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
        (E₁ o + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o) + E₂ o ≠
          project2 _ (lift2 fun o => e.topCoordinate a (X' o)) o) ≤ 3 * (sc.T ^ 4)⁻¹ := by
      have h1 := prob_linear_combo_mismatch_le (M := (P : ℕ) ^ sc.n) (E₁ := E₁) (E₂ := E₂) (V₁ := lift2 fun o => shiftedX o (e.up ()))
        (V₂ := lift2 fun o => shiftedX o (e.lo ())) (W := lift2 fun o => e.topCoordinate a (X' o)) (a : ℤ) ((a : ℤ) * wi + 1)
      have h3 : prob (fun o => lift2 (fun o => e.topCoordinate a (X' o)) o ≠ (a : ℤ) * lift2 (fun o => shiftedX o (e.up ())) o +
          ((a : ℤ) * wi + 1) * lift2 (fun o => shiftedX o (e.lo ())) o) ≤ 2 * (sc.T ^ 4)⁻¹ := by
        refine le_of_eq_of_le ?_ hShiftBound
        congr 1; funext o; congr 1; simp only [lift2, PairDecomposition.topCoordinate]; ring
      have h2 : prob (fun o => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
          (E₁ o + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o) + E₂ o ≠ project2 _ (lift2 fun o => e.topCoordinate a (X' o)) o) =
          prob (fun o => ((a : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₁ o +
            (((a : ℤ) * wi + 1 : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o ≠ project2 _ (lift2 fun o => e.topCoordinate a (X' o)) o) := by
        congr 1; funext o; congr 1; push_cast; ring
      rw [h2]; linarith
    have hDiffLe : prob (fun o => E₂ o ≠ project2 _ (lift2 fun o => e.mergedLowCoord a (X' o)) o) ≤ 3 * (sc.T ^ 4)⁻¹ := by
      rw [hShiftedCoordEq]; linarith
    have hT' := hPLower _ E₂ hMulNondeg hETwoNondeg hBaseChange2 hDiffLe
    have hsum : (∑ v, (dist (w.A.restrictValue P ((z v).Y shiftedX)) (y v) + |(y v).mean2|)) / k ≤ 10 / sc.T := by
      have hkPos : (0 : ℝ) < k := by exact_mod_cast hkPos2
      rw [div_le_iff₀ hkPos]
      calc (∑ v, (dist (w.A.restrictValue P ((z v).Y shiftedX)) (y v) + |(y v).mean2|)) ≤ ∑ _v : Fin k, 10 / sc.T :=
            Finset.sum_le_sum fun v _ => (add_le_add (hyv v) (hFirstMomentLe v)).trans_eq (by ring)
        _ = 10 / sc.T * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc dist (w.A.restrictValue P r) (w.A.restrictValue P tgt)
        ≤ dist (w.A.restrictValue P r) (((k : ℝ≥0) * t)⁻¹ • supportFiberLimit (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))) z' (s : OnePoint (algClosureZMod P))) +
            dist (((k : ℝ≥0) * t)⁻¹ • supportFiberLimit (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))) z' (s : OnePoint (algClosureZMod P)))
              (w.cone2 P sc.n hNearlyUniform (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.cone2 P sc.n sY E₂) +
            dist (w.cone2 P sc.n hNearlyUniform (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.cone2 P sc.n sY E₂)
              (w.A.restrictValue P tgt) := dist_triangle4 _ _ _ _
      _ ≤ (10 / sc.T + o + 10 / t) + δ₀ + 5 / sc.T := by
          rw [dist_comm _ (w.A.restrictValue P tgt)]
          gcongr
          exact hA.trans (by linarith)
      _ = 15 / sc.T + o + 10 / t + δ₀ := by ring)
  have hLambdaPos : 0 < sc.ω.Λ := by have h6 := pow_pos hTPos 6; linarith
  have hSumBound : 1 / sc.T + 1 / 8 + ∑ _v : Fin k, 3 / sc.T + 3 / sc.T +
      ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / sc.ω.Λ ≤ 1 / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : 1 / sc.T ≤ 1 / 100 := by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    have h2 : (k : ℝ) * (3 / sc.T) ≤ 3 / 100 := by
      have hHundredKLeT : (k : ℝ) * 100 ≤ sc.T := by linarith only [hkLeT, hHundredULeT]
      rw [mul_div_assoc', div_le_div_iff₀ hTPos (by norm_num)]; linarith only [hHundredKLeT]
    have hLogSixHnLeT : Real.log (6 * Hn) ≤ sc.T := by
      rw [Real.log_mul (by norm_num) (by linarith only [hOneLeHn])]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6), hLogHLe, hHundredULeT, hu3]
    have hLogSixHnNonneg : 0 ≤ Real.log (6 * Hn) := Real.log_nonneg (by linarith only [hOneLeHn])
    have h3 : ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) ≤ sc.ω.Λ / 100 := by
      have hKSuccSqLe : ((k : ℝ) + 1) ^ 2 ≤ (2 * sc.T) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hkLeT, hHundredULeT, hT, hu3]) 2
      have hFourLeTCube : (4 : ℝ) ≤ sc.T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3; norm_num at this; linarith
      have hFourTCubeLePow : 4 * sc.T ^ 3 ≤ sc.T ^ 6 := by
        calc 4 * sc.T ^ 3 ≤ sc.T ^ 3 * sc.T ^ 3 := mul_le_mul_of_nonneg_right hFourLeTCube (by positivity)
          _ = sc.T ^ 6 := by ring
      calc ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) ≤ (2 * sc.T) ^ 2 * sc.T := by gcongr
        _ = 4 * sc.T ^ 3 := by ring
        _ ≤ sc.ω.Λ / 100 := hFourTCubeLePow.trans hLastBound
    have h4 : ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / sc.ω.Λ ≤ 1 / 100 := by
      rw [div_le_iff₀ hLambdaPos]; linarith only [h3]
    have h5 : 3 / sc.T ≤ 3 / 100 := by rw [div_le_div_iff₀ hTPos (by norm_num)]; linarith only [hT]
    calc _ ≤ (1 / 100 + 1 / 8 + 3 / 100 + 3 / 100 + 1 / 100 : ℝ) := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have hROneSumLe : R₁ + o + 10 + 2 * (1 / sc.T) ≤ 3 * sc.G := by
    have : 1 / sc.T ≤ 1 / 100 := by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    have h1 : 1 / S₁ ≤ 1 := by linarith only [hInvSOneLe, hInvTSqLe]
    have h2 : sc.e ≤ 1 := sc.power_bound.trans (by linarith only [this])
    rw [hR₁, ho]; linarith only [this, h1, h2, hT, hTLeG]
  have hSt : R₁ + 2 * (1 / sc.T) ≤ 3 * sc.G := by linarith only [hROneSumLe, hoNonneg]
  have hfin := ZeroEstimates.Setup2.dist_le_of_reductions_close (w := w) (x := r) (x' := tgt) (e := 0) ⟨r, hrSpec2, (dist_self r).le⟩ hPathApprox2
    (one_div_pos.2 hTPos) hROneSumLe hSt
    (inv_pos.2 (mul_pos (mul_pos (by norm_num) (by linarith only [hT, hTLeG])) (pow_pos hTPos 2)))
    sc.ω hForMostPrimes ((add_le_add hSumBound (scale_bounds_of_large_lambda hT hTLeG hOneLeT hΛ).2.2.1).trans_lt (by norm_num))
  have hGNeZero : sc.G ≠ 0 := by linarith only [hT, hTLeG]
  have hTNeZero : sc.T ≠ 0 := hTPos.ne'
  have hsq : Real.sqrt (8 * (3 * sc.G) * (8 * (3 * sc.G) * sc.T ^ 2)⁻¹) = 1 / sc.T := by
    rw [show 8 * (3 * sc.G) * (8 * (3 * sc.G) * sc.T ^ 2)⁻¹ = (1 / sc.T) ^ 2 by field_simp]
    exact Real.sqrt_sq (one_div_pos.2 hTPos).le
  rw [hsq] at hfin
  have hTAux := thirty_div_le_neg_rpow hT
  have hEightOLe : 8 * o ≤ 6 / sc.T := by
    have h4 : (sc.T ^ 2)⁻¹ ≤ (4 * sc.T)⁻¹ :=
      inv_anti₀ (by positivity) (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) hTPos.le)
    have h6 : (24 : ℝ) * (4 * sc.T)⁻¹ = 6 / sc.T := by field_simp; ring
    linarith only [hoLeInvTSq, h4, h6]
  have hDivComparison : 24 / (t : ℝ) ≤ 30 / t := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  show dist ((averagedStructuralData hν pt t R z).Y shiftedX) tgt ≤ _
  calc dist ((averagedStructuralData hν pt t R z).Y shiftedX) tgt
      ≤ dist ((averagedStructuralData hν pt t R z).Y shiftedX) ((averagedStructuralData hν pt t R₀ z).Y shiftedX) + dist ((averagedStructuralData hν pt t R₀ z).Y shiftedX) r +
          dist r tgt := dist_triangle4 _ _ _ _
    _ ≤ (4 * o + 4 / t) + (o + 10 / t) + (15 / sc.T + o + 10 / t + δ₀ + 2 * (0 + o + 4 * (1 / sc.T)) + 1 / sc.T) := by
        rw [dist_comm, dist_comm _ r]
        gcongr
    _ ≤ δ₀ + sc.T ^ (-((1 / 3 : ℝ) ^ 5)) + 30 / t := by
        have : 24 / (t : ℝ) = 4 / t + 10 / t + 10 / t := by ring
        have h2 : 24 / sc.T + 8 * o ≤ 30 / sc.T := by
          have h7 : (24 : ℝ) / sc.T + 6 / sc.T = 30 / sc.T := by ring
          linarith only [hEightOLe, h7]
        have h3 : 15 / sc.T + 8 * (1 / sc.T) + 1 / sc.T = 24 / sc.T := by ring
        linarith only [this, h2, h3, hTAux, hDivComparison]

end ZetaTheory.WeightedStepFiberCompatibility.PairDecomposition
