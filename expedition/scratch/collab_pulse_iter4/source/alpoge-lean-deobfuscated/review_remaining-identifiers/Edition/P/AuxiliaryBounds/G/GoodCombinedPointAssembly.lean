/- Reading edition
Shows near-residue conjugate data are nondegenerate and combines two rational approximant
families, under compatible scale conventions, to produce good combined points, including a
rescaled variant.
-/

module
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.ZeroEstimates.M.MixedRadixResidueSplitting
public import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.A.ApproximantFamilyMonotonicity
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.G.GaloisTwistedApproximantCombinations
public import P.AuxiliaryBounds.B.BoxSumMomentsAndScaleRatio
public import P.AuxiliaryBounds.T.TwoConjugateRectangleConeSum
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.GoodPointAssembly
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

open Classical in
theorem nondegenerate_of_conjugatesNearResidues {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)} {V : ν → SampleDomain → 𝓞 L} (h : w.conjugatesNearResidues P n ε E V)
    (i : ν × (L ≃ₐ[ℚ] L)) : Uniform2 (E i) :=
  ZeroEstimates.nondegenerate_apply_of_nondegenerate2 h.1 i

theorem isGoodCombinedPoint_of_two_families (sc : InfiniteDepthScaling) (σ : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] {a₁ a₂ : ℕ → ℝ → ℝ≥0}
    (a : Unit × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {G₀ e₀ : ℝ}
    (J₁ : w.RationalApproximantFamily sc.ω 1 q sc.n a₁ G₀ G₀ e₀ sc.τ e₀) (J₂ : w.RationalApproximantFamily sc.ω σ q sc.n a₂ G₀ G₀ e₀ sc.τ e₀)
    (hcone : ∀ (P : Nat.Primes) (E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n)), (∀ i, Uniform2 (E i)) →
      (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E i)) =
        w.toBase5.cone2 P sc.n a₁ (E ((), 1)) ⊞₂ w.toBase5.cone2 P sc.n a₂ (E ((), σ)))
    (hω : w.Support2 sc.ω) (he₀ : 0 < e₀) (he : 60 * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (hLogRatioLeT : Real.log (G₀ / e₀) ≤ sc.T) (hG : 200 * w.supportedSet * sc.T * G₀ ≤ sc.G)
    (Y : SampleDomain → ResidueVector w.D q) (hY : Uniform2 Y) :
    w.IsGoodCombinedPoint sc a (fun _ => w.galoisIntegerLift 1 Y) (J₁.Y Y ⊞₂ J₂.Y Y) := by
  have hT := sc.hundred_le_T
  have hScaleCondition := sc.threshold_le_half
  have hep := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := sc.power_bound.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hOneLeCardD2 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hc1 : (1 : ℝ) ≤ w.supportedSet := hOneLeCardD2.trans hdc
  have hELeOne : e₀ ≤ 1 := by linarith
  have hGPos2 : (0 : ℝ) < G₀ := by linarith
  have hHundredLe : (100 : ℝ) ≤ w.supportedSet * sc.T := by nlinarith
  obtain ⟨X, hXDef⟩ : ∃ X : ℝ, X = w.supportedSet * sc.T * G₀ := ⟨_, rfl⟩
  have hHundredGLeX : 100 * G₀ ≤ X := by rw [hXDef]; nlinarith
  have hGX : 200 * X ≤ sc.G := by rw [hXDef]; linarith [hG]
  obtain ⟨S, hSDef⟩ : ∃ S : ℝ, S = ((2 : ℕ) : ℝ) * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSDef]; positivity
  have hSLe : S ≤ 6 * G₀ := by rw [hSDef]; push_cast; linarith
  have hpos : 0 < 2 * S / e₀ := by rw [hSDef]; positivity
  have hLogNonneg : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, hSDef]; push_cast; nlinarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have hRatioLe : 2 * S / e₀ ≤ 12 * (G₀ / e₀) := by
      rw [show 12 * (G₀ / e₀) = 12 * G₀ / e₀ by ring]
      exact div_le_div_of_nonneg_right (by linarith) he₀.le
    have h12 : Real.log 12 ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (12 * (G₀ / e₀)) := Real.log_le_log hpos hRatioLe
      _ = Real.log 12 + Real.log (G₀ / e₀) := Real.log_mul (by norm_num) (div_pos hGPos2 he₀).ne'
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨boxInput, hBoxDef⟩ : ∃ boxInput : ℝ, boxInput = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← hBoxDef] at hLogNonneg hL
  obtain ⟨heightBound, hHeightDef⟩ : ∃ heightBound : ℝ, heightBound = ((2 : ℕ) : ℝ) * G₀ + w.supportedSet * ((2 : ℕ) : ℝ) * S * boxInput := ⟨_, rfl⟩
  have hSLLe : S * boxInput ≤ (6 * G₀) * (3 * sc.T) := mul_le_mul hSLe hL hLogNonneg (by positivity)
  have hProdLe : w.supportedSet * (S * boxInput) ≤ 18 * X := by
    have h := mul_le_mul_of_nonneg_left hSLLe (by linarith : (0 : ℝ) ≤ w.supportedSet)
    have e : w.supportedSet * ((6 * G₀) * (3 * sc.T)) = 18 * X := by rw [hXDef]; ring
    linarith
  have hProdNonneg : 0 ≤ w.supportedSet * (S * boxInput) := mul_nonneg (by linarith) (mul_nonneg hS0 hLogNonneg)
  have hHeightEq : heightBound = 2 * G₀ + 2 * (w.supportedSet * (S * boxInput)) := by rw [hHeightDef]; push_cast; ring
  have hHeightNonneg : 0 ≤ heightBound := by rw [hHeightEq]; linarith
  have hHeightLeG : heightBound ≤ sc.G := by rw [hHeightEq]; linarith
  have hTwoSLe : 2 * S ≤ sc.G := by linarith
  have hSLeG2 : S ≤ sc.G := by linarith
  have hCardLeG : (Fintype.card w.D : ℝ) ≤ sc.G := by nlinarith
  have hHundredLeG : (100 : ℝ) ≤ sc.G := hT.trans hScaleCondition
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * heightBound) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.card_le2
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 4 ^ 3) = sc.G ^ 20 / (64 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have hEPowLe : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have hGPowGe : (4096 : ℝ) ≤ sc.G ^ 17 :=
      calc (4096 : ℝ) ≤ 100 ^ 17 := by norm_num
        _ ≤ sc.G ^ 17 := pow_le_pow_left₀ (by norm_num) hHundredLeG 17
    have hSHLe : S * heightBound ≤ sc.G * sc.G := mul_le_mul hSLeG2 hHeightLeG hHeightNonneg (by linarith)
    have hCardSHLe : (Fintype.card w.D : ℝ) * (S * heightBound) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul hCardLeG hSHLe (mul_nonneg hS0 hHeightNonneg) (by linarith)
    have hCardSHELe : (Fintype.card w.D : ℝ) * (S * heightBound) * sc.e ^ 17 ≤ sc.G * (sc.G * sc.G) * 1 :=
      mul_le_mul hCardSHLe hEPowLe (by positivity) (by positivity)
    have hMulLe := mul_le_mul_of_nonneg_right hGPowGe (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * heightBound) * (64 * sc.e ^ 17) =
        4096 * ((Fintype.card w.D : ℝ) * (S * heightBound) * sc.e ^ 17) := by push_cast; ring
    have e2 : sc.G * (sc.G * sc.G) * 1 = sc.G ^ 3 := by ring
    have hPowAdd : sc.G ^ 17 * sc.G ^ 3 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at hCardSHELe
    rw [hPowAdd] at hMulLe
    linarith
  have hFinalBound : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * G₀ +
      w.supportedSet * ((2 : ℕ) : ℝ) * S * Real.log (2 * S / e₀))) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    rw [← hBoxDef, ← hHeightDef]; exact hΛ
  set u : Fin 2 → w.W.M.F := ![J₁.Y Y, J₂.Y Y] with hu
  have hu0 : ∀ i, (u i).mean2 = 0 ∧ w.PathApproximation (u i) G₀ G₀ e₀ := by
    intro i
    fin_cases i
    exacts [⟨Setup2.RationalApproximantFamily.mean2 w J₁ hY, J₁.approx Y hY⟩, ⟨Setup2.RationalApproximantFamily.mean2 w J₂ hY, J₂.approx Y hY⟩]
  obtain ⟨decomp, hDecomp⟩ := w.weighted_box_sum_path_approx (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num) u
    (fun _ => 1) sc.ω hω (fun i _ => (hu0 i).1) (fun i _ => (hu0 i).2) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ hELeOne (by positivity) hSDef hFinalBound
  simp only [one_smul] at decomp hDecomp
  rw [← hBoxDef, ← hHeightDef] at decomp
  have hx : (coneSum Finset.univ u) = J₁.Y Y ⊞₂ J₂.Y Y := DigitPartitions.finsetBoxSum_split_pair u
  rw [hx] at decomp hDecomp
  refine ⟨hx ▸ w.firstMoment_boxSum_eq_zero Finset.univ u (fun i _ => (hu0 i).1),
    Setup2.PathApproximation.mono w decomp hTwoSLe hHeightLeG (by push_cast; linarith), ?_⟩
  have hn₁ := J₁.names Y hY
  have hn₂ := J₂.names Y hY
  refine PrimeWeights2.ForMostGoodPrimes.mono (ω := sc.ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) hn₁ hn₂) hDecomp)
    (by linarith) ?_
  rintro P _ ⟨⟨h₁, h₂⟩, hm⟩ E hE
  have hNondegAll : ∀ i, Uniform2 (E i) := nondegenerate_of_conjugatesNearResidues w hE
  convert_to dist (w.reduce2 P (J₁.Y Y ⊞₂ J₂.Y Y))
      (w.toBase5.cone2 P sc.n a₁ (E ((), 1)) ⊞₂ w.toBase5.cone2 P sc.n a₂ (E ((), σ))) ≤ sc.e using 2
  · exact hcone P E hNondegAll
  have hh₁ : w.nearResidues P sc.n sc.τ (E ((), 1)) (fun o => lift2 (w.galoisConjugateBasis 1) (Y o)) :=
    ⟨hNondegAll _, by simpa only [one_smul] using hE.2 () 1⟩
  have hh₂ : w.nearResidues P sc.n sc.τ (E ((), σ)) (fun o => lift2 (w.galoisConjugateBasis σ) (Y o)) := by
    refine ⟨hNondegAll _, ?_⟩
    have h := hE.2 () σ
    convert h using 4 with o
    exact congrArg (w.primePowerReduction P sc.n) (w.galoisIntegerLift_eq_smul σ Y o)
  have hSumEq : (coneSum Finset.univ fun i => w.reduce2 P (u i)) = w.reduce2 P (J₁.Y Y) ⊞₂ w.reduce2 P (J₂.Y Y) :=
    DigitPartitions.finsetBoxSum_split_pair _
  have hlip := dist_finset_box_sum_le_sum_dist (Finset.univ : Finset (Fin 2)) (fun i => w.reduce2 P (u i))
    ![w.toBase5.cone2 P sc.n a₁ (E ((), 1)), w.toBase5.cone2 P sc.n a₂ (E ((), σ))]
  rw [hSumEq, DigitPartitions.finsetBoxSum_split_pair, Fin.sum_univ_two] at hlip
  have hd₁ : dist (w.reduce2 P (J₁.Y Y)) (w.toBase5.cone2 P sc.n a₁ (E ((), 1))) ≤ e₀ := h₁ _ hh₁
  have hd₂ : dist (w.reduce2 P (J₂.Y Y)) (w.toBase5.cone2 P sc.n a₂ (E ((), σ))) ≤ e₀ := h₂ _ hh₂
  rw [hSumEq] at hm
  calc dist (w.reduce2 P (J₁.Y Y ⊞₂ J₂.Y Y))
        (w.toBase5.cone2 P sc.n a₁ (E ((), 1)) ⊞₂ w.toBase5.cone2 P sc.n a₂ (E ((), σ)))
      ≤ dist (w.reduce2 P (J₁.Y Y ⊞₂ J₂.Y Y)) (w.reduce2 P (J₁.Y Y) ⊞₂ w.reduce2 P (J₂.Y Y)) +
          dist (w.reduce2 P (J₁.Y Y) ⊞₂ w.reduce2 P (J₂.Y Y))
            (w.toBase5.cone2 P sc.n a₁ (E ((), 1)) ⊞₂ w.toBase5.cone2 P sc.n a₂ (E ((), σ))) := dist_triangle _ _ _
    _ ≤ (20 * ((2 : ℕ) : ℝ) * e₀ + sc.e / 4) + (e₀ + e₀) := by
        refine add_le_add hm (hlip.trans ?_)
        exact add_le_add (by simpa [hu] using hd₁) (by simpa [hu] using hd₂)
    _ ≤ sc.e := by push_cast; linarith

theorem isGoodCombinedPoint_of_rescaled_scale (sc sc₁ sc' : InfiniteDepthScaling) (g : ExtendedGridPoint) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y)
    (hc : w.supportedSet ≤ sc.T) (hTLe22 : sc.T ≤ sc'.T) (hEq15 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hLoEq4 : sc'.lo = sc.lo) (hY' : sc'.Y = sc.Y)
    (hτ' : sc'.τ ≤ sc.τ) (hOneLeE4 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (hErrorSumLe3 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.supportedSet * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (hLogBound28 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (hConstants2 : TowerConstants2 g Lp) (iA tA : ℕ) (hiALeTA : iA ≤ tA) (htA : tA ≤ g.K) {targetModulus : ℕ} [NeZero targetModulus]
    (hMeasurable2 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * targetModulus)
    (weightsA : w.VanishingWeights sc₁ 1 targetModulus (g.bandIndicatorProfile iA tA)) (hVanishingWeights : w.VanishingWeights sc σ targetModulus (hConstants2.truncatedDifferenceProfile iA))
    (Y : SampleDomain → ResidueVector w.D targetModulus) (hYNondeg : Uniform2 Y) :
    w.IsGoodCombinedPoint sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => (twoConjugateRectangles σ (g.intervalRect iA tA) (hConstants2.towerRect iA) i.2).toBoundedStep)
      (fun _ => w.galoisIntegerLift 1 Y) (weightsA.Y Y ⊞₂ hVanishingWeights.Y Y) := by
  have hOneLeCardD2 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hc1 : (1 : ℝ) ≤ w.supportedSet := hOneLeCardD2.trans w.card_index_le_scale
  have hGPos : (0 : ℝ) < sc.G := by linarith [sc.hundred_le_T, sc.threshold_le_half]
  have hA1 : IsDecreasingProfile 1 (g.bandIndicatorProfile iA tA) := h1 ▸ weightsA.toBoundedStep
  have hAn : IsDecreasingProfile sc'.n (g.bandIndicatorProfile iA tA) :=
    ⟨hA1.1, hA1.2.1, hA1.2.2.1, fun m hm => hA1.2.2.2 m (le_trans sc'.one_le_n hm)⟩
  have hLocal : IsDecreasingProfile sc'.n (hConstants2.truncatedDifferenceProfile iA) := hn' ▸ hVanishingWeights.toBoundedStep
  have key : ∀ {ω₁ : PrimeWeights2} {n₁ : ℕ} {G₁ e₁ τ₁ : ℝ}
      (J : w.RationalApproximantFamily ω₁ 1 targetModulus n₁ (g.bandIndicatorProfile iA tA) G₁ G₁ e₁ τ₁ e₁), ω₁ = sc.ω → n₁ = 1 → G₁ = sc.G →
      e₁ = sc.e → τ₁ = sc.τ →
      ∃ J' : w.RationalApproximantFamily sc.ω 1 targetModulus 1 (g.bandIndicatorProfile iA tA) sc.G sc.G sc.e sc.τ sc.e, J'.Y = J.Y := by
    intro ω₁ n₁ G₁ e₁ τ₁ J h₁ h₂ h₃ h₄ h₅
    subst h₁ h₂ h₃ h₄ h₅
    exact ⟨J, rfl⟩
  obtain ⟨J₀, hJ₀⟩ := key weightsA.toRationalApproximantFamily hω h1 hG he hτ
  obtain ⟨J₁', hJOne⟩ := Setup2.RationalApproximantFamily.raise_order_of_vanishing w hA1 J₀ sc.one_le_n
  obtain ⟨jMono, hJMono⟩ := Setup2.RationalApproximantFamily.mono w J₁' le_rfl le_rfl le_rfl hτ' le_rfl
  obtain ⟨jBase, hJBase⟩ := Setup2.RationalApproximantFamily.mono w hVanishingWeights.toRationalApproximantFamily le_rfl le_rfl le_rfl hτ' le_rfl
  have hJ₁ : ∃ J : w.RationalApproximantFamily sc'.ω 1 targetModulus sc'.n (g.bandIndicatorProfile iA tA) sc.G sc.G sc.e sc'.τ sc.e, J.Y = weightsA.Y := by
    rw [hEq15, hn']
    exact ⟨jMono, by rw [hJMono, hJOne, hJ₀]⟩
  have hExistsJ : ∃ J : w.RationalApproximantFamily sc'.ω σ targetModulus sc'.n (hConstants2.truncatedDifferenceProfile iA) sc.G sc.G sc.e sc'.τ sc.e, J.Y = hVanishingWeights.Y := by
    rw [hEq15, hn']
    exact ⟨jBase, hJBase⟩
  obtain ⟨K₁, hK₁⟩ := hJ₁
  obtain ⟨K₂, hK₂⟩ := hExistsJ
  have hOmega2 : w.Support2 sc'.ω := hEq15 ▸ hω ▸ weightsA.supported4
  have hEScale : 60 * sc.e ≤ sc'.e := by nlinarith [sc.tPowInvPos]
  have hFourLe : (4 : ℝ) ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have hGScale : 200 * w.supportedSet * sc'.T * sc.G ≤ sc'.G := by
    have h0 : 0 ≤ 50 * w.supportedSet * sc'.T * sc.G := by
      have := sc'.hundred_le_T
      positivity
    nlinarith
  have hres := isGoodCombinedPoint_of_two_families w sc' σ
    (fun i : Unit × (L ≃ₐ[ℚ] L) => (twoConjugateRectangles σ (g.intervalRect iA tA) (hConstants2.towerRect iA) i.2).toBoundedStep) K₁ K₂
    (fun P E hE => TwoConjugateConeSum.two_rect_cone_sum_eq_boxAdd w P sc'.n g σ hConstants2 iA tA hiALeTA htA hAn hLocal E hE) hOmega2 sc.tPowInvPos hEScale
    (by linarith [sc.hundred_le_T, sc.threshold_le_half]) hLogBound28 hGScale Y hYNondeg
  rw [hK₁, hK₂] at hres
  exact hres

end ZeroEstimates.Field.Quantitative2.GoodPointAssembly
