/- Reading edition
Shows that box sums of rational approximants over distinct Galois-indexed families give
good combined points, and that goodness transfers under renaming and forces nearby points
within 20e of each other.
-/

module
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.G.GaloisTwistedApproximantCombinations
public import P.AuxiliaryBounds.B.BoxSumMomentsAndScaleRatio
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) {sc : InfiniteDepthScaling}

private theorem prob_ne_comp_le_add_prob_ne {β γ : Type} (E : SampleDomain → β) (f : γ → β) (V V' : SampleDomain → γ) :
    prob (fun o => E o ≠ f (V' o)) ≤ prob (fun o => E o ≠ f (V o)) + prob (fun o => V o ≠ V' o) := by
  unfold prob
  calc pairConsistencyIndicator.real {o | E o ≠ f (V' o)} ≤ pairConsistencyIndicator.real ({o | E o ≠ f (V o)} ∪ {o | V o ≠ V' o}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro o ho
        by_contra hc
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc ho
        exact ho (by rw [hc.1, hc.2])
    _ ≤ pairConsistencyIndicator.real {o | E o ≠ f (V o)} + pairConsistencyIndicator.real {o | V o ≠ V' o} := measureReal_union_le _ _

open Classical in
private theorem Setup2.nondegenerate_component_of_residues {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)} {V : ν → SampleDomain → 𝓞 L} (h : w.conjugatesNearResidues P n ε E V)
    (i : ν × (L ≃ₐ[ℚ] L)) : Uniform2 (E i) :=
  ZeroEstimates.nondegenerate_apply_of_nondegenerate2 h.1 i

open Classical in
private theorem Setup2.nondegenerate_rename_of_residues {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)} {V : ν → SampleDomain → 𝓞 L} (h : w.conjugatesNearResidues P n ε E V) (g : RenamingGroup) :
    Uniform2 fun o i => rename2 g⁻¹ (E i) o :=
  h.1.rename2 g⁻¹

theorem Setup2.good_combined_point_of_boxSum {ν : Type} [Fintype ν] [DecidableEq ν] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → ν × (L ≃ₐ[ℚ] L)) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0)
    (ha : ∀ α, IsDecreasingProfile sc.n (a α)) {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.RationalApproximantFamily sc.ω (e i).2 (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.Support2 sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, SampleDomain → ResidueVector w.D (q i)) (hDataZ : ∀ i ∈ s, Uniform2 (Z i)) (V : ν → SampleDomain → 𝓞 L)
    (hV : ∀ i ∈ s, V (e i).1 = w.galoisIntegerLift 1 (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10)
    (hOneLeE4 : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (hLogRatioLeT : Real.log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ Real.exp sc.T) (hG : 50 * w.supportedSet * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.IsGoodCombinedPoint sc a V (coneSum s fun i => (J i).Y (Z i)) := by
  rename_i hAux38 _
  clear hAux38
  classical
  have hT := sc.hundred_le_T
  have hScaleCondition := sc.threshold_le_half
  have hep := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := sc.power_bound.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hc1 : (1 : ℝ) ≤ w.supportedSet := hOneLeCardD.trans hdc
  have hOneLeN : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNPos : (0 : ℝ) < N := by linarith
  have hGZeroPos : (0 : ℝ) < G₀ := by linarith
  have hNe : (0 : ℝ) ≤ N * e₀ := by positivity
  have heZeroLeMul : e₀ ≤ N * e₀ := le_mul_of_one_le_left he₀.le hOneLeN
  have heZeroLeOne : e₀ ≤ 1 := by linarith
  obtain ⟨S, hSEq⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSEq]; positivity
  have hSLeThreeNG : S ≤ 3 * N * G₀ := by
    have h := mul_le_mul_of_nonneg_left hG₀ (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [hSEq]
    linarith
  have hRatioLeSixNG : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by rw [hSEq]; positivity
  have hLogNonneg : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, hSEq]
    have h := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ G₀ + 2) (by positivity : (0 : ℝ) ≤ N)
    linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have hLogNLeT : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log hNPos hN'
        _ = sc.T := Real.log_exp _
    have h6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos hRatioLeSixNG
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) hNPos).ne' (div_pos hGZeroPos he₀).ne',
            Real.log_mul (by norm_num) hNPos.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨boxInput, hBoxDef⟩ : ∃ boxInput : ℝ, boxInput = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← hBoxDef] at hLogNonneg hL
  obtain ⟨heightBound, hHeightBoundEq⟩ : ∃ heightBound : ℝ, heightBound = N * G₀ + w.supportedSet * N * S * boxInput := ⟨_, rfl⟩
  have hSLBound : S * boxInput ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul hSLeThreeNG hL hLogNonneg (by positivity)
  have hc0 : 0 ≤ w.supportedSet := by linarith
  have hHeightBoundNonneg : 0 ≤ heightBound := by
    rw [hHeightBoundEq]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have h2 : 0 ≤ w.supportedSet * (N : ℝ) * (S * boxInput) := mul_nonneg (by positivity) (mul_nonneg hS0 hLogNonneg)
    nlinarith
  have hOneLeNT : (1 : ℝ) ≤ N * sc.T := one_le_mul_of_one_le_of_one_le hOneLeN (by linarith)
  have hNSqTGNonneg : (0 : ℝ) ≤ N ^ 2 * sc.T * G₀ := by positivity
  have hA : (N : ℝ) * G₀ ≤ N ^ 2 * sc.T * G₀ := by
    have h := mul_le_mul_of_nonneg_left hOneLeNT (by positivity : (0 : ℝ) ≤ N * G₀)
    calc (N : ℝ) * G₀ = N * G₀ * 1 := by ring
      _ ≤ N * G₀ * (N * sc.T) := h
      _ = N ^ 2 * sc.T * G₀ := by ring
  have hB : (1 : ℝ) ≤ N ^ 2 * sc.T * G₀ := le_trans (one_le_mul_of_one_le_of_one_le hOneLeN hG₀) hA
  have hNSqTGLeScaled : N ^ 2 * sc.T * G₀ ≤ w.supportedSet * (N ^ 2 * sc.T * G₀) := le_mul_of_one_le_left hNSqTGNonneg hc1
  have hFiftyScaledLeG : 50 * (w.supportedSet * (N ^ 2 * sc.T * G₀)) ≤ sc.G := by
    have e : 50 * (w.supportedSet * (N ^ 2 * sc.T * G₀)) = 50 * w.supportedSet * (N : ℝ) ^ 2 * sc.T * G₀ := by ring
    rw [e]; exact hG
  have hHeightBoundLeG : heightBound ≤ sc.G := by
    have h1 : w.supportedSet * (N : ℝ) * (S * boxInput) ≤ w.supportedSet * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left hSLBound (by positivity)
    have h2 : (N : ℝ) * G₀ ≤ w.supportedSet * (N ^ 2 * sc.T * G₀) := hA.trans hNSqTGLeScaled
    have h5 : w.supportedSet * N * ((3 * N * G₀) * (3 * sc.T)) = 9 * (w.supportedSet * (N ^ 2 * sc.T * G₀)) := by ring
    have h6 : w.supportedSet * N * S * boxInput = w.supportedSet * N * (S * boxInput) := by ring
    rw [hHeightBoundEq, h6]
    linarith
  have hTwoSLeG : 2 * S ≤ sc.G := by linarith
  have hOneLeNTG : (1 : ℝ) ≤ N * sc.T * G₀ := one_le_mul_of_one_le_of_one_le hOneLeNT hG₀
  have hNX : (N : ℝ) ≤ N ^ 2 * sc.T * G₀ := by
    have h := mul_le_mul_of_nonneg_left hOneLeNTG (by positivity : (0 : ℝ) ≤ N)
    calc (N : ℝ) = N * 1 := by ring
      _ ≤ N * (N * sc.T * G₀) := h
      _ = N ^ 2 * sc.T * G₀ := by ring
  have hNLeG : (N : ℝ) ≤ sc.G := by linarith
  have hCoeffLeScaled : w.supportedSet ≤ w.supportedSet * (N ^ 2 * sc.T * G₀) := le_mul_of_one_le_right hc0 hB
  have hCardDLeG : (Fintype.card w.D : ℝ) ≤ sc.G := by linarith
  have hG : (100 : ℝ) ≤ sc.G := hT.trans hScaleCondition
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * heightBound) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.card_le2
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 2 ^ 3) = sc.G ^ 20 / (8 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have hEPowLe : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have hSixtyFourLeGPow : (64 : ℝ) ≤ sc.G ^ 14 :=
      calc (64 : ℝ) ≤ 100 ^ 14 := by norm_num
        _ ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
    have hNCubeLeGCube : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) hNLeG 3
    have hSLeG3 : S ≤ sc.G := by linarith
    have hSNCubeLe : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul hSLeG3 hNCubeLeGCube (by positivity) (by linarith)
    have hSNCubeHeightLe : S * N ^ 3 * heightBound ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul hSNCubeLe hHeightBoundLeG hHeightBoundNonneg (by positivity)
    have hX : 0 ≤ S * N ^ 3 * heightBound := mul_nonneg (mul_nonneg hS0 (by positivity)) hHeightBoundNonneg
    have hCardSNCubeHeightLe : (Fintype.card w.D : ℝ) * (S * N ^ 3 * heightBound) ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) :=
      mul_le_mul hCardDLeG hSNCubeHeightLe hX (by linarith)
    have hX' : 0 ≤ (Fintype.card w.D : ℝ) * (S * N ^ 3 * heightBound) := mul_nonneg (by positivity) hX
    have hCardProductEPowLe : (Fintype.card w.D : ℝ) * (S * N ^ 3 * heightBound) * sc.e ^ 17 ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) * 1 :=
      mul_le_mul hCardSNCubeHeightLe hEPowLe (by positivity) (by positivity)
    have hGSixNonneg : 0 ≤ sc.G ^ 6 := by positivity
    have hScaledGPowLe := mul_le_mul_of_nonneg_right hSixtyFourLeGPow hGSixNonneg
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * heightBound) * (8 * sc.e ^ 17) =
        64 * ((Fintype.card w.D : ℝ) * (S * N ^ 3 * heightBound) * sc.e ^ 17) := by ring
    have e2 : sc.G * (sc.G * sc.G ^ 3 * sc.G) * 1 = sc.G ^ 6 := by ring
    have hGPowMulEq : sc.G ^ 14 * sc.G ^ 6 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at hCardProductEPowLe
    rw [hGPowMulEq] at hScaledGPowLe
    linarith
  have hHeightRatioBound : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * G₀ + w.supportedSet * N * S * Real.log (2 * S / e₀))) /
      (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    rw [← hBoxDef, ← hHeightBoundEq]; exact hΛ
  obtain ⟨primeWitness, hPrimeWitness⟩ := w.weighted_box_sum_path_approx s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω hω
    (fun i hi => ((J i).outputNode _ (hDataZ i hi)).mean2) (fun i hi => (J i).approx _ (hDataZ i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ heZeroLeOne (by positivity) hSEq hHeightRatioBound
  simp only [one_smul] at primeWitness hPrimeWitness
  rw [← hBoxDef, ← hHeightBoundEq] at primeWitness
  refine ⟨w.firstMoment_boxSum_eq_zero s _ fun i hi => ((J i).outputNode _ (hDataZ i hi)).mean2,
    Setup2.PathApproximation.mono w primeWitness hTwoSLeG hHeightBoundLeG (by linarith), ?_⟩
  have hMostOnSet := PrimeWeights2.forMostGoodPrimes_finset_conj (ω := sc.ω) s (fun _ => ε₀)
    (fun i P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.nearResidues P sc.n sc.τ E (fun o => lift2 (w.galoisConjugateBasis (e i).2) (Z i o)) →
      dist (w.reduce2 P ((J i).Y (Z i))) (w.toBase5.cone2 P sc.n (a (e i)) E) ≤ e₀)
    fun i hi => (J i).names (Z i) (hDataZ i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at hMostOnSet
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have hCardEpsLeNEps : (s.card : ℝ) * ε₀ ≤ N * ε₀ := mul_le_mul_of_nonneg_right hsN hε₀
  have hEpsSumLeTenth : (s.card : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by linarith
  refine PrimeWeights2.ForMostGoodPrimes.mono (ω := sc.ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) hMostOnSet hPrimeWitness) hEpsSumLeTenth ?_
  rintro P _ ⟨hn, hm⟩ E hE
  have hENondeg4 := w.nondegenerate_component_of_residues hE
  have hci := w.boxSum_cone_reindex_eq_univ P sc.n a ha E hE.1 s e he ha0
  have hGatherError : ∀ i ∈ s, prob (fun o => E (e i) o ≠ w.primePowerReduction P sc.n (lift2 (w.galoisConjugateBasis (e i).2) (Z i o))) ≤ sc.τ := by
    intro i hi
    have h1 := hE.2 (e i).1 (e i).2
    rw [hV i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.primePowerReduction P sc.n) (w.galoisIntegerLift_eq_smul (e i).2 (Z i) o)
  calc dist (w.reduce2 P (coneSum s fun i => (J i).Y (Z i))) (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E i))
      = dist (w.reduce2 P (coneSum s fun i => (J i).Y (Z i)))
          (coneSum s fun i => w.toBase5.cone2 P sc.n (a (e i)) (E (e i))) :=
        congrArg (fun z => dist (w.reduce2 P (coneSum s fun i => (J i).Y (Z i))) z) hci.symm
    _ ≤ dist (w.reduce2 P (coneSum s fun i => (J i).Y (Z i))) (coneSum s fun i => w.reduce2 P ((J i).Y (Z i))) +
          dist (coneSum s fun i => w.reduce2 P ((J i).Y (Z i)))
            (coneSum s fun i => w.toBase5.cone2 P sc.n (a (e i)) (E (e i))) := dist_triangle _ _ _
    _ ≤ (20 * N * e₀ + sc.e / 2) +
          ∑ i ∈ s, dist (w.reduce2 P ((J i).Y (Z i))) (w.toBase5.cone2 P sc.n (a (e i)) (E (e i))) :=
        add_le_add hm (dist_finset_box_sum_le_sum_dist _ _ _)
    _ ≤ (20 * N * e₀ + sc.e / 2) + ∑ i ∈ s, e₀ := by
        gcongr with i hi
        exact hn i hi (E (e i)) ⟨hENondeg4 (e i), hGatherError i hi⟩
    _ ≤ sc.e := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hCardEZeroLeNEZero : (s.card : ℝ) * e₀ ≤ N * e₀ := mul_le_mul_of_nonneg_right hsN he₀.le
        linarith

theorem Setup2.IsGoodCombinedPoint.g {ν : Type} [Fintype ν] [DecidableEq ν] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → SampleDomain → 𝓞 L} {x : w.W.M.F} (h : w.IsGoodCombinedPoint sc a V x) (hω : w.Support2 sc.ω)
    (ha : ∀ i, IsDecreasingProfile sc.n (a i)) (hV : ∀ α, Loc (V α)) (g : RenamingGroup) :
    w.IsGoodCombinedPoint sc a (fun α => rename2 g (V α)) (g • x) := by
  rename_i hAux38
  clear hAux38
  classical
  obtain ⟨hm, ⟨y, hy, hd⟩, hM⟩ := h
  refine ⟨?_, ⟨g • y, Setup2.IsRat.g w hy g, ?_⟩, ?_⟩
  · rw [(smul_preserves_law_moment g x).2]; exact hm
  · rw [_root_.dist_smul]; exact hd
  · refine PrimeWeights2.ForMostGoodPrimes.mono (ω := sc.ω) hM le_rfl ?_
    intro P hPrimeMem hQ E hE
    have hP : P ∈ w.SubFamily := hω hPrimeMem
    have hENondeg4 : ∀ i, Uniform2 (E i) := w.nondegenerate_component_of_residues hE
    set E' : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n) := fun i => rename2 g⁻¹ (E i) with hEDef8
    have hRenameEPrime : ∀ i, rename2 g (E' i) = E i := fun i => Locality.rename_rename_inv g (E i)
    have hEPrimeSpec : w.conjugatesNearResidues P sc.n sc.τ E' V := by
      refine ⟨w.nondegenerate_rename_of_residues hE g, fun α τ' => ?_⟩
      have hloc : Loc (fun o => E' (α, τ') o ≠ w.primePowerReduction P sc.n (τ' • V α o)) :=
        (Loc.pair2 ((hENondeg4 (α, τ')).1.rename2 g⁻¹) ((hV α).comp fun v : 𝓞 L => w.primePowerReduction P sc.n (τ' • v))).comp
          fun p => p.1 ≠ p.2
      rw [← prob_rename g hloc]
      have e1 : rename2 g (fun o => E' (α, τ') o ≠ w.primePowerReduction P sc.n (τ' • V α o)) =
          fun o => rename2 g (E' (α, τ')) o ≠ w.primePowerReduction P sc.n (τ' • rename2 g (V α) o) := rfl
      rw [e1, hRenameEPrime (α, τ')]
      exact hE.2 α τ'
    have h1 := hQ E' hEPrimeSpec
    have hcone : ∀ i, w.toBase5.cone2 P sc.n (a i) (E i) = g • w.toBase5.cone2 P sc.n (a i) (E' i) := by
      intro i
      simp only [ZeroEstimates.Setup2.cone2]
      split_ifs with h7
      · rw [← (w.toBase5.core P).shift_increment_renaming_smul2 g,
          (ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.toBase5.sys P h7) (ha i)).eqv g (E' i) ((hENondeg4 i).rename2 g⁻¹), hRenameEPrime i]
      · exact (action_zero g).symm
    have hBoxSumEq : (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E i)) =
        g • coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E' i) := by
      rw [smul_finset_box_sum]; simp only [hcone]
    rw [w.reduceAt_smul_renaming hP g x]
    calc dist (g • w.reduce2 P x) (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E i))
        = dist (g • w.reduce2 P x) (g • coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E' i)) :=
          congrArg (fun z => dist (g • w.reduce2 P x) z) hBoxSumEq
      _ = dist (w.reduce2 P x) (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E' i)) :=
          _root_.dist_smul g _ _
      _ ≤ sc.e := h1

theorem Setup2.IsGoodCombinedPoint.dist_le2 {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {V V' : ν → SampleDomain → 𝓞 L} {x x' : w.W.M.F}
    (h : w.IsGoodCombinedPoint sc a V x) (h' : w.IsGoodCombinedPoint sc a V' x') (hω : w.Support2 sc.ω) (hc : w.supportedSet ≤ sc.T)
    (hDisagreeSmall : ∀ α, prob (fun o => V α o ≠ V' α o) ≤ sc.τ / 2)
    (local_witness : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.conjugatesNearResidues P sc.n (sc.τ / 4) E V) :
    dist x x' ≤ 20 * sc.e := by
  rename_i hAux38
  clear hAux38
  classical
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.eps_pos
  have he := sc.tPowInvPos
  have key : sc.ω.ForMostGoodPrimes (1 / 10 + 1 / 10) fun P => dist (w.reduce2 P x) (w.reduce2 P x') ≤ 2 * sc.e := by
    refine PrimeWeights2.ForMostGoodPrimes.mono (ω := sc.ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, hENondeg, hEGatherError⟩ := local_witness P hP
    have h1 := hx E ⟨hENondeg, fun α τ' => (hEGatherError α τ').trans (by linarith)⟩
    have h2 := hx' E ⟨hENondeg, fun α τ' =>
      (prob_ne_comp_le_add_prob_ne (E (α, τ')) (fun v => w.primePowerReduction P sc.n (τ' • v)) (V α) (V' α)).trans
        (by linarith [hEGatherError α τ', hDisagreeSmall α])⟩
    calc dist (w.reduce2 P x) (w.reduce2 P x')
        ≤ dist (w.reduce2 P x) (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E i)) +
            dist (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a i) (E i)) (w.reduce2 P x') :=
          dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add h1 ((dist_comm _ _).trans_le h2)
      _ = 2 * sc.e := by ring
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by have := sc.hundred_le_T; have := sc.threshold_le_half; linarith
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.dist_le_of_reductions_close hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω hω key
    (by have := scale_ratio_lt_four_fifths w sc hc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end ZeroEstimates.Field.Quantitative2
