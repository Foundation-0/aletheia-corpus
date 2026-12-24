/- Reading edition
Shows scalar multiplication commutes with finite box sums and cone maps and preserves
decreasing profiles, then combines these to prove weighted sums of witnesses still satisfy
the naming and approximation conditions.
-/

module
public import P.ZeroEstimates.P.ProfilePerturbationData
public import P.ZeroEstimates.W.WeightedBoxSumsOfApproximants
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence
public import P.ZeroEstimates.R.ResidueConeCombinationLaws
public import P.ZeroEstimates.R.ReductionAtPrimeProperties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

private theorem smul_finsetBoxSum2 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type} (c : ℝ≥0)
    (s : Finset ι) (u : ι → X) : c • coneSum s u = coneSum s fun i => c • u i := by
  unfold coneSum
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, smul_box, ih]

private theorem cone_const_mul (w0 : ZeroEstimates.Setup2) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : IsDecreasingProfile n a) (c : ℝ≥0) {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    w0.cone2 P n (fun m μ => c * a m μ) E = c • w0.cone2 P n a E := by
  unfold ZeroEstimates.Setup2.cone2
  split_ifs with h7
  · rw [show (fun m μ => c * a m μ) = c • a from rfl, ZeroEstimates.Cone.layeredDigitSum_smul (w0.sys P h7) ha c hE, Core.pushforward_smul]
  · exact (MetricCone.smul_zero2 c).symm

private theorem isDecreasingProfile_const_mul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (c : ℝ≥0) :
    IsDecreasingProfile n fun m μ => c * a m μ := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun m => (hm m).const_mul c, ⟨c * B, fun m μ => mul_le_mul_of_nonneg_left (hB m μ) c.2⟩,
    fun m μ => mul_le_mul_of_nonneg_left (hmono m μ) c.2, fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

private theorem isDecreasingProfile_zero2 (n : ℕ) : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem first_moment_finset_box_sum2 {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) :
    (coneSum s u).mean2 = ∑ i ∈ s, (u i).mean2 := by
  have key : ∀ l : List w.W.M.F, (l.foldr (· ⊞₂ ·) 0).mean2 = (l.map Filtration2.mean2).sum := by
    intro l
    induction l with
    | nil => simpa using Filtration2.first_moment_eq_zero2
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Filtration2.degree_box, ih]
  unfold coneSum
  rw [key, List.map_map, Finset.sum_map_toList]
  rfl

theorem GaloisConeSumApproximation.smul {ν : Type} [Fintype ν] [DecidableEq ν] {ω : PrimeWeights2} {n : ℕ} {ε e τ : ℝ}
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, IsDecreasingProfile n (a i)) {V : ν → SampleDomain → 𝓞 L} {x : w.W.M.F}
    (h : w.GaloisConeSumApproximation ω n ε e τ a V x) (c : ℝ≥0) :
    w.GaloisConeSumApproximation ω n ε (c * e) τ (fun i m μ => c * a i m μ) V (c • x) := by
  classical
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  unfold Setup2.GaloisConeSumApproximation at h ⊢
  refine PrimeWeights2.ForMostGoodPrimes.mono _ h le_rfl fun P _ hP E hE => ?_
  have hP' := hP E hE
  have hNondegE : ∀ i, Uniform2 (E i) := (nondegenerate_family_iff.1 hE.1).1
  unfold ZeroEstimates.Setup2.coneSum2 at hP' ⊢
  have hScaledSumEq : (coneSum Finset.univ fun i => w.toBase5.cone2 P n (fun m μ => c * a i m μ) (E i)) =
      c • coneSum Finset.univ fun i => w.toBase5.cone2 P n (a i) (E i) := by
    rw [smul_finsetBoxSum2]
    congr 1
    funext i
    exact cone_const_mul w.toBase5 P (ha i) c (hNondegE i)
  rw [w.reduction_smul3, hScaledSumEq]
  erw [MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left hP' c.2

theorem scaled_box_sum_error_bound {ν : Type} [Fintype ν] [DecidableEq ν] {ω : PrimeWeights2} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.RationalApproximantFamily ω i.2 (q i.1) n (a i) R B e τ ε) (ha : ∀ i, IsDecreasingProfile n (a i))
    (U : ∀ α, SampleDomain → ResidueVector w.D (q α)) (hU : ∀ α, Uniform2 (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.Support2 ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.supportedSet * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (coneSum Finset.univ fun i => c i • (J i).Y (U i.1)).mean2 = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.supportedSet * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (coneSum Finset.univ fun i => c i • (J i).Y (U i.1)) ≤ 20 * N * e ∧
      w.GaloisConeSumApproximation ω n (N * ε + δ) (41 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.galoisIntegerLift 1 (U α)) y) ∧
    w.GaloisConeSumApproximation ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.galoisIntegerLift 1 (U α))
      (coneSum Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  have hs : (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.weighted_box_sum_path_approx Finset.univ hs hN1 (fun i => (J i).Y (U i.1)) c ω hω
    (fun i _ => Setup2.RationalApproximantFamily.mean2 w (J i) (hU i.1)) (fun i _ => (J i).approx (U i.1) (hU i.1)) (fun i _ => hc i)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card (ν × (L ≃ₐ[ℚ] L)) : ℝ) ≤ N := by exact_mod_cast hN
  have hFirstMomentZero14 : (coneSum Finset.univ fun i => c i • (J i).Y (U i.1)).mean2 = 0 := by
    rw [w.first_moment_finset_box_sum2]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Filtration2.degree_smul, Setup2.RationalApproximantFamily.mean2 w (J i) (hU i.1), mul_zero]
  have hEachIndex : ∀ i ∈ (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))), ω.ForMostGoodPrimes ε fun P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ n),
      w.nearResidues P n τ E (fun o => lift2 (w.galoisConjugateBasis i.2) (U i.1 o)) →
        dist (w.reduce2 P ((J i).Y (U i.1))) (w.toBase5.cone2 P n (a i) E) ≤ e :=
    fun i _ => (J i).names (U i.1) (hU i.1)
  have hOmegaBound := ω.forMostGoodPrimes_finset_conj Finset.univ (fun _ => ε) _ hEachIndex
  have hScaleEstimate12 : ∑ _i : ν × (L ≃ₐ[ℚ] L), ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hcard hε) δ
  have hShiftInv5 : w.GaloisConeSumApproximation ω n (N * ε + δ) (21 * N * e + δ) τ (fun i m μ => c i * a i m μ) (fun α => w.galoisIntegerLift 1 (U α))
      (coneSum Finset.univ fun i => c i • (J i).Y (U i.1)) := by
    unfold Setup2.GaloisConeSumApproximation
    refine PrimeWeights2.ForMostGoodPrimes.mono _ (PrimeWeights2.ForMostGoodPrimes.conj2 _ hOmegaBound hcomm) hScaleEstimate12 fun P _ hP E hE => ?_
    obtain ⟨hn, hc'⟩ := hP
    have hNondegE : ∀ i, Uniform2 (E i) := by
      letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
      exact (nondegenerate_family_iff.1 hE.1).1
    unfold ZeroEstimates.Setup2.coneSum2
    have hDistLe30 : ∀ i, dist (c i • w.reduce2 P ((J i).Y (U i.1)))
        (w.toBase5.cone2 P n (fun m μ => c i * a i m μ) (E i)) ≤ e := by
      intro i
      rw [cone_const_mul w.toBase5 P (ha i) (c i) (hNondegE i)]
      erw [MetricCone.dist_smul_smul]
      have hpr : prob (fun o => E i o ≠ w.evalOrZero P n (lift2 (w.galoisConjugateBasis i.2) (U i.1 o))) ≤ τ := by
        have h := hE.2 i.1 i.2
        simp only [← w.galoisIntegerLift_eq_smul] at h
        exact h
      have h1 := hn i (Finset.mem_univ i) (E i) ⟨hNondegE i, hpr⟩
      have h2 : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ i, dist (c i • w.reduce2 P ((J i).Y (U i.1)))
        (w.toBase5.cone2 P n (fun m μ => c i * a i m μ) (E i)) ≤ N * e := by
      calc _ ≤ ∑ _i : ν × (L ≃ₐ[ℚ] L), e := Finset.sum_le_sum fun i _ => hDistLe30 i
        _ = Fintype.card (ν × (L ≃ₐ[ℚ] L)) * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.reduce2 P (coneSum Finset.univ fun i => c i • (J i).Y (U i.1)))
          (coneSum Finset.univ fun i => w.toBase5.cone2 P n (fun m μ => c i * a i m μ) (E i))
        ≤ dist (w.reduce2 P (coneSum Finset.univ fun i => c i • (J i).Y (U i.1)))
            (coneSum Finset.univ fun i => c i • w.reduce2 P ((J i).Y (U i.1))) +
          dist (coneSum Finset.univ fun i => c i • w.reduce2 P ((J i).Y (U i.1)))
            (coneSum Finset.univ fun i => w.toBase5.cone2 P n (fun m μ => c i * a i m μ) (E i)) :=
          dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((dist_finset_box_sum_le_sum_dist _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨hFirstMomentZero14, ?_, hShiftInv5⟩
  obtain ⟨y, hy, hYPrimeSpec3⟩ := happ
  refine ⟨y, hy, hYPrimeSpec3, ?_⟩
  unfold Setup2.GaloisConeSumApproximation at hShiftInv5 ⊢
  refine PrimeWeights2.ForMostGoodPrimes.mono _ hShiftInv5 le_rfl fun P _ hP E hE => ?_
  calc dist (w.reduce2 P y) (w.toBase5.coneSum2 P n (fun i m μ => c i * a i m μ) E)
      ≤ dist (w.reduce2 P y) (w.reduce2 P (coneSum Finset.univ fun i => c i • (J i).Y (U i.1))) +
        dist (w.reduce2 P (coneSum Finset.univ fun i => c i • (J i).Y (U i.1)))
          (w.toBase5.coneSum2 P n (fun i m μ => c i * a i m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) := add_le_add ((w.dist_reduceAt_le P _ _).trans hYPrimeSpec3) (hP E hE)
    _ = 41 * N * e + δ := by ring

theorem scaled_box_sum_of_infinite_depth {ν : Type} [Fintype ν] [DecidableEq ν] (sc : InfiniteDepthScaling) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ i : ν × (L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω i.2 (q i.1) sc.n (a i) R B e τ ε) (ha : ∀ i, IsDecreasingProfile sc.n (a i))
    (U : ∀ α, SampleDomain → ResidueVector w.D (q α)) (hU : ∀ α, Uniform2 (U α)) (c : ν × (L ≃ₐ[ℚ] L) → ℝ≥0) (hc : ∀ i, c i ≤ 1)
    {N : ℕ} (hN : Fintype.card (ν × (L ≃ₐ[ℚ] L)) ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.Support2 sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.supportedSet * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (hScaleEstimate12 : N * ε + δ ≤ 1 / 10) (hLowDigitSum2 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (hBudgetLeG : N * B + w.supportedSet * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.IsGoodCombinedPoint sc (fun i m μ => c i * a i m μ) (fun α => w.galoisIntegerLift 1 (U α))
      (coneSum Finset.univ fun i => c i • (J i).Y (U i.1)) := by
  obtain ⟨hFirstMomentZero14, ⟨y, hy, hYPrimeSpec3, _⟩, hShiftInv5⟩ :=
    w.scaled_box_sum_error_bound J ha U hU c hc hN hN1 hR hB he he1 hε hδ hω hΛ
  have hNPos7 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg hNPos7 he.le
  unfold Setup2.IsGoodCombinedPoint
  refine ⟨hFirstMomentZero14, ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans hBudgetLeG⟩, by linarith⟩, ?_⟩
  unfold Setup2.GaloisConeSumApproximation at hShiftInv5
  refine PrimeWeights2.ForMostGoodPrimes.mono _ hShiftInv5 hScaleEstimate12 fun P _ hP E hE => ?_
  unfold ZeroEstimates.Setup2.coneSum2 at hP
  exact (hP E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩).trans (by linarith)

open Classical in
theorem cone_singleConjugate_eq_boxSum {ν : Type} [Fintype ν] (β : (L ≃ₐ[ℚ] L)) (P : Nat.Primes) (n : ℕ)
    {b : ν → ℕ → ℝ → ℝ≥0} (hb : ∀ α, IsDecreasingProfile n (b α)) (E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hE : Uniform2 fun o i => E i o) :
    w.toBase5.coneSum2 P n (singleConjugateProfile β b) E = coneSum Finset.univ fun α => w.toBase5.cone2 P n (b α) (E (α, β)) := by
  unfold ZeroEstimates.Setup2.coneSum2
  have hst : ∀ i, IsDecreasingProfile n (singleConjugateProfile β b i) := by
    intro i
    unfold singleConjugateProfile
    split_ifs
    · exact hb _
    · exact isDecreasingProfile_zero2 n
  rw [← w.toBase5.boxSum_cone_reindex_eq_univ P n (singleConjugateProfile β b) hst E hE Finset.univ (fun α => (α, β))
    (fun i _ j _ h => (Prod.ext_iff.1 h).1)
    (fun i hi => by
      unfold singleConjugateProfile
      rw [if_neg]
      intro h'
      exact hi i.1 (Finset.mem_univ _) (Prod.ext rfl h'.symm))]
  simp [singleConjugateProfile]

theorem weighted_sum_approx_singleConjugate {ν : Type} [Fintype ν] [DecidableEq ν] {ω : PrimeWeights2} {n : ℕ} {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.RationalApproximantFamily ω β (q α) n (a α) R B e τ ε) (ha : ∀ α, IsDecreasingProfile n (a α))
    (U : ∀ α, SampleDomain → ResidueVector w.D (q α)) (hU : ∀ α, Uniform2 (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.Support2 ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.supportedSet * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ ω.Λ) :
    (coneSum Finset.univ fun α => c α • (J α).Y (U α)).mean2 = 0 ∧
    (∃ y, w.IsRat y (2 * (N * (R + 2))) (N * B + w.supportedSet * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (coneSum Finset.univ fun α => c α • (J α).Y (U α)) ≤ 20 * N * e ∧
      w.GaloisConeSumApproximation ω n (N * ε + δ) (41 * N * e + δ) τ (singleConjugateProfile β fun α m μ => c α * a α m μ) (fun α => w.galoisIntegerLift 1 (U α)) y) ∧
    w.GaloisConeSumApproximation ω n (N * ε + δ) (21 * N * e + δ) τ (singleConjugateProfile β fun α m μ => c α * a α m μ) (fun α => w.galoisIntegerLift 1 (U α))
      (coneSum Finset.univ fun α => c α • (J α).Y (U α)) := by
  classical
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  have hs : (Finset.univ : Finset ν).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.weighted_box_sum_path_approx Finset.univ hs hN1 (fun α => (J α).Y (U α)) c ω hω
    (fun α _ => Setup2.RationalApproximantFamily.mean2 w (J α) (hU α)) (fun α _ => (J α).approx (U α) (hU α)) (fun α _ => hc α)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card ν : ℝ) ≤ N := by exact_mod_cast hN
  have hFirstMomentZero14 : (coneSum Finset.univ fun α => c α • (J α).Y (U α)).mean2 = 0 := by
    rw [w.first_moment_finset_box_sum2]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Filtration2.degree_smul, Setup2.RationalApproximantFamily.mean2 w (J α) (hU α), mul_zero]
  have hOmegaBound := ω.forMostGoodPrimes_finset_conj Finset.univ (fun _ => ε)
    (fun α P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ n), w.nearResidues P n τ E (fun o => lift2 (w.galoisConjugateBasis β) (U α o)) →
      dist (w.reduce2 P ((J α).Y (U α))) (w.toBase5.cone2 P n (a α) E) ≤ e)
    (fun α _ => (J α).names (U α) (hU α))
  have hScaleEstimate12 : ∑ _α : ν, ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hε
    linarith
  have hShiftInv5 : w.GaloisConeSumApproximation ω n (N * ε + δ) (21 * N * e + δ) τ (singleConjugateProfile β fun α m μ => c α * a α m μ)
      (fun α => w.galoisIntegerLift 1 (U α)) (coneSum Finset.univ fun α => c α • (J α).Y (U α)) := by
    unfold Setup2.GaloisConeSumApproximation
    refine PrimeWeights2.ForMostGoodPrimes.mono _ (PrimeWeights2.ForMostGoodPrimes.conj2 _ hOmegaBound hcomm) hScaleEstimate12 fun P _ hP E hE => ?_
    obtain ⟨hn, hc'⟩ := hP
    have hNondegE : ∀ i, Uniform2 (E i) := (nondegenerate_family_iff.1 hE.1).1
    rw [w.cone_singleConjugate_eq_boxSum β P n (fun α => isDecreasingProfile_const_mul (ha α) (c α)) E hE.1]
    have hDistLe30 : ∀ α, dist (c α • w.reduce2 P ((J α).Y (U α)))
        (w.toBase5.cone2 P n (fun m μ => c α * a α m μ) (E (α, β))) ≤ e := by
      intro α
      rw [cone_const_mul w.toBase5 P (ha α) (c α) (hNondegE (α, β))]
      erw [MetricCone.dist_smul_smul]
      have hpr : prob (fun o => E (α, β) o ≠ w.evalOrZero P n (lift2 (w.galoisConjugateBasis β) (U α o))) ≤ τ := by
        have h := hE.2 α β
        simp only [← w.galoisIntegerLift_eq_smul] at h
        exact h
      have h1 := hn α (Finset.mem_univ α) (E (α, β)) ⟨hNondegE (α, β), hpr⟩
      have h2 : (c α : ℝ) ≤ 1 := by exact_mod_cast hc α
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ α, dist (c α • w.reduce2 P ((J α).Y (U α)))
        (w.toBase5.cone2 P n (fun m μ => c α * a α m μ) (E (α, β))) ≤ N * e := by
      calc _ ≤ ∑ _α : ν, e := Finset.sum_le_sum fun α _ => hDistLe30 α
        _ = Fintype.card ν * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.reduce2 P (coneSum Finset.univ fun α => c α • (J α).Y (U α)))
          (coneSum Finset.univ fun α => w.toBase5.cone2 P n (fun m μ => c α * a α m μ) (E (α, β)))
        ≤ dist (w.reduce2 P (coneSum Finset.univ fun α => c α • (J α).Y (U α)))
            (coneSum Finset.univ fun α => c α • w.reduce2 P ((J α).Y (U α))) +
          dist (coneSum Finset.univ fun α => c α • w.reduce2 P ((J α).Y (U α)))
            (coneSum Finset.univ fun α => w.toBase5.cone2 P n (fun m μ => c α * a α m μ) (E (α, β))) :=
          dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((dist_finset_box_sum_le_sum_dist _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨hFirstMomentZero14, ?_, hShiftInv5⟩
  obtain ⟨y, hy, hYPrimeSpec3⟩ := happ
  refine ⟨y, hy, hYPrimeSpec3, ?_⟩
  unfold Setup2.GaloisConeSumApproximation at hShiftInv5 ⊢
  refine PrimeWeights2.ForMostGoodPrimes.mono _ hShiftInv5 le_rfl fun P _ hP E hE => ?_
  calc dist (w.reduce2 P y) (w.toBase5.coneSum2 P n (singleConjugateProfile β fun α m μ => c α * a α m μ) E)
      ≤ dist (w.reduce2 P y) (w.reduce2 P (coneSum Finset.univ fun α => c α • (J α).Y (U α))) +
        dist (w.reduce2 P (coneSum Finset.univ fun α => c α • (J α).Y (U α)))
          (w.toBase5.coneSum2 P n (singleConjugateProfile β fun α m μ => c α * a α m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) := add_le_add ((w.dist_reduceAt_le P _ _).trans hYPrimeSpec3) (hP E hE)
    _ = 41 * N * e + δ := by ring

theorem isGoodCombinedPoint_singleConjugate {ν : Type} [Fintype ν] [DecidableEq ν] (sc : InfiniteDepthScaling) {q : ν → ℕ}
    [∀ α, NeZero (q α)] {β : (L ≃ₐ[ℚ] L)} {a : ν → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ}
    (J : ∀ α, w.RationalApproximantFamily sc.ω β (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, IsDecreasingProfile sc.n (a α))
    (U : ∀ α, SampleDomain → ResidueVector w.D (q α)) (hU : ∀ α, Uniform2 (U α)) (c : ν → ℝ≥0) (hc : ∀ α, c α ≤ 1)
    {N : ℕ} (hN : Fintype.card ν ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ) (hω : w.Support2 sc.ω)
    (hΛ : (Fintype.card w.D : ℝ) * (8 * (N * (R + 2)) * N ^ 3 * (N * B + w.supportedSet * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e))) / δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (hScaleEstimate12 : N * ε + δ ≤ 1 / 10) (hLowDigitSum2 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (hBudgetLeG : N * B + w.supportedSet * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.IsGoodCombinedPoint sc (singleConjugateProfile β fun α m μ => c α * a α m μ) (fun α => w.galoisIntegerLift 1 (U α))
      (coneSum Finset.univ fun α => c α • (J α).Y (U α)) := by
  obtain ⟨hFirstMomentZero14, ⟨y, hy, hYPrimeSpec3, _⟩, hShiftInv5⟩ :=
    w.weighted_sum_approx_singleConjugate J ha U hU c hc hN hN1 hR hB he he1 hε hδ hω hΛ (τ := τ)
  have hNPos7 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg hNPos7 he.le
  unfold Setup2.IsGoodCombinedPoint
  refine ⟨hFirstMomentZero14, ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hG, hy.ht.trans hBudgetLeG⟩, by linarith⟩, ?_⟩
  unfold Setup2.GaloisConeSumApproximation at hShiftInv5
  refine PrimeWeights2.ForMostGoodPrimes.mono _ hShiftInv5 hScaleEstimate12 fun P _ hP E hE => ?_
  unfold ZeroEstimates.Setup2.coneSum2 at hP
  exact (hP E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩).trans (by linarith)

end Setup2

end ZeroEstimates.Field.Quantitative2
