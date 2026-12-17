/- Reading edition
Combines scaling laws for cones and finite box sums with rational approximation estimates
to construct good combined points for coefficients between zero and one.
-/

module

public import P.ZeroEstimates.C.CombinedPointStabilityAndProfileMass
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.R.ResidueConeCombinationLaws

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

theorem smul_boxSum {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type} (c : ℝ≥0) (s : Finset ι)
    (u : ι → X) : c • coneSum s u = coneSum s fun i => c • u i := by
  unfold coneSum
  induction s.toList with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, smul_box, ih]

namespace Setup2
variable (w : Setup2)

theorem firstMoment_boxSum {ι : Type} (s : Finset ι) (u : ι → w.A.M.F) :
    (coneSum s u).mean2 = ∑ i ∈ s, (u i).mean2 := by
  have key : ∀ l : List w.A.M.F, (l.foldr (· ⊞₂ ·) 0).mean2 = (l.map Filtration2.mean2).sum := by
    intro l
    induction l with
    | nil => simpa using Filtration2.first_moment_eq_zero2
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Filtration2.degree_box, ih]
  unfold coneSum
  rw [key, List.map_map, Finset.sum_map_toList]
  rfl

theorem cone_smul_profile (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (c : ℝ≥0)
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    w.cone2 P n (fun m μ => c * a m μ) E = c • w.cone2 P n a E := by
  unfold Setup2.cone2
  split_ifs with h7
  · rw [show (fun m μ => c * a m μ) = c • a from rfl, Cone.layeredDigitSum_smul (w.sys P h7) ha c hE, Core.pushforward_smul]
  · exact (MetricCone.smul_zero2 c).symm

theorem HasPrimeConeSumApproximation.smul {σ : Type} [Fintype σ] [DecidableEq σ] {ω : PrimeWeights2} {n : ℕ} {ε e τ : ℝ}
    {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α)) {V : σ → SampleDomain → ℤ} {x : w.A.M.F}
    (h : w.HasPrimeConeSumApproximation ω n ε e τ a V x) (c : ℝ≥0) :
    w.HasPrimeConeSumApproximation ω n ε (c * e) τ (fun α m μ => c * a α m μ) V (c • x) := by
  unfold Setup2.HasPrimeConeSumApproximation at h ⊢
  refine PrimeWeights2.ForMostGoodPrimes.mono _ h le_rfl fun P _ hP E hE hτ => ?_
  have hP' := hP E hE hτ
  have hCoordNondeg4 : ∀ α, Uniform2 (E α) := (nondegenerate_family_iff.1 hE).1
  unfold Setup2.coneSum2 at hP' ⊢
  have hScaledBoxSumEq : (coneSum Finset.univ fun α => w.cone2 P n (fun m μ => c * a α m μ) (E α)) =
      c • coneSum Finset.univ fun α => w.cone2 P n (a α) (E α) := by
    rw [smul_boxSum]
    congr 1
    funext α
    exact w.cone_smul_profile P (ha α) c (hCoordNondeg4 α)
  rw [ArithmeticModel.reduce_smul, hScaledBoxSumEq, MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left hP' c.2

theorem shiftInvariant_boxSum_scaled {σ : Type} [Fintype σ] [DecidableEq σ] {ω : PrimeWeights2} {n : ℕ} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ} (J : ∀ α, w.RationalApproximantFamily ω (q α) n (a α) R B e τ ε) (ha : ∀ α, IsDecreasingProfile n (a α))
    (U : ∀ α, SampleDomain → ZMod (q α)) (hU : ∀ α, Uniform2 (U α)) (c : σ → ℝ≥0) (hc : ∀ α, c α ≤ 1) {N : ℕ} (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hΛ : 8 * (N * (R + 2)) * N ^ 3 * (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) /
      δ ^ 3 ≤ ω.Λ) :
    (coneSum Finset.univ fun α => c α • (J α).Y (U α)).mean2 = 0 ∧
    (∃ y, IsRat w.d y (2 * (N * (R + 2))) (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) ∧
      dist y (coneSum Finset.univ fun α => c α • (J α).Y (U α)) ≤ 20 * N * e ∧
      w.HasPrimeConeSumApproximation ω n (N * ε + δ) (41 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => lift2 (U α)) y) ∧
    w.HasPrimeConeSumApproximation ω n (N * ε + δ) (21 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => lift2 (U α)) (coneSum Finset.univ fun α => c α • (J α).Y (U α)) := by
  have hs : (Finset.univ : Finset σ).card ≤ N := by rw [Finset.card_univ]; exact hN
  obtain ⟨happ, hcomm⟩ := w.weighted_box_sum_path_approx Finset.univ hs hN1 (fun α => (J α).Y (U α)) c ω
    (fun α _ => (J α).mean (U α) (hU α)) (fun α _ => (J α).approx (U α) (hU α)) (fun α _ => hc α)
    hR hB he he1 hδ rfl hΛ
  have hcard : (Fintype.card σ : ℝ) ≤ N := by exact_mod_cast hN
  have hFirstMomentZero12 : (coneSum Finset.univ fun α => c α • (J α).Y (U α)).mean2 = 0 := by
    rw [w.firstMoment_boxSum]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Filtration2.degree_smul, (J α).mean (U α) (hU α), mul_zero]
  have hAllEvents := ω.forMostGoodPrimes_finset_conj Finset.univ (fun _ => ε)
    (fun α P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ n), IsApproximateReduction τ E (lift2 (U α)) →
      dist (w.A.restrictValue P ((J α).Y (U α))) (w.cone2 P n (a α) E) ≤ e)
    (fun α _ => (J α).names (U α) (hU α))
  have hScaleEstimate12 : ∑ _α : σ, ε + δ ≤ N * ε + δ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hcard hε
    linarith
  have hShiftInvariant2 : w.HasPrimeConeSumApproximation ω n (N * ε + δ) (21 * N * e + δ) τ (fun α m μ => c α * a α m μ) (fun α => lift2 (U α))
      (coneSum Finset.univ fun α => c α • (J α).Y (U α)) := by
    unfold Setup2.HasPrimeConeSumApproximation
    refine PrimeWeights2.ForMostGoodPrimes.mono _ (PrimeWeights2.ForMostGoodPrimes.conj2 _ hAllEvents hcomm) hScaleEstimate12 fun P _ hP E hE hτ => ?_
    obtain ⟨hn, hc'⟩ := hP
    have hCoordNondeg4 : ∀ α, Uniform2 (E α) := (nondegenerate_family_iff.1 hE).1
    unfold Setup2.coneSum2
    have hScaledDistLe : ∀ α, dist (c α • w.A.restrictValue P ((J α).Y (U α)))
        (w.cone2 P n (fun m μ => c α * a α m μ) (E α)) ≤ e := by
      intro α
      rw [w.cone_smul_profile P (ha α) (c α) (hCoordNondeg4 α), MetricCone.dist_smul_smul]
      have h1 := hn α (Finset.mem_univ α) (E α) ⟨hCoordNondeg4 α, hτ α⟩
      have h2 : (c α : ℝ) ≤ 1 := by exact_mod_cast hc α
      exact (mul_le_mul_of_nonneg_right h2 dist_nonneg).trans (by linarith)
    have hsum : ∑ α, dist (c α • w.A.restrictValue P ((J α).Y (U α)))
        (w.cone2 P n (fun m μ => c α * a α m μ) (E α)) ≤ N * e := by
      calc _ ≤ ∑ _α : σ, e := Finset.sum_le_sum fun α _ => hScaledDistLe α
        _ = Fintype.card σ * e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N * e := mul_le_mul_of_nonneg_right hcard he.le
    calc dist (w.A.restrictValue P (coneSum Finset.univ fun α => c α • (J α).Y (U α)))
          (coneSum Finset.univ fun α => w.cone2 P n (fun m μ => c α * a α m μ) (E α))
        ≤ dist (w.A.restrictValue P (coneSum Finset.univ fun α => c α • (J α).Y (U α)))
            (coneSum Finset.univ fun α => c α • w.A.restrictValue P ((J α).Y (U α))) +
          dist (coneSum Finset.univ fun α => c α • w.A.restrictValue P ((J α).Y (U α)))
            (coneSum Finset.univ fun α => w.cone2 P n (fun m μ => c α * a α m μ) (E α)) := dist_triangle _ _ _
      _ ≤ (20 * N * e + δ) + N * e := add_le_add hc' ((dist_finset_box_sum_le_sum_dist _ _ _).trans hsum)
      _ = 21 * N * e + δ := by ring
  refine ⟨hFirstMomentZero12, ?_, hShiftInvariant2⟩
  obtain ⟨y, hy, hApprox32⟩ := happ
  refine ⟨y, hy, hApprox32, ?_⟩
  unfold Setup2.HasPrimeConeSumApproximation at hShiftInvariant2 ⊢
  refine PrimeWeights2.ForMostGoodPrimes.mono _ hShiftInvariant2 le_rfl fun P _ hP E hE hτ => ?_
  calc dist (w.A.restrictValue P y) (w.coneSum2 P n (fun α m μ => c α * a α m μ) E)
      ≤ dist (w.A.restrictValue P y) (w.A.restrictValue P (coneSum Finset.univ fun α => c α • (J α).Y (U α))) +
        dist (w.A.restrictValue P (coneSum Finset.univ fun α => c α • (J α).Y (U α)))
          (w.coneSum2 P n (fun α m μ => c α * a α m μ) E) := dist_triangle _ _ _
    _ ≤ 20 * N * e + (21 * N * e + δ) :=
        add_le_add ((AuxiliaryTheory.PrimeCoordinates.lipschitz_reduce P _ _).trans hApprox32) (hP E hE hτ)
    _ = 41 * N * e + δ := by ring

theorem isGoodCombinedPoint_scaledBoxSum {σ : Type} [Fintype σ] [DecidableEq σ] (sc : InfiniteDepthScaling) {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {R B e τ ε δ : ℝ} (J : ∀ α, w.RationalApproximantFamily sc.ω (q α) sc.n (a α) R B e τ ε) (ha : ∀ α, IsDecreasingProfile sc.n (a α))
    (U : ∀ α, SampleDomain → ZMod (q α)) (hU : ∀ α, Uniform2 (U α)) (c : σ → ℝ≥0) (hc : ∀ α, c α ≤ 1) {N : ℕ} (hN : Fintype.card σ ≤ N) (hN1 : 1 ≤ N)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hΛ : 8 * (N * (R + 2)) * N ^ 3 * (N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e)) /
      δ ^ 3 ≤ sc.ω.Λ)
    (hτ : sc.τ ≤ τ) (hScaleEstimate12 : N * ε + δ ≤ 1 / 10) (hLowDigitSum2 : 41 * N * e + δ ≤ sc.e)
    (hG : 2 * (N * (R + 2)) ≤ sc.G) (hGLarge4 : N * B + 2000 * N * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / e) ≤ sc.G) :
    w.IsGoodCombinedPoint sc (fun α m μ => c α * a α m μ) (fun α => lift2 (U α)) (coneSum Finset.univ fun α => c α • (J α).Y (U α)) := by
  obtain ⟨hFirstMomentZero12, ⟨y, hy, hApprox32, _⟩, hShiftInvariant2⟩ :=
    w.shiftInvariant_boxSum_scaled J ha U hU c hc hN hN1 hR hB he he1 hε hδ hΛ
  have hNCastNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNe : 0 ≤ (N : ℝ) * e := mul_nonneg hNCastNonneg he.le
  unfold Setup2.IsGoodCombinedPoint
  refine ⟨hFirstMomentZero12, ⟨y, hy.mono hG hGLarge4, by linarith⟩, ?_⟩
  unfold Setup2.HasPrimeConeSumApproximation at hShiftInvariant2
  refine PrimeWeights2.ForMostGoodPrimes.mono _ hShiftInvariant2 hScaleEstimate12 fun P _ hP E hE hEvent => ?_
  unfold Setup2.coneSum2 at hP
  exact (hP E hE fun α => (hEvent α).trans hτ).trans (by linarith)

end Setup2

end ZeroEstimates
