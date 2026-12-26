/- Reading edition
Rewrites a paired fiber element at an integer residue as a box sum of shifted and
unshifted layered digit sums, then proves an inverse-scale-power prime approximation bound
for marked model fiber sums.
-/

module

public import P.Zeta.O.OppositeCellStability
public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.ZeroEstimates.L.LayeredDigitSumProjectiveIdentities
public import P.PrimeCoordinates.M.MassNormalizedLevelSpanInvariance
public import P.Zeta.T.TwistedStackReductionApprox
public import P.Zeta.L.LayeredShearReduction
public import P.Zeta.D.DigitReductionForGoodPrimes

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.FiberElementPrimeApprox

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.GradedFamilies2

private theorem pairedFiber_at_int_eq_box {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}
    (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (h : ∀ m, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
    (v : ℤ) :
    pairedCone S n a c E₁ E₂ (((v : ZMod p)) : OnePoint (ZMod p)) =
      layeredDigitSum S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ layeredDigitSum S n c E₂ := by
  rw [layeredDigitSum_shear_congr_mod S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

open Classical in
theorem fiberElement_prime_approx_bound (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ s : ℤ, (|s| : ℝ) ≤ H →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
      sc.ω.ForMostGoodPrimes (sc.T ^ c₁)⁻¹ fun P => ∀ (hPrimeGeSeven : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Bounds5 sc.τ E (fun α => lift2 fun o => liftAdd (B' o) (Z o) α) →
          (∀ v : Fin k, ∃ fixedRemainder : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer fixedRemainder ∧
            dist (w.A.restrictValue P ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v) N).Y (pair2 B' Z)))
              ((w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
                (fun π => pairedCone (w.sys P hPrimeGeSeven) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
                  ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
                (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ fixedRemainder)) ≤
              (sc.T ^ c₁)⁻¹) ∧
          (∃ fixedTerm : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer fixedTerm ∧
            dist (w.A.restrictValue P (partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂ partitionValue w.A.toEquivariantModel (restrictLower e B')))
              ((w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
                (fun π => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) (E (e.lo π)))
                (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ fixedTerm)) ≤
              (sc.T ^ c₁)⁻¹) ∧
          (dist (w.A.restrictValue P ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))))
              ((w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
                (fun π => pairedCone (w.sys P hPrimeGeSeven) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
                  (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
                (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤
              (sc.T ^ c₁)⁻¹) := by
  obtain ⟨thresholdA, hA⟩ := ZetaTheory.IsAdmissibleZeta.TwistedStackApprox.twistedStack_approx_and_reduction_le (c₁ + 2)
  obtain ⟨thresholdP, hP⟩ := ZetaTheory.IsAdmissibleZeta.LayeredShearReduction.reduced_shear_layered_dist_le (c₁ + 2)
  obtain ⟨thresholdI, hI⟩ := ZetaTheory.IsAdmissibleZeta.DigitReduction3.most_primes_digit_approx (c₁ + 2)
  refine ⟨max thresholdA (max thresholdP thresholdI), ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS J k ν hk hν s hs B' Z hU
  have hThresholdALe : thresholdA ≤ c := le_trans (le_max_left _ _) hc
  have hThresholdPLe : thresholdP ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hThresholdILe : thresholdI ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hNondegCombinedBZ : Uniform2 fun o => liftAdd (B' o) (Z o) :=
    TransferCertificate.nondegenerate_comp_balanced (shiftAdd_isBalanced (Q := Q) (N := N)) _ hU
  have hLocBPrime : Loc B' := hU.1.comp Prod.fst
  have h1 := fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) =>
    hP c hThresholdPLe w sc g hR hG e st m l L q₀ N Q H hCS J (ν v) (hν v) B' Z hU
  have h2 := hI c hThresholdILe w sc g hR hG e st m l L q₀ N Q H hCS B' Z hU
  have h3 := (hA c hThresholdALe w sc g hR hG e st m l L q₀ N Q H hCS J s hs _ hNondegCombinedBZ).2
  have hMostGoodPrimes := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω
    (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.forMostGoodPrimes_finset_conj (ω := sc.ω) Finset.univ (fun _ => (sc.T ^ (c₁ + 2))⁻¹) _ h1) h2) h3
  have hInvPowSuccLe : (sc.T ^ (c₁ + 2))⁻¹ ≤ (sc.T ^ c₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have hKLeT : (k : ℝ) ≤ sc.T := by
    refine hk.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hKAddTwoMulInvSqLeOne : ((k : ℝ) + 2) * (sc.T ^ 2)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith
  have hy : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
  have hsplit : (sc.T ^ (c₁ + 2))⁻¹ = (sc.T ^ c₁)⁻¹ * (sc.T ^ 2)⁻¹ := by rw [pow_add, mul_inv]
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hMostGoodPrimes ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsplit]
    have := mul_le_mul_of_nonneg_right hKAddTwoMulInvSqLeOne hy
    nlinarith
  rintro P - ⟨⟨hAllIndices, hi⟩, hh⟩ hPrimeGeSeven _ E hE
  have := (w.core P).dense
  have hConeAtInteger : ∀ (π : Pl) (t : ℤ),
      pairedCone (w.sys P hPrimeGeSeven) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
        (((t : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) =
      layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e.up π)) (fun ω => E (e.up π) ω + ((t : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
          E (e.lo π) ω) ⊞₂ layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e.lo π)) (E (e.lo π)) := by
    intro π t
    have hUpNeLo : e.up π ≠ e.lo π := fun h => by
      have := e.injective h
      simp at this
    have hst : ∀ α, IsDecreasingProfile sc.n (st α) := fun α =>
      ⟨(hCS.toBoundedStep α).1, (hCS.toBoundedStep α).2.1, (hCS.toBoundedStep α).2.2.1,
        fun j hj => (hCS.toBoundedStep α).2.2.2 j (le_trans hCS.depth hj)⟩
    exact pairedFiber_at_int_eq_box (w.sys P hPrimeGeSeven) (hst _) (hst _) (fun j μ _ => (hCS.interlacedProfile π j μ).2.1)
      (AuxiliaryTheory.PrimeCoordinates.ShearSymmetry.nondegenerate_fin_two_iff_pair (E := E) hE.1 hUpNeLo) t
  refine ⟨fun v => ?_, ?_, ?_⟩
  · refine ⟨partitionValue (w.core P).W' B', Invariant2.fixed_by_finite_coord_stabilizer (partitionElement_fixedByStabilizer hLocBPrime) hLocBPrime, ?_⟩
    simp only [hConeAtInteger]
    exact (hAllIndices v (Finset.mem_univ v) hPrimeGeSeven E hE).trans hInvPowSuccLe
  · obtain ⟨fixedTerm, hChartProperty, hd⟩ := hi hPrimeGeSeven E hE
    exact ⟨fixedTerm, hChartProperty, hd.trans hInvPowSuccLe⟩
  · simp only [hConeAtInteger]
    exact (hh hPrimeGeSeven E hE).trans hInvPowSuccLe

end ZetaTheory.IsAdmissibleZeta.FiberElementPrimeApprox
