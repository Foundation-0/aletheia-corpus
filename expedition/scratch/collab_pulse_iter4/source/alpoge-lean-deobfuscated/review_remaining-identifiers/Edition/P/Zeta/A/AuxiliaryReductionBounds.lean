/- Reading edition
Gathers auxiliary bounds used for reductions, including norm bounds √(n log P) for cones,
stability of near-residue approximations under perturbation, and metric inequalities for
box addition.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.C.ConePairingsAndDistanceRecovery
public import P.ZeroEstimates.L.LayeredDigitSumNormAndStabilizer
public import P.ZeroEstimates.M.MixedRowDistanceAndEntropyBounds
public import P.ZeroEstimates.E.EntropyBoundsAndScaleMonotonicity
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.AuxiliaryReductionBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem primePow_div_le_tau_div_T (w : Setup2 L) {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ} (hc : 1 ≤ c) {m Q : ℕ} {a : GaloisWeightFamily L}
    (ha : ShiftChainCondition w sc c B m a) (hQ : IsAdmissibleExtension w sc m Q) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    (((P : ℕ) ^ m : ℕ) : ℝ) / Q ≤ sc.τ / sc.T := by
  obtain ⟨-, -, g, ⟨⟨⟨-, hGCondition⟩, hW⟩, -⟩, -, -⟩ := ha
  obtain ⟨-, -, hTPowLeBeta, hWAux, -⟩ := hW
  have hT := sc.hundred_le_T
  have hτ := sc.tauPos
  have hTLePow : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hβ : sc.T ≤ g.β := hTLePow.trans hTPowLeBeta
  have hBetaPos : 0 < g.β := by linarith
  have hBetaTGeOne : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ hBetaTGeOne (by omega)).trans hWAux
  have hBetaTauGeOne : 1 ≤ g.β * sc.τ := by
    have := mul_le_mul_of_nonneg_left hGCondition hBetaPos.le
    rwa [mul_inv_cancel₀ hBetaPos.ne'] at this
  obtain ⟨-, hPLeY⟩ := sc.bounded2 P hP
  have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have hPPowLeYPow : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0.le hPLeY m
  have hYPowPos : 0 < sc.Y ^ m := (pow_pos hP0 m).trans_le hPPowLeYPow
  have hYPowLoLeQ : sc.Y ^ m * sc.lo ≤ Q := hQ.1
  have hLoPos : 0 < sc.lo := by linarith
  have hQPos : (0 : ℝ) < Q := lt_of_lt_of_le (mul_pos hYPowPos hLoPos) hYPowLoLeQ
  rw [div_le_div_iff₀ hQPos (by linarith), Nat.cast_pow]
  calc ((P : ℕ) : ℝ) ^ m * sc.T ≤ sc.Y ^ m * sc.T := mul_le_mul_of_nonneg_right hPPowLeYPow (by linarith)
    _ ≤ sc.Y ^ m * (sc.T * (g.β * sc.τ)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hBetaTauGeOne) hYPowPos.le
    _ = sc.τ * (sc.Y ^ m * (g.β * sc.T)) := by ring
    _ ≤ sc.τ * (sc.Y ^ m * sc.lo) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo hYPowPos.le) hτ.le
    _ ≤ sc.τ * Q := mul_le_mul_of_nonneg_left hYPowLoLeQ hτ.le

theorem norm_cone_le_sqrt (w : Setup2 L) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    (hOneLeA3 : ∀ j μ, a j μ ≤ 1) {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    norm2 (w.toBase5.cone2 P n a E) ≤ Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    rw [← Real.sqrt_sq (normOf_nonneg (w.toBase5.cone2 P n a E)), ← inner_self, w.gram_cone_eq_block_min_gram2 P h7 ha ha hE]
    refine Real.sqrt_le_sqrt ?_
    have h := blockGram_self_le (p := (P : ℕ)) (n := n) (B := 1) zero_le_one (a := a)
      (fun j μ => by exact_mod_cast hOneLeA3 j μ)
    simpa using h
  · have h0 : w.toBase5.cone2 P n a E = 0 := by
      unfold ZeroEstimates.Setup2.cone2
      rw [dif_neg h7]
    rw [h0]
    show dist (0 : (w.A.res P).M.F) 0 ≤ _
    rw [dist_self]
    exact Real.sqrt_nonneg _

theorem norm_box_le_add (w : Setup2 L) (P : Nat.Primes) {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (a : ν → ℕ → ℝ → ℝ≥0) (ha : ∀ i, IsDecreasingProfile n (a i)) (hOneLeA3 : ∀ i j μ, a i j μ ≤ 1)
    (E : ν → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun o i => E i o) :
    norm2 (coneSum Finset.univ fun i => w.toBase5.cone2 P n (a i) (E i)) ≤
      Fintype.card ν * Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by
  refine (LowerBound.ExpansionBounds3.norm_from_zero_finset_box_sum_le_sum _ _).trans ?_
  calc ∑ i ∈ Finset.univ, norm2 (w.toBase5.cone2 P n (a i) (E i))
      ≤ ∑ _i ∈ (Finset.univ : Finset ν), Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i _ => norm_cone_le_sqrt w P (ha i) (hOneLeA3 i) (nondegenerate_coord12 hE i)
    _ = Fintype.card ν * Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by simp

theorem dist_partition_le_of_close (w : Setup2 L) (sc : InfiniteDepthScaling) {Γ : Type} [Fintype Γ] {Z Z' : SampleDomain → Γ} (hDataZ : Loc Z)
    (hZ' : Loc Z') {δ : ℝ} (hδ : prob (fun o => Z o ≠ Z' o) ≤ δ) (hDeltaBound11 : δ ≤ sc.T * sc.τ)
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ 2) :
    dist (partitionValue w.W Z) (partitionValue w.W Z') ≤ 4 * sc.e / Real.sqrt sc.T := by
  have hT := sc.hundred_le_T
  have he := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / sc.T := sc.power_bound
  have hτ := sc.tauBound2
  have hTPos4 : 0 < sc.T := by linarith
  have hSqrtTPos : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 hTPos4
  have hsq : Real.sqrt sc.T ^ 2 = sc.T := Real.sq_sqrt hTPos4.le
  have hDeltaNonneg : 0 ≤ δ := (FiniteProbability.prob_nonneg _).trans hδ
  have hELeOne : sc.e ≤ 1 := he1.trans (by rw [div_le_one hTPos4]; linarith)
  have hee : sc.e ^ 4 ≤ sc.e ^ 2 := by
    have h2 : sc.e ^ 2 ≤ 1 := pow_le_one₀ he.le hELeOne
    nlinarith [mul_nonneg (sq_nonneg sc.e) (sub_nonneg.2 h2)]
  have hδ1 : δ ≤ sc.e ^ 4 / sc.T ^ 3 := by
    calc δ ≤ sc.T * sc.τ := hDeltaBound11
      _ ≤ sc.T * (sc.e / sc.T) ^ 4 := mul_le_mul_of_nonneg_left hτ hTPos4.le
      _ = sc.e ^ 4 / sc.T ^ 3 := by field_simp
  have hu2 : (sc.e / Real.sqrt sc.T) ^ 2 = sc.e ^ 2 / sc.T := by rw [div_pow, hsq]
  have hDivSqrtFourthPow : (sc.e / Real.sqrt sc.T) ^ 4 = sc.e ^ 4 / sc.T ^ 2 := by
    rw [show (sc.e / Real.sqrt sc.T) ^ 4 = ((sc.e / Real.sqrt sc.T) ^ 2) ^ 2 by ring, hu2, div_pow]
    ring
  have hTSqLeCube : sc.T ^ 2 ≤ sc.T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hx : δ ≤ (sc.e / Real.sqrt sc.T) ^ 4 := by
    rw [hDivSqrtFourthPow]
    exact hδ1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hTSqLeCube)
  have hDeltaTSqBound : δ * sc.T ^ 2 ≤ (sc.e / Real.sqrt sc.T) ^ 2 := by
    rw [hu2]
    calc δ * sc.T ^ 2 ≤ sc.e ^ 4 / sc.T ^ 3 * sc.T ^ 2 := mul_le_mul_of_nonneg_right hδ1 (by positivity)
      _ = sc.e ^ 4 / sc.T := by field_simp
      _ ≤ sc.e ^ 2 / sc.T := div_le_div_of_nonneg_right hee hTPos4.le
  have h12 : δ ≤ 1 / 2 := by
    have : sc.e ^ 4 / sc.T ^ 3 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le hELeOne
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3]
    linarith
  have hf := partition_dist_le_of_disagreement w.W hDataZ hZ' hδ h12 hΓ
  have hAppliedEstimate := DistanceBounds2.conditionalEntropy_le_two_mul hDeltaNonneg (by positivity) h12 hx hDeltaTSqBound
  calc dist (partitionValue w.W Z) (partitionValue w.W Z') ≤ 2 * entropyScale δ (sc.T ^ 2) := hf
    _ ≤ 2 * (2 * (sc.e / Real.sqrt sc.T)) := by linarith
    _ = 4 * sc.e / Real.sqrt sc.T := by ring

theorem nearResidues_of_perturb (w : Setup2 L) {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε δ : ℝ} {q₁ q₂ : ℕ}
    {E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)} {V : ν → SampleDomain → ResidueVector w.D q₁} {V' : ν → SampleDomain → ResidueVector w.D q₂}
    (h : w.conjugatesNearResidues P n ε E fun k => w.galoisIntegerLift 1 (V' k))
    (hδ : prob (fun o => ∃ k j, ((V' k o j).val : ℕ) ≠ (V k o j).val) ≤ δ) :
    w.conjugatesNearResidues P n (ε + δ) E fun k => w.galoisIntegerLift 1 (V k) := by
  refine ⟨h.1, fun α τ' => ?_⟩
  refine (FiniteProbability.event_measure_le_add_of_imp_or (B := fun o => E (α, τ') o ≠ w.evalOrZero P n (τ' • w.galoisIntegerLift 1 (V' α) o))
    (C := fun o => ∃ k j, ((V' k o j).val : ℕ) ≠ (V k o j).val) ?_).trans (add_le_add (h.2 α τ') hδ)
  intro o hB hC
  push_neg at hB hC
  have hEvalVEqVPrime : w.galoisIntegerLift 1 (V α) o = w.galoisIntegerLift 1 (V' α) o := by
    show ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (V α o) = ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (V' α o)
    simp only [ZeroEstimates.Field.lift2, hC α]
  show ¬(E (α, τ') o ≠ w.evalOrZero P n (τ' • w.galoisIntegerLift 1 (V α) o))
  rw [hEvalVEqVPrime, hB]
  exact fun h' => h' rfl

theorem eight_mul_mul_le_of_pow_bounds {T k d c : ℝ} (hT : 100 ≤ T) (hOneLe29 : 1 ≤ k) (hKPowLe2 : k ^ 4 ≤ T) (hOneLeCardD2 : 1 ≤ d) (hdc : d ≤ c)
    (hExpNonneg3 : c ^ 10 ≤ T) : 8 * k * d ≤ T := by
  have hTPos4 : 0 < T := by linarith
  have hc1 : 1 ≤ c := hOneLeCardD2.trans hdc
  have hCFourthLeT : c ^ 4 ≤ T := (pow_le_pow_right₀ hc1 (by norm_num)).trans hExpNonneg3
  have hDFourthLeT : d ^ 4 ≤ T := (pow_le_pow_left₀ (by linarith) hdc 4).trans hCFourthLeT
  have hTSqLower : (4096 : ℝ) ≤ T ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
  have h4 : (8 * k * d) ^ 4 ≤ T ^ 4 := by
    calc (8 * k * d) ^ 4 = 4096 * (k ^ 4 * d ^ 4) := by ring
      _ ≤ 4096 * (T * T) := by gcongr
      _ = 4096 * T ^ 2 := by ring
      _ ≤ T ^ 2 * T ^ 2 := by gcongr
      _ = T ^ 4 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) hTPos4.le (by norm_num)).1 h4

theorem dist_boxAdd_le_of_eq {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (a b y y' : X)
    (h : a ⊞₂ y' = b ⊞₂ y') : dist (a ⊞₂ y) (b ⊞₂ y) ≤ 2 * dist y y' := by
  have h1 : dist (a ⊞₂ y) (a ⊞₂ y') ≤ dist y y' := by simpa using dist_box_eq_of_compatible a y a y'
  have h2 : dist (b ⊞₂ y') (b ⊞₂ y) ≤ dist y y' := by
    have := dist_box_eq_of_compatible b y' b y
    rw [dist_self, zero_add, dist_comm y' y] at this
    exact this
  calc dist (a ⊞₂ y) (b ⊞₂ y) ≤ dist (a ⊞₂ y) (a ⊞₂ y') + dist (a ⊞₂ y') (b ⊞₂ y) := dist_triangle _ _ _
    _ = dist (a ⊞₂ y) (a ⊞₂ y') + dist (b ⊞₂ y') (b ⊞₂ y) := by rw [h]
    _ ≤ 2 * dist y y' := by linarith

theorem abs_gram_le_of_gram_zero {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (a y y' : X) (h : pairing2 a y' = 0) :
    |pairing2 a y| ≤ norm2 a * dist y y' := by
  have := abs_inner_sub_le_norm_mul_dist a y y'
  rwa [h, sub_zero] at this

end ZetaTheory.RealizationSystem.AuxiliaryReductionBounds
