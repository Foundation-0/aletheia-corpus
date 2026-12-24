/- Reading edition
Combines moment preservation under reduction and shifting with residue approximation
estimates to construct finite basic integer steps of controlled height, first moment and
distance.
-/

module
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.G.GaussianIntegerStepApproximation
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

theorem shiftIncrement_finsetBoxSum4 {K : Type} [Field K] {W : EquivariantModel K} (c : Core W) {σ : Type} (s : Finset σ)
    (u : σ → c.W'.M.F) : c.shiftIncrement (coneSum s u) = coneSum s fun i => c.shiftIncrement (u i) := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => simpa using c.shift_increment_zero2
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, c.shift_increment_box, ih]

theorem hasGaussianMoments_shiftIncrement {K : Type} [Field K] {W : EquivariantModel K} (c : Core W) {x : c.W'.M.F}
    (h : HasGaussianMoments x) : HasGaussianMoments (c.shiftIncrement x) := by
  intro k
  rw [(c.pushforward_law_and_first_moment x).1, (c.pushforward_gram_and_norm_from_zero x x).2]
  exact h k

theorem hundredth_moment_tail_bound2 {A T : ℝ} (hA : 0 < A) (hT : 100 ≤ T) :
    (A * T ^ 4) ^ 2 * (2 * ((100 : ℕ) : ℝ) * (A * T) ^ 2 / (A * T ^ 4) ^ 2) ^ 100 ≤ (A / T ^ 200) ^ 2 := by
  have hTPos4 : 0 < T := by linarith
  have hRatioEq : 2 * ((100 : ℕ) : ℝ) * (A * T) ^ 2 / (A * T ^ 4) ^ 2 = 200 / T ^ 6 := by
    field_simp
    ring
  rw [hRatioEq]
  have h2 : 200 / T ^ 6 ≤ 2 / T ^ 5 := by
    have e : 200 / T ^ 6 = (200 / T) / T ^ 5 := by field_simp
    rw [e]
    gcongr
    rw [div_le_iff₀ hTPos4]
    linarith
  have h3 : (200 / T ^ 6) ^ 100 ≤ (2 / T ^ 5) ^ 100 := by gcongr
  have h4 : (2 : ℝ) ^ 100 ≤ T ^ 92 := by
    calc (2 : ℝ) ^ 100 ≤ 100 ^ 92 := by norm_num
      _ ≤ T ^ 92 := by gcongr
  calc (A * T ^ 4) ^ 2 * (200 / T ^ 6) ^ 100 ≤ (A * T ^ 4) ^ 2 * (2 / T ^ 5) ^ 100 := by gcongr
    _ = A ^ 2 * 2 ^ 100 / T ^ 492 := by field_simp
    _ ≤ A ^ 2 * T ^ 92 / T ^ 492 := by gcongr
    _ = (A / T ^ 200) ^ 2 := by field_simp

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem law_reduceAtPrime_of_mem {P : Nat.Primes} (hP : P ∈ w.SubFamily) (y : w.W.M.F) : (w.reduce2 P y).extendedGroupLaw = y.extendedGroupLaw := by
  rw [w.prime_reduction_eq_reduce_filtration hP]
  unfold ZeroEstimates.Field.LocalExpansionData.restrictValue ZeroEstimates.Field.ReductionData6.restrictValue
  exact Filtration2.distribution_map _ _ _ _

open Classical in
theorem exists_integer_step_approx_of_rat {ν : Type} [Fintype ν] {ω : PrimeWeights2} {n : ℕ}
    {b : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hb : ∀ i, IsDecreasingProfile n (b i)) {V : ν → SampleDomain → 𝓞 L}
    {ε e τ R B A T ζ : ℝ} {y : w.W.M.F} (hy : w.IsRat y R B) (hShiftInv3 : w.GaloisConeSumApprox ω n ε e τ b V y)
    (hω : w.Support2 ω) (hε : ε < 1)
    (hE : ∀ P ∈ ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n), w.conjugatesNearResidues P n τ E V)
    (hNormLeNu : ∀ P ∈ ω.S, ∀ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n), Uniform2 (fun o i => E i o) →
      norm2 (w.toBase5.coneSum2 P n b E) ≤ A * ζ)
    (hA : 1 ≤ A) (hT : 100 ≤ T) (hζ : 0 ≤ ζ) (hZetaLeT : ζ ≤ T) (he : 0 ≤ e) (hELe14 : e ≤ A) :
    ∃ z : w.W.M.F, w.isFiniteBasic z ∧ IsIntegerStep z (⌈2 * A * T ^ 4⌉₊ + 4) ∧ w.negativeDegreeIntegral z ≤ w.negativeDegreeIntegral y ∧ |z.mean2| ≤ 2 ∧
      dist z y ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
  classical
  have hTPos4 : 0 < T := by linarith
  have hAPos : 0 < A := by linarith
  have hm1 : mass2 (w.W.M.Sub Unit) = 1 := w.W.mass
  obtain ⟨P, hP, hQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists ω hShiftInv3 hε
  have hSp : P ∈ w.SubFamily := hω hP
  obtain ⟨E, hESpec⟩ := hE P hP
  have hENondegenerate : Uniform2 (fun o i => E i o) := hESpec.1
  have hm : dist (w.reduce2 P y) (w.toBase5.coneSum2 P n b E) ≤ e := hQ E hESpec
  have hnm : norm2 (w.toBase5.coneSum2 P n b E) ≤ A * T :=
    (hNormLeNu P hP E hENondegenerate).trans (mul_le_mul_of_nonneg_left hZetaLeT hAPos.le)
  have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
  have hDensePointsEq : w.toBase5.coneSum2 P n b E =
      (w.toBase5.core P).shiftIncrement (Cone.coneSum2 (w.toBase5.sys P h7) n b fun o i => E i o) := by
    unfold ZeroEstimates.Setup2.coneSum2 Cone.coneSum2
    rw [shiftIncrement_finsetBoxSum4]
    congr 1
    funext i
    simp [ZeroEstimates.Setup2.cone2, h7]
  have hsub : HasGaussianMoments (w.toBase5.coneSum2 P n b E) := by
    rw [hDensePointsEq]
    exact hasGaussianMoments_shiftIncrement _ fun k => Cone.gaussian_moment_bound2 (w.toBase5.sys P h7) hb hENondegenerate k
  set a : ℝ≥0 := ⟨A * T ^ 4, by positivity⟩ with hAEq6
  have ha : (a : ℝ) = A * T ^ 4 := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_lt_coe, ha, NNReal.coe_zero]
    positivity
  have htail : dist (w.toBase5.coneSum2 P n b E) ((w.toBase5.coneSum2 P n b E).truncate2 a) ≤ A / T ^ 200 := by
    have h1 := hsub.dist_truncate_eq hnm ha0 (k := 100) (by norm_num)
    rw [ha] at h1
    have h2 := hundredth_moment_tail_bound2 hAPos hT
    have hd := dist_nonneg (x := w.toBase5.coneSum2 P n b E) (y := (w.toBase5.coneSum2 P n b E).truncate2 a)
    have hc : 0 ≤ A / T ^ 200 := by positivity
    nlinarith [h1.trans h2]
  have hTruncateDistEq : dist y (y.truncate2 a) = dist (w.reduce2 P y) ((w.reduce2 P y).truncate2 a) := by
    have h1 := Filtration2.dist_truncate_sq a y
    have h2 := Filtration2.dist_truncate_sq a (w.reduce2 P y)
    rw [w.law_reduceAtPrime_of_mem hSp] at h2
    have hsq : dist y (y.truncate2 a) ^ 2 = dist (w.reduce2 P y) ((w.reduce2 P y).truncate2 a) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.truncate2 a)
    have d2 := dist_nonneg (x := w.reduce2 P y) (y := (w.reduce2 P y).truncate2 a)
    apply le_antisymm <;> nlinarith
  have hTruncateDistBound : dist y (y.truncate2 a) ≤ 2 * e + A / T ^ 200 := by
    rw [hTruncateDistEq]
    have hl : dist ((w.toBase5.coneSum2 P n b E).truncate2 a) ((w.reduce2 P y).truncate2 a) ≤ e := by
      have := (Filtration2.lipschitz_truncate a).dist_le_mul (w.toBase5.coneSum2 P n b E) (w.reduce2 P y)
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans ((dist_comm (w.toBase5.coneSum2 P n b E) (w.reduce2 P y)).trans_le hm)
    calc dist (w.reduce2 P y) ((w.reduce2 P y).truncate2 a)
        ≤ dist (w.reduce2 P y) (w.toBase5.coneSum2 P n b E) + dist (w.toBase5.coneSum2 P n b E) ((w.toBase5.coneSum2 P n b E).truncate2 a) +
            dist ((w.toBase5.coneSum2 P n b E).truncate2 a) ((w.reduce2 P y).truncate2 a) := dist_triangle4 _ _ _ _
      _ ≤ e + A / T ^ 200 + e := by gcongr
      _ = 2 * e + A / T ^ 200 := by ring
  have hAbsMomentLeDist : |(y.truncate2 a).mean2| ≤ dist y (y.truncate2 a) := by
    have hpy := Filtration2.dist_sq_eq_truncation_add_degree hm1 (y.truncate2 a) y
    rw [hy.mean, sub_zero] at hpy
    have hsq : (y.truncate2 a).mean2 ^ 2 ≤ dist y (y.truncate2 a) ^ 2 := by
      rw [dist_comm, hpy]
      nlinarith [sq_nonneg (dist (y.truncate2 a).center2 y.center2)]
    have d1 := dist_nonneg (x := y) (y := y.truncate2 a)
    rw [abs_le]
    constructor <;> nlinarith
  have hDistLeAbsMoment : dist (y.truncate2 a).center2 (y.truncate2 a) ≤ |(y.truncate2 a).mean2| := by
    have h := Filtration2.dist_sq_eq_truncation_add_degree hm1 (y.truncate2 a).center2 (y.truncate2 a)
    rw [Filtration2.truncation_idempotent hm1, dist_self, Filtration2.degree_truncation hm1] at h
    have hsq : dist (y.truncate2 a).center2 (y.truncate2 a) ^ 2 = |(y.truncate2 a).mean2| ^ 2 := by
      rw [h, sq_abs]
      ring
    have d1 := dist_nonneg (x := (y.truncate2 a).center2) (y := y.truncate2 a)
    have d2 := abs_nonneg (y.truncate2 a).mean2
    nlinarith
  have hy' : w.IsRat y R (w.negativeDegreeIntegral y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  have hc := Ext.IsRat.truncate2 hy' a
  have hADivTPowLeA : A / T ^ 200 ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have hThreeLeTFourth : 3 ≤ T ^ 4 := by
    have : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hR' : (a : ℝ) + |(y.truncate2 a).mean2| + 2 * 1 ≤ ((⌈2 * A * T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    have hceil := Nat.le_ceil (2 * A * T ^ 4)
    push_cast
    rw [ha]
    nlinarith [hAbsMomentLeDist, hTruncateDistBound]
  obtain ⟨z, hzf, hzSpec, hDV, hZAux, hzDiscretization⟩ := Ext.IsRat.discretize hc one_pos hR'
  refine ⟨z, hzf, ⟨fun x => by simpa using hzSpec.1 x, by simpa using hzSpec.2.1,
    hzSpec.2.2 _ (by push_cast; linarith)⟩, hDV, by simpa using hzDiscretization, ?_⟩
  calc dist z y ≤ dist z (y.truncate2 a).center2 + dist (y.truncate2 a).center2 (y.truncate2 a) + dist (y.truncate2 a) y :=
        dist_triangle4 _ _ _ _
    _ ≤ 2 * 1 + |(y.truncate2 a).mean2| + dist y (y.truncate2 a) := by
        rw [dist_comm (y.truncate2 a) y]
        gcongr
    _ ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
        have : 2 * A / T ^ 200 = 2 * (A / T ^ 200) := by ring
        rw [this]
        linarith [hAbsMomentLeDist, hTruncateDistBound]

end Setup2

end ZeroEstimates.Field.Quantitative2
