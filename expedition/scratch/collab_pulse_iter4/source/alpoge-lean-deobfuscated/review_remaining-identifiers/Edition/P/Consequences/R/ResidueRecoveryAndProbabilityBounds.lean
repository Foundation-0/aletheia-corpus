/- Reading edition
Recovers a residue class from four other classes using a quotient of differences and
derives an explicit doubly exponential probability lower bound.
-/

module
public import P.Consequences.E.ExplicitSumProductReductionChain
public import P.Consequences.F.FiniteConditionalEntropyLaws
public import P.Consequences.C.ConditionalEntropyEventEstimates
public import P.Consequences.V.ValuationSubgroupsAndResidues
public import P.Consequences.E.EntropyLawsAndCouplingMarginals
public import P.Consequences.R.RoundedValuationResidueEstimates
public import P.Consequences.R.ResiduePredictionCopyBound
public import P.Consequences.U.UniformMiddleCoordinateSelection
public import P.Consequences.C.CoupledSeparationWithLargeProductFibres
public import P.Consequences.J.JointResidueEntropyForCoupledCopies
public import P.Consequences.T.TripleCopyResidueSeparation
public import P.Consequences.R.ResiduePredictionFromValuationSpread
public import P.Consequences.R.ResidueEntropyFromPredictableRefinement
public import P.Consequences.R.RefinedProductResidueEntropy

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2
open Finset NumberField IsDedekindDomain ValuationSubgroups RoundedValuationResidues
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma coupling_is_probability {Ω γ : Type} (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (W : Ω → γ) : (μ.copyFiltration W).IsProbability := by
  refine ⟨ResiduePredictionCopyBound.conditional_copy_weight_nonneg μ hμ W, ?_⟩
  have h := DistributionIdentities.coupling_fst_prob μ W hμ fun _ => True
  simp only [FiniteDistribution.hProb2, filter_true] at h
  rw [h]
  exact hμ.2

private lemma coset_eq_of_sub_mem (q : HeightOneSpectrum (𝓞 K)) {k : ℤ} {x y : K}
    (h : x - y ∈ valuationSubgroup q k) : valuationResidueClass q k x = valuationResidueClass q k y := by
  ext z
  constructor
  · intro hz
    change z - y ∈ valuationSubgroup q k
    have := (valuationSubgroup q k).add_mem (show z - x ∈ valuationSubgroup q k from hz) h
    rwa [sub_add_sub_cancel] at this
  · intro hz
    change z - x ∈ valuationSubgroup q k
    have := (valuationSubgroup q k).sub_mem (show z - y ∈ valuationSubgroup q k from hz) h
    rwa [sub_sub_sub_cancel_right] at this

private lemma mem_own_coset (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : x ∈ valuationResidueClass q k x := by
  change x - x ∈ valuationSubgroup q k
  rw [sub_self]
  exact (valuationSubgroup q k).zero_mem

private def representativeOrZero {X : Type} [Zero X] (s : Set X) : X := if h : s.Nonempty then h.some else 0

private lemma representative_mem_of_nonempty {X : Type} [Zero X] {s : Set X} (h : s.Nonempty) : representativeOrZero s ∈ s := by
  simp only [representativeOrZero, h, ↓reduceDIte]
  exact h.some_mem

private def recoverRatioCoset (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (v : ℤ × Set K × Set K × Set K × Set K) : ℤ × Set K :=
  (v.1, valuationResidueClass q (lift Δ + v.1) ((representativeOrZero v.2.2.1 - representativeOrZero v.2.1) / (representativeOrZero v.2.2.2.1 - representativeOrZero v.2.2.2.2)))

private lemma recover_ratio_coset_eq {P : Finset (HeightOneSpectrum (𝓞 K))} {B C : Finset K} {σ : SumProductState K}
    (hcNotZero : (0 : K) ∉ C) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    {x : (K × K × K) × (K × K × K)}
    (hx : x ∈ ((σ.extendedGroupLaw B C).copyFiltration fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)).supp)
    (hG : x.1.1 - x.2.1 ∉ valuationSubgroup q (σ.n q + 1)) :
    recoverRatioCoset q Δ (roundedValuationLevel q m Δ x.1.2.2, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        valuationResidueClass q (σ.n q + lift Δ) x.1.2.1, valuationResidueClass q (σ.n q + lift Δ) x.2.2.1) =
      (roundedValuationLevel q m Δ x.1.2.2, valuationResidueClass q (lift Δ + roundedValuationLevel q m Δ x.1.2.2) x.1.2.2) := by
  obtain ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ := x
  simp only [FiniteDistribution.copyFiltration, SumProductState.extendedGroupLaw, FiniteDistribution.uniform2, mem_filter, mem_product, Prod.mk.injEq] at hx
  obtain ⟨⟨⟨-, -, hc⟩, -⟩, hsum, hres⟩ := hx
  simp only at hG ⊢
  have hc0 : c ≠ 0 := fun h => hcNotZero (h ▸ hc)
  have hDiffMem : a - a' ∈ valuationSubgroup q (σ.n q) := (residue_apply_eq_iff_sub_mem q σ.n a a' hq).1 (congrFun hres q)
  have ht : a' - a ≠ 0 := by
    intro h
    apply hG
    rw [sub_eq_zero.1 h, sub_self]
    exact (valuationSubgroup q _).zero_mem
  have hn : valuationOrder2 q (a' - a) = σ.n q := by
    rw [valuation_order_sub_comm]
    rcases hDiffMem with h | h
    · exact absurd (by rw [h]; exact (valuationSubgroup q _).zero_mem) hG
    · by_contra hNonzero
      exact hG (Or.inr (by omega))
  have hlift : 1 ≤ lift Δ := by unfold lift ceilThird; omega
  have he := rounded_level_le_valuation q m hΔ c
  set e := roundedValuationLevel q m Δ c
  set k := σ.n q + lift Δ
  have hY := representative_mem_of_nonempty ⟨b, mem_own_coset q k b⟩
  have hY' := representative_mem_of_nonempty ⟨b', mem_own_coset q k b'⟩
  have hX := representative_mem_of_nonempty ⟨a * c, mem_own_coset q (k + e) (a * c)⟩
  have hX' := representative_mem_of_nonempty ⟨a' * c, mem_own_coset q (k + e) (a' * c)⟩
  have ht₀ : (representativeOrZero (valuationResidueClass q k b) - representativeOrZero (valuationResidueClass q k b')) - (a' - a) ∈ valuationSubgroup q (σ.n q + lift Δ) := by
    have h1 : (representativeOrZero (valuationResidueClass q k b) - representativeOrZero (valuationResidueClass q k b')) - (a' - a) =
        (representativeOrZero (valuationResidueClass q k b) - b) - (representativeOrZero (valuationResidueClass q k b') - b') + ((a + b) - (a' + b')) := by ring
    rw [h1, hsum, sub_self, add_zero]
    exact (valuationSubgroup q k).sub_mem hY hY'
  have hRepDiff : (representativeOrZero (valuationResidueClass q (k + e) (a' * c)) - representativeOrZero (valuationResidueClass q (k + e) (a * c))) - (a' - a) * c ∈
      valuationSubgroup q (σ.n q + lift Δ + e) := by
    have h1 : (representativeOrZero (valuationResidueClass q (k + e) (a' * c)) - representativeOrZero (valuationResidueClass q (k + e) (a * c))) - (a' - a) * c =
        (representativeOrZero (valuationResidueClass q (k + e) (a' * c)) - a' * c) - (representativeOrZero (valuationResidueClass q (k + e) (a * c)) - a * c) := by ring
    rw [h1]
    exact (valuationSubgroup q (k + e)).sub_mem hX' hX
  have hmem := quotient_approx_sub_mem q ht hn hlift hc0 he ht₀ hRepDiff
  simp only [recoverRatioCoset, Prod.mk.injEq, true_and]
  refine coset_eq_of_sub_mem q ?_
  have := (valuationSubgroup q (lift Δ + e)).neg_mem hmem
  rwa [neg_sub] at this

private theorem probability_lower_bound_of_entropy (hE : EntropyBasics) (hC' : ConditionalGuessing) {ε κ constC7 entropyBudget3 : ℝ} (hκ : 0 < κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : SumProductState K} (hB : B.Nonempty)
    (hC : C.Nonempty) (hcNotZero : (0 : K) ∉ C) (hst : σ.IsStuck P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    (h1 : κ < ((σ.extendedGroupLaw B C).copyFiltration fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)).hProb2
      fun p => p.1.1 - p.2.1 ∉ valuationSubgroup q (σ.n q + 1))
    (hy : (σ.extendedGroupLaw B C).condEntropy (fun ω => valuationResidueClass q (σ.n q + lift Δ) ω.2.1) (fun ω => localBallFamily P σ.n ω.2.1) ≤ constC7)
    (hξ : (σ.extendedGroupLaw B C).condEntropy
      (fun ω => (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (σ.n q + lift Δ + roundedValuationLevel q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ entropyBudget3) :
    (κ / 8 * Real.exp (-8 * (2 * constC7 + 2 * entropyBudget3) / κ)) ^ 2 ≤ σ.nearPairMass B C q Δ R₀ := by
  have hμ := ResiduePredictionCopyBound.triple_law_is_probability2 hst.1.2.1 hB hC
  have hν := coupling_is_probability (σ.extendedGroupLaw B C) hμ fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)
  have hStep := LargeFibreSeparation.coupled_separation_large_fibre_bound hB hC hst q (σ.n q + 1) h1
  have h5 := CoupledResidueEntropy.coupled_residue_entropy_le hE hB hC hst m hy hξ
  obtain ⟨τ, hτ⟩ := hC' _ _ _ (fun x => x.1.1 - x.2.1 ∉ valuationSubgroup q (σ.n q + 1) ∧ R₀ ≤ σ.hRep4 C x.1.1 x.1.2.2) _ _ hν
    (by positivity : (0 : ℝ) < κ / 4) h5 hStep
  have hExpEq : κ / 4 / 2 * Real.exp (-2 * (2 * constC7 + 2 * entropyBudget3) / (κ / 4)) =
      κ / 8 * Real.exp (-8 * (2 * constC7 + 2 * entropyBudget3) / κ) := by
    congr 1
    · ring
    · congr 1; field_simp; ring
  rw [hExpEq] at hτ
  have hExpBound : κ / 8 * Real.exp (-8 * (2 * constC7 + 2 * entropyBudget3) / κ) ≤ (σ.extendedGroupLaw B C).hProb2 fun ω =>
      (roundedValuationLevel q m Δ ω.2.2, valuationResidueClass q (lift Δ + roundedValuationLevel q m Δ ω.2.2) ω.2.2) =
        recoverRatioCoset q Δ (τ (Quotient.mk σ.F (ω.1, ω.2.2), localBallFamily P σ.n ω.2.1)) ∧ R₀ ≤ σ.hRep4 C ω.1 ω.2.2 := by
    rw [← DistributionIdentities.coupling_fst_prob (σ.extendedGroupLaw B C) (fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)) hμ]
    refine hτ.trans (ResiduePredictionCopyBound.prob_mono_on_support2 _ hν.1 fun x hx hx' => ?_)
    obtain ⟨⟨hrMem, hrx⟩, hT⟩ := hx'
    refine ⟨?_, hrx⟩
    rw [← hT]
    exact (recover_ratio_coset_eq hcNotZero hq hΔ m hx hrMem).symm
  obtain ⟨b₀, -, hb⟩ := UniformMiddleCoordinateSelection.exists_middle_slice_prob_ge σ.A' B C hB fun a b c =>
    (roundedValuationLevel q m Δ c, valuationResidueClass q (lift Δ + roundedValuationLevel q m Δ c) c) =
      recoverRatioCoset q Δ (τ (Quotient.mk σ.F (a, c), localBallFamily P σ.n b)) ∧ R₀ ≤ σ.hRep4 C a c
  exact ResiduePredictionCopyBound.prediction_sq_le_close_copy_prob hB hC hcNotZero hst.1 q hΔ m R₀
    (fun f => recoverRatioCoset q Δ (τ (f, localBallFamily P σ.n b₀))) (by positivity) (hExpBound.trans hb)

end ArithmeticResults.SumProduct2

namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open Finset NumberField IsDedekindDomain
open scoped Classical

theorem entropy_term_bounds (t : ℕ) (ht : (1 : ℝ) ≤ t) :
    0 ≤ RefinedProductEntropy.valuationEntropyBound t ∧ RefinedProductEntropy.valuationEntropyBound t ≤ 7 * t := by
  unfold RefinedProductEntropy.valuationEntropyBound
  have h1 : 0 ≤ Real.log (2 + 3 * (t : ℝ)) := Real.log_nonneg (by linarith)
  have h2 : Real.log (2 + 3 * (t : ℝ)) ≤ 2 + 3 * t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  constructor <;> linarith

theorem threshold_exp_lower_bound (t : ℕ) (ε : ℝ) (hOneLe4 : 1 ≤ ε * t) :
    1 / (4 * t) * Real.exp (-(84 * (t : ℝ) ^ 3)) ≤ ResiduePrediction.predictionFraction ε (1 / t) t := by
  have htNonneg8 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have ht : (1 : ℝ) ≤ t := by
    have htNeZero17 : t ≠ 0 := by
      rintro rfl
      norm_num at hOneLe4
    exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr htNeZero17)
  have hinv : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  obtain ⟨hEntropyLower2, hEntropyUpper2⟩ := entropy_term_bounds t ht
  have hRateEq : ResiduePrediction.valuationEntropyBound t = RefinedProductEntropy.valuationEntropyBound t := rfl
  have hbc : ResiduePrediction.productEntropyBound ε t ≤ 21 * (t : ℝ) ^ 2 := by
    unfold ResiduePrediction.productEntropyBound
    rw [hRateEq]
    have h1 : 2 * RefinedProductEntropy.valuationEntropyBound t / ε ≤ 2 * RefinedProductEntropy.valuationEntropyBound t * t := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by linarith)
    have h2 : RefinedProductEntropy.valuationEntropyBound t * t ≤ 7 * t * t := mul_le_mul_of_nonneg_right hEntropyUpper2 htNonneg8
    nlinarith
  unfold ResiduePrediction.predictionFraction
  have e : -4 * ResiduePrediction.productEntropyBound ε t / (1 / (t : ℝ)) = -(4 * t * ResiduePrediction.productEntropyBound ε t) := by
    field_simp
  have e2 : 1 / (4 * (t : ℝ)) = 1 / t / 4 := by ring
  rw [e, e2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h3 := mul_le_mul_of_nonneg_left hbc (by positivity : (0 : ℝ) ≤ 4 * t)
  nlinarith

theorem double_exp_le_probability_bound (t : ℕ) (ε κ : ℝ) (hOneLe4 : 1 ≤ ε * t) (hKappaT : 1 ≤ κ * t) :
    1 / (2 : ℝ) ^ 2 ^ (200 * t ^ 3) ≤
      (κ / 8 * Real.exp (-8 * (2 * (2 * Real.log 2 / (ε * ResiduePrediction.predictionFraction ε (1 / t) t)) + 2 *
          (RefinedProductEntropy.valuationEntropyBound t +
        (RefinedProductEntropy.valuationEntropyBound t + 2 * Real.log 2 / (ε * ResiduePrediction.predictionFraction ε
            (1 / t) t)) / ε)) / κ)) ^ 2 := by
  have htNonneg8 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have htNeZero17 : t ≠ 0 := by
    rintro rfl
    norm_num at hOneLe4
  have htOne2 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr htNeZero17
  have ht : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr htOne2
  have hInvEpsLe2 : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  have hInvKappaLe : 1 / κ ≤ t := by rw [div_le_iff₀ hκ]; linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (84 * (t : ℝ) ^ 3) := ⟨_, rfl⟩
  have hOneLeE : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have hs := threshold_exp_lower_bound t ε hOneLe4
  have hExpNegEq : Real.exp (-(84 * (t : ℝ) ^ 3)) = 1 / E := by rw [hE, Real.exp_neg, one_div]
  rw [hExpNegEq] at hs
  set sF := ResiduePrediction.predictionFraction ε (1 / t) t with hsF
  set L := RefinedProductEntropy.valuationEntropyBound t with hL
  obtain ⟨hEntropyLower2, hEntropyUpper2⟩ := entropy_term_bounds t ht
  have hs0 : 0 < 1 / (4 * t) * (1 / E) := by positivity
  have hsFPos : 0 < sF := lt_of_lt_of_le hs0 hs
  have hLogTwoLower := Real.log_two_gt_d9
  have hLogTwoLt := Real.log_two_lt_d9
  set constC7 := 2 * Real.log 2 / (ε * sF) with hAuxConstNonneg2
  have hAuxNonneg : 0 ≤ constC7 := div_nonneg (by linarith) (by positivity)
  have hAuxConstLe : constC7 ≤ 8 * (t : ℝ) ^ 2 * E := by
    have hden : 1 / (4 * (t : ℝ) ^ 2 * E) ≤ ε * sF := by
      have h1 : 1 / (t : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (4 * (t : ℝ) ^ 2 * E) = 1 / t * (1 / (4 * t) * (1 / E)) := by field_simp
        _ ≤ ε * sF := mul_le_mul h1 hs hs0.le hε.le
    have hDenBound : 1 ≤ 4 * (t : ℝ) ^ 2 * E * (ε * sF) := by
      rw [div_le_iff₀ (by positivity)] at hden
      linarith
    rw [hAuxConstNonneg2, div_le_iff₀ (by positivity)]
    nlinarith
  have hQuotientUpper : (L + constC7) / ε ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := by
    calc (L + constC7) / ε = (L + constC7) * (1 / ε) := by ring
      _ ≤ (L + constC7) * t := mul_le_mul_of_nonneg_left    hInvEpsLe2 (by linarith)
      _ ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := mul_le_mul_of_nonneg_right (by linarith) htNonneg8
  have hQuotientNonneg3 : 0 ≤ (L + constC7) / ε := div_nonneg (by linarith) hε.le
  have htLeCube : (t : ℝ) ≤ (t : ℝ) ^ 3 := le_self_pow₀ ht (by norm_num)
  have hSqLeCube : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := pow_le_pow_right₀ ht (by norm_num)
  have htLeFourth : (t : ℝ) ≤ (t : ℝ) ^ 4 := le_self_pow₀ ht (by norm_num)
  have hCubeLeE : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 3 * E := le_mul_of_one_le_right (by positivity) hOneLeE
  have hA2 : (t : ℝ) ^ 2 * E ≤ (t : ℝ) ^ 3 * E := mul_le_mul_of_nonneg_right hSqLeCube (by linarith)
  set X := 2 * constC7 + 2 * (L + (L + constC7) / ε) with hX
  have hXNonneg : 0 ≤ X := by rw [hX]; linarith
  have hXBound : X ≤ 60 * (t : ℝ) ^ 3 * E := by
    have h1 : (7 * t + 8 * (t : ℝ) ^ 2 * E) * t = 7 * (t : ℝ) ^ 2 + 8 * ((t : ℝ) ^ 3 * E) := by ring
    rw [hX]
    nlinarith
  have hEBound2 : E ≤ (2 : ℝ) ^ (122 * t ^ 3) := by
    have e : (2 : ℝ) ^ (122 * t ^ 3) = Real.exp (((122 * t ^ 3 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hE, e, Real.exp_le_exp]
    push_cast
    have : (0 : ℝ) ≤ (t : ℝ) ^ 3 := by positivity
    nlinarith
  have hTwoPowNat : 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ (200 * t ^ 3) := by
    have h4 : t ^ 4 ≤ 2 ^ (4 * t) := by
      rw [pow_mul', ]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
    have h3 : t ≤ t ^ 3 := Nat.le_self_pow (by norm_num) t
    have h31 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ htOne2
    calc 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ 11 * 2 ^ (4 * t) * 2 ^ (122 * t ^ 3) := by
          gcongr
          norm_num
      _ = 2 ^ (11 + 4 * t + 122 * t ^ 3) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (200 * t ^ 3) := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have hTwoPowReal : (2048 : ℝ) * (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by exact_mod_cast hTwoPowNat
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by positivity
  have key : 16 * (t : ℝ) + 16 * t * X ≤ (2 : ℝ) ^ (200 * t ^ 3) * Real.log 2 := by
    have hX' : 16 * (t : ℝ) * X ≤ 16 * t * (60 * (t : ℝ) ^ 3 * E) := mul_le_mul_of_nonneg_left hXBound (by positivity)
    have hT : (t : ℝ) ≤ (t : ℝ) ^ 4 * E := htLeFourth.trans (le_mul_of_one_le_right (by positivity) hOneLeE)
    have hB : (t : ℝ) ^ 4 * E ≤ (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) := mul_le_mul_of_nonneg_left hEBound2 (by positivity)
    have e : 16 * (t : ℝ) * (60 * (t : ℝ) ^ 3 * E) = 960 * ((t : ℝ) ^ 4 * E) := by ring
    nlinarith
  have hy : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ κ / 8 * Real.exp (-8 * X / κ) := by
    have h1 : 1 / (8 * (t : ℝ)) ≤ κ / 8 := by
      have : 1 / (t : ℝ) ≤ κ := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (8 * (t : ℝ)) = 1 / t / 8 := by ring
        _ ≤ κ / 8 := by gcongr
    have h2 : -(8 * t * X) ≤ -8 * X / κ := by
      have : 8 * X * (1 / κ) ≤ 8 * X * t := mul_le_mul_of_nonneg_left hInvKappaLe (by linarith)
      have e : -8 * X / κ = -(8 * X * (1 / κ)) := by ring
      rw [e]
      linarith
    have h3 : Real.exp (-(8 * (t : ℝ))) ≤ 1 / (8 * t) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have := Real.add_one_le_exp (8 * (t : ℝ))
      linarith
    calc Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ Real.exp (-(8 * (t : ℝ)) + -(8 * t * X)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(8 * (t : ℝ))) * Real.exp (-(8 * t * X)) := Real.exp_add _ _
      _ ≤ κ / 8 * Real.exp (-8 * X / κ) :=
          mul_le_mul (h3.trans h1) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
  have e1 : (1 : ℝ) / 2 ^ 2 ^ (200 * t ^ 3) = Real.exp (-(((2 ^ (200 * t ^ 3) : ℕ) : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
  have e2 : ((2 ^ (200 * t ^ 3) : ℕ) : ℝ) = (2 : ℝ) ^ (200 * t ^ 3) := by push_cast; ring
  have hExpTwoPow : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2)) =
      Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e1, e2, hExpTwoPow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hy 2

theorem explicit_residue_probability_bound : ExplicitValuationClosenessBound := by
  intro t ε κ hOneLe4 hKappaT hA R₀ K _ _ P A B C σ hB hC hcNotZero hst q hq Δ m hmSpec
  have hE : EntropyBasics := finite_entropy_laws
  have hC' : ConditionalGuessing := event_bound_of_cond_entropy finite_entropy_laws
  have htNonneg8 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have htNeZero17 : t ≠ 0 := by
    rintro rfl
    norm_num at hOneLe4
  have hK₁ : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero htNeZero17
  have hκ₁ : (0 : ℝ) < 1 / t := by positivity
  set constC7 := 2 * Real.log 2 / (ε * ResiduePrediction.predictionFraction ε (1 / t) t) with hAuxConstNonneg2
  set entropyBudget3 := RefinedProductEntropy.valuationEntropyBound t + (RefinedProductEntropy.valuationEntropyBound t + constC7) / ε with hAuxDef8
  have hqP : q ∈ P := (mem_filter.1 hq).1
  have h1 := NearPairMassBound.TripleCopyResidueSeparation.triple_copy_disagreement_gt_kappa hA hB hC hst hqP
  obtain ⟨x₀, hx₀⟩ := ResiduePrediction.exists_refined_residue_predictor hE hC' hε hκ₁ hK₁ hB hC hcNotZero hst hqP hmSpec
  have hpos : 0 < ResiduePrediction.predictionFraction ε (1 / t) t := by
    unfold ResiduePrediction.predictionFraction; positivity
  have hy := ResidueEntropyTransfer.residue_entropy_le_of_predictor hE hε hpos hB hC hst hqP hmSpec.1 x₀ hx₀
  have hξ := RefinedProductEntropy.refined_product_residue_entropy_le hE hε hK₁ hB hC hcNotZero hst hqP hmSpec hy
  exact (double_exp_le_probability_bound t ε κ hOneLe4 hKappaT).trans (probability_lower_bound_of_entropy hE hC' hκ hB hC hcNotZero hst hqP hmSpec.1 m h1 hy hξ)


end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
