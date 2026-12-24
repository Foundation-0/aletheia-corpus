/- Reading edition
Galois-twisted version showing decreasing profiles are closed under triple sums and
combining three estimates into one for the truncated sum min(1, a1+a2+a3).
-/

module
public import P.AuxiliaryBounds.F.FieldApproximantCombination
public import P.AuxiliaryBounds.N.NumberFieldApproximationClosure
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private lemma admissible_add_three {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b)
    (hc : IsDecreasingProfile n c) : IsDecreasingProfile n (a + b + c) := by
  obtain ⟨aData, ⟨boundA, hBoundA⟩, hAEstimate, hAEvalEq⟩ := ha
  obtain ⟨bData, ⟨boundB, hBoundB⟩, hFourthRoots, hBEvalEq⟩ := hb
  obtain ⟨cData, ⟨boundC, hBc⟩, hCEstimate, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨boundA + boundB + boundC, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.add_apply]
    exact ((aData m).add (bData m)).add (cData m)
  · simp only [Pi.add_apply]
    exact add_le_add (add_le_add (hBoundA m μ) (hBoundB m μ)) (hBc m μ)
  · simp only [Pi.add_apply]
    exact add_le_add (add_le_add (hAEstimate m μ) (hFourthRoots m μ)) (hCEstimate m μ)
  · simp [hAEvalEq m hm, hBEvalEq m hm, zc m hm]

theorem Setup2.Has2.min_one_add_three {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a₁ a₂ a₃ : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B₁ B₂ B₃ e₁ e₂ e₃ : ℝ}
    (hConstantCase2 : w.SizeParams ω S n q) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    (hq : ∀ P ∈ ω.S, ∀ α, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    (hst : ∀ i ∈ [a₁, a₂, a₃], ∀ P ∈ ω.S, ∀ α, IsDecreasingProfile n (i P α))
    (hle : ∀ P α m μ, ((a₁ + a₂ + a₃) P α m μ : ℝ) ≤ S)
    (hB : B₁ + B₂ + B₃ + 3 * S ^ 30 ≤ G) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hBThreeNonneg : 0 ≤ B₃)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) (hEThreeLe : e₃ ≤ 1)
    (he : e₁ + e₂ + e₃ + 3 / S ≤ 1)
    (h₁ : w.Has2 ω S n a₁ β q B₁ e₁) (h₂ : w.Has2 ω S n a₂ β q B₂ e₂) (h₃ : w.Has2 ω S n a₃ β q B₃ e₃) :
    w.Has2 ω S n (fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) β q
      (B₁ + B₂ + B₃ + S ^ 31) (e₁ + e₂ + e₃ + 4 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  by_cases hNonzero : Nonempty σ
  · obtain ⟨α₀⟩ := hNonzero
    have hCardDPos : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr w.b.index_nonempty
    have hd : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast hCardDPos
    have hnLogPLeS : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
      intro P hP
      obtain ⟨hlq, hqMem⟩ := hConstantCase2 α₀
      have hqGeOne : (1 : ℝ) ≤ (q α₀ : ℝ) := by
        have := NeZero.ne (q α₀)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
      have hLogqNonneg : 0 ≤ Real.log (q α₀ : ℝ) := Real.log_nonneg hqGeOne
      have hLogqLeS : Real.log (q α₀ : ℝ) ≤ S := by nlinarith
      have hSevenLeP : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast ω.primeGe P hP
      have hPPos : (0 : ℝ) < ((P : ℕ) : ℝ) := by linarith
      have h1 : (1 : ℝ) ≤ 4 * S ^ 20 := by
        have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
        linarith
      have hPPowNLeQ : ((P : ℕ) : ℝ) ^ n ≤ (q α₀ : ℝ) := by
        have h2 := hqMem P hP
        have hp0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
        nlinarith
      calc (n : ℝ) * Real.log ((P : ℕ) : ℝ) = Real.log (((P : ℕ) : ℝ) ^ n) := by rw [Real.log_pow]
        _ ≤ Real.log (q α₀ : ℝ) := Real.log_le_log (by positivity) hPPowNLeQ
        _ ≤ S := hLogqLeS
    have hcard : (Fintype.card σ : ℝ) ≤ S := by
      have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
      linarith
    have hAOne := hst a₁ (by simp)
    have hATwo := hst a₂ (by simp)
    have hAThree := hst a₃ (by simp)
    have hle' : ∀ P α m μ, (a₁ P α m μ : ℝ) + a₂ P α m μ + a₃ P α m μ ≤ S := by
      intro P α m μ
      simpa [Pi.add_apply] using hle P α m μ
    have hS₁ : HasUniformProfileBounds ω S n a₁ := ⟨fun P hP => ⟨hAOne P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₂ P α m μ)
      have := NNReal.coe_nonneg (a₃ P α m μ); linarith⟩, hcard, hnLogPLeS⟩
    have hS₂ : HasUniformProfileBounds ω S n a₂ := ⟨fun P hP => ⟨hATwo P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₁ P α m μ)
      have := NNReal.coe_nonneg (a₃ P α m μ); linarith⟩, hcard, hnLogPLeS⟩
    have hAThreeSpec : HasUniformProfileBounds ω S n a₃ := ⟨fun P hP => ⟨hAThree P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₁ P α m μ)
      have := NNReal.coe_nonneg (a₂ P α m μ); linarith⟩, hcard, hnLogPLeS⟩
    have hASumSpec : HasUniformProfileBounds ω S n (a₁ + a₂ + a₃) :=
      ⟨fun P hP => ⟨fun α => admissible_add_three (hAOne P hP α) (hATwo P hP α) (hAThree P hP α), hle P⟩, hcard, hnLogPLeS⟩
    have hSumTripleA : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![a₁, a₂, a₃] i = a₁ + a₂ + a₃ := by
      simp [Fin.sum_univ_three]
    have hSumTripleB : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![B₁, B₂, B₃] i = B₁ + B₂ + B₃ := by
      simp [Fin.sum_univ_three]
    have hSumTripleE : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![e₁, e₂, e₃] i = e₁ + e₂ + e₃ := by
      simp [Fin.sum_univ_three]
    have hS30Nonneg : (0 : ℝ) ≤ S ^ 30 := by positivity
    have hsum := Setup2.Has2.sum2 (w := w) (β := β) hreg (Finset.univ : Finset (Fin 3)) (by simp; linarith)
      (a := ![a₁, a₂, a₃]) (fun i _ => by fin_cases i <;> simpa)
      (by rw [hSumTripleA]; exact hASumSpec) hConstantCase2 (B := ![B₁, B₂, B₃]) (e := ![e₁, e₂, e₃])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by rw [hSumTripleB]; linarith) (fun i _ => by fin_cases i <;> simpa)
      (fun i _ => by fin_cases i <;> simpa)
    rw [hSumTripleA, hSumTripleB, hSumTripleE] at hsum
    have hinv : 1 / S ≤ 3 / S := div_le_div_of_nonneg_right (by norm_num) hS0.le
    have hThetaOneEstimate := Setup2.Has2.meet2 hreg hASumSpec hσ hConstantCase2 (fun α P hP => hq P hP α) (θ := 1) (by simp; linarith)
      (by linarith) (by linarith) hsum
    have hMinEq2 : (fun P α i μ => min ((a₁ + a₂ + a₃) P α i μ) (1 : ℝ≥0)) =
        fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ) := by
      funext P α m μ
      simp [Pi.add_apply, min_comm]
    rw [hMinEq2] at hThetaOneEstimate
    have h31 : 3 * S ^ 30 ≤ S ^ 31 := by
      rw [pow_succ]
      nlinarith
    have h4 : 1 / S + 2 / S ≤ 4 / S := by
      rw [show 1 / S + 2 / S = 3 / S by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hS0.le
    intro X hX
    exact (hThetaOneEstimate X hX).mono (by linarith) (by linarith)
  · rw [not_nonempty_iff] at hNonzero
    intro X hX
    have hUniformEstimate : ∀ {b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B e : ℝ},
        w.HasWeightedApprox ω S n b (fun α o => lift2 (w.galoisConjugateBasis β) (X α o)) B e → 0 ≤ e := by
      intro b B e hb
      obtain ⟨y, f, -, hFNonneg, hfe, -⟩ := hb
      exact le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hFNonneg P)) hfe
    have h2 := hUniformEstimate (h₂ X hX)
    have h3 := hUniformEstimate (h₃ X hX)
    have hMinEq2 : (fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) = a₁ := by
      funext P α
      exact isEmptyElim α
    rw [hMinEq2]
    have h31 : (0 : ℝ) ≤ S ^ 31 := by positivity
    have h4 : (0 : ℝ) ≤ 4 / S := by positivity
    exact (h₁ X hX).mono (by linarith) (by linarith)

end ZeroEstimates.Field.Quantitative2
