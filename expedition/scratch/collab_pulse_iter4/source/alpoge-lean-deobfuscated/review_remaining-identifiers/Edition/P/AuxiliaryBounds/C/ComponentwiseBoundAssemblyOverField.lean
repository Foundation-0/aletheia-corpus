/- Reading edition
Builds the equivalence isolating one index from its complement, shows nondegeneracy
restricts to a single component, and assembles per-component bounds over a Galois number
field into a joint bound.
-/

module
public import P.AuxiliaryBounds.F.FieldApproximantCombination
public import P.AuxiliaryBounds.N.NumberFieldApproximationClosure
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.AuxiliaryBounds.P.PrimePowerReductionCompatibility
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds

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

private def unitSumComplEquiv2 {σ : Type} [DecidableEq σ] (α : σ) : Unit ⊕ {γ : σ // γ ≠ α} ≃ σ where
  toFun := Sum.elim (fun _ => α) Subtype.val
  invFun γ := if h : γ = α then Sum.inl () else Sum.inr ⟨γ, h⟩
  left_inv y := by
    rcases y with u | ⟨γ, hγ⟩
    · simp
    · simp [hγ]
  right_inv γ := by
    by_cases h : γ = α
    · subst h
      simp
    · simp [h]

private theorem nondegenerate_single_component {D : Type} [Fintype D] [DecidableEq D] {σ : Type} [Fintype σ] [DecidableEq σ]
    {Q : σ → ℕ} [∀ γ, NeZero (Q γ)] {X : (γ : σ) → SampleDomain → ResidueVector D (Q γ)} (hX : Uniform2 fun o γ => X γ o) (α : σ) :
    Uniform2 fun o (_ : Unit) => X α o := by
  let f : ((γ : σ) → ResidueVector D (Q γ)) →+ (Unit → ResidueVector D (Q α)) :=
    { toFun := fun g _ => g α, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨Function.update (0 : (γ : σ) → ResidueVector D (Q γ)) α (c ()), ?_⟩
    funext u
    simp [f]
  exact Uniform2.comp hX (uniform_fibers_surjective_add_hom f hf)

theorem Setup2.Has2.of_components2 {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ S) {s : σ → Nat.Primes → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : σ → ℝ} (hB : ∀ α, B α ≤ G) (hBs : ∑ α, B α ≤ G)
    (he : ∀ α, e α ≤ 1) (hst : ∀ α, ∀ P ∈ ω.S, IsDecreasingProfile n (s α P)) (hle : ∀ α P m μ, (s α P m μ : ℝ) ≤ 1)
    (hConstantCase2 : w.SizeParams ω S n q) (h : ∀ α, w.Has2 ω S n (fun P (_ : Unit) => s α P) β (fun _ => q α) (B α) (e α)) :
    w.Has2 ω S n (fun P α => s α P) β q (∑ α, B α + S ^ 31) (∑ α, e α + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hZeroAdmissible : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rcases isEmpty_or_nonempty σ with hSigmaEmpty | ⟨⟨α₀⟩⟩
  · intro X _
    have h0 : (fun P (α : σ) => s α P) = 0 := by
      funext P α
      exact (IsEmpty.false α).elim
    rw [h0]
    refine (w.approx_zero_weights ω hS0 n _).mono ?_ ?_
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
  have hnLogPLeS : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro P hP
    obtain ⟨qVal, hq⟩ := Setup2.SizeParams.toBase5 w hConstantCase2 α₀
    have h4 := hq P hP
    have hpos : (0 : ℝ) < (P : ℝ) ^ n := by
      have : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have hOneLeSPow : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hle' : (P : ℝ) ^ n ≤ (q α₀ : ℝ) := by nlinarith
    calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log (q α₀ : ℝ) := Real.log_le_log hpos hle'
      _ ≤ S := qVal
  set t : σ → Nat.Primes → σ → ℕ → ℝ → ℝ≥0 :=
    fun α P γ => if γ = α then s α P else 0 with ht
  have hTValid : ∀ α, HasUniformProfileBounds ω S n (t α) := by
    intro α
    refine ⟨fun P hP => ⟨fun γ => ?_, fun γ m μ => ?_⟩, hσ, hnLogPLeS⟩
    · by_cases hγ : γ = α
      · simp only [ht, hγ, if_true]
        exact hst α P hP
      · simp only [ht, hγ, if_false]
        exact hZeroAdmissible
    · by_cases hγ : γ = α
      · simp only [ht, hγ, if_true]
        exact (hle α P m μ).trans hS1
      · simp only [ht, hγ, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ α, t α = fun P (γ : σ) => s γ P := by
    funext P γ
    simp [ht, Finset.sum_apply]
  have hFamilyValid : HasUniformProfileBounds ω S n (fun P (α : σ) => s α P) :=
    ⟨fun P hP => ⟨fun α => hst α P hP, fun α m μ => (hle α P m μ).trans hS1⟩, hσ, hnLogPLeS⟩
  have hHasAll : ∀ α, w.Has2 ω S n (t α) β q (B α) (e α) := by
    intro α X hX
    have h1 := h α (fun _ => X α) (nondegenerate_single_component hX α)
    have hsa : HasUniformProfileBounds ω S n (fun P (_ : Unit) => s α P) :=
      ⟨fun P hP => ⟨fun _ => hst α P hP, fun _ m μ => (hle α P m μ).trans hS1⟩, by simpa using hS1, hnLogPLeS⟩
    have h2 := h1.extend_by_zero2 hsa (fun (y : {γ : σ // γ ≠ α}) o => lift2 (w.galoisConjugateBasis β) (X y.1 o))
    have hSingleton : HasUniformProfileBounds ω S n
        (fun P => Sum.elim (fun _ : Unit => s α P) (0 : {γ : σ // γ ≠ α} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hnLogPLeS⟩
      · rintro (u | y)
        · exact hst α P hP
        · exact hZeroAdmissible
      · rintro (u | y) m μ
        · exact (hle α P m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (unitSumComplEquiv2 α)]
        exact hσ
    have h3 := h2.reindex3 hSingleton (unitSumComplEquiv2 α)
    have e1 : t α = fun P => Sum.elim (fun _ : Unit => s α P) (0 : {γ : σ // γ ≠ α} → ℕ → ℝ → ℝ≥0) ∘
        (unitSumComplEquiv2 α).symm := by
      funext P γ
      by_cases hγ : γ = α
      · subst hγ
        simp [ht, unitSumComplEquiv2]
      · simp [ht, unitSumComplEquiv2, hγ]
    have e2 : (fun (γ : σ) o => lift2 (w.galoisConjugateBasis β) (X γ o)) = Sum.elim (fun (_ : Unit) o => lift2 (w.galoisConjugateBasis β) (X α o))
        (fun (y : {γ : σ // γ ≠ α}) o => lift2 (w.galoisConjugateBasis β) (X y.1 o)) ∘ (unitSumComplEquiv2 α).symm := by
      funext γ
      by_cases hγ : γ = α
      · subst hγ
        simp [unitSumComplEquiv2]
      · simp [unitSumComplEquiv2, hγ]
    rw [e1, e2]
    exact h3
  have hS := Setup2.Has2.sum2 hreg Finset.univ (by simpa using hσ) (fun α _ => hTValid α) (by rw [hsum]; exact hFamilyValid)
    hConstantCase2 (fun α _ => hB α) hBs (fun α _ => he α) (fun α _ => hHasAll α)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith [pow_le_pow_right₀ hS1 (show 30 ≤ 31 by norm_num)]) le_rfl

end ZeroEstimates.Field.Quantitative2
