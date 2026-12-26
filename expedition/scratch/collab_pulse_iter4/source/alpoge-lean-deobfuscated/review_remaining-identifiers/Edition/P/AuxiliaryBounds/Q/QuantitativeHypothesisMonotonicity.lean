/- Reading edition
Shows the quantitative hypothesis is stable under agreement of profiles on relevant
primes, monotone in the bound and error parameters, and transported along equivalences of
index types.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.H.HasSplitAtThreshold
public import P.AuxiliaryBounds.W.WeightedApproxDropAndExtract
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace HypothesisTransport

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem congr_of_eq_on_prime_support {σ : Type} [Fintype σ] [DecidableEq σ] {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → 𝓞 L} {B e : ℝ} (h : w.HasWeightedApprox ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.HasWeightedApprox ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem has_mono2 {σ : Type} [Fintype σ] [DecidableEq σ] {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.Has2 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.Has2 ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem has_of_equiv {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : Setup2 L}
    {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {β : L ≃ₐ[ℚ] L} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : HasUniformProfileBounds ω S n a) (haEq2 : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.Has2 ω S n a β p B e) : w.Has2 ω S n a' β q B e := by
  obtain rfl : p = fun α => q (eq α) := funext hp
  intro X hX
  have hX' : Uniform2 fun o (α : σ) => X (eq α) o := by
    have := Locality.nondegenerate_comp_equiv hX (Equiv.piCongrLeft (fun β => ResidueVector w.D (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α => X (eq α)) hX').reindex3 hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → (fun o => lift2 (w.galoisConjugateBasis β) (X β₁ o)) = fun o => lift2 (w.galoisConjugateBasis β) (X β₂ o) := by
    rintro _ _ rfl; rfl
  have e1 : ((fun α o => lift2 (w.galoisConjugateBasis β) (X (eq α) o)) ∘ eq.symm) = fun β' o => lift2 (w.galoisConjugateBasis β) (X β' o) := by
    funext β'
    exact key _ _ (eq.apply_symm_apply β')
  rw [e1] at h1
  refine congr_of_eq_on_prime_support h1 fun P hP => ?_
  funext β'
  simp [haEq2 P hP]

end HypothesisTransport

end ZeroEstimates.Field.Quantitative2
