/- Reading edition
Transports the number field approximation property along finite equivalences and extends
size bounds to constant families, intermediate moduli, and disjoint sums of index types.
-/

module
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.AuxiliaryBounds.H.HasSplitAtThreshold
public import P.AuxiliaryBounds.W.WeightedApproxDropAndExtract
public import P.AuxiliaryBounds.D.DyadicReindexingAndSizeBounds
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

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

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem Setup2.Has2.reindex3 {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasUniformProfileBounds ω S n a) {σ' : Type} [Fintype σ'] [DecidableEq σ'] {β : L ≃ₐ[ℚ] L} {q' : σ' → ℕ}
    [∀ α, NeZero (q' α)] (eqv : σ ≃ σ') {B e : ℝ} (h : w.Has2 ω S n a β (fun α => q' (eqv α)) B e) :
    w.Has2 ω S n (fun P => a P ∘ eqv.symm) β q' B e := by
  intro X hX
  have hX' : Uniform2 fun o α => X (eqv α) o := by
    have := Locality.nondegenerate_comp_equiv hX (Equiv.piCongrLeft (fun α => ResidueVector w.D (q' α)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').reindex3 hst eqv
  have key : ∀ α₁ α₂ : σ', α₁ = α₂ → (fun o => lift2 (w.galoisConjugateBasis β) (X α₁ o)) = fun o => lift2 (w.galoisConjugateBasis β) (X α₂ o) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α o => lift2 (w.galoisConjugateBasis β) (X (eqv α) o)) ∘ eqv.symm) = fun α o => lift2 (w.galoisConjugateBasis β) (X α o) := by
    funext α
    exact key _ _ (eqv.apply_symm_apply α)
  rw [h2] at h1
  exact h1

theorem size_params_const_of_unit {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n Q : ℕ} (h : w.SizeParams ω S n fun _ : Unit => Q)
    (ι : Type) : w.SizeParams ω S n fun _ : ι => Q := by
  exact fun _ => h ()

theorem size_params_of_between {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n q₀ q₁ Q : ℕ} (h₀ : w.SizeParams ω S n fun _ : Unit => q₀)
    (h₁ : w.SizeParams ω S n fun _ : Unit => q₁) (hq₀ : 0 < q₀) (hlo : q₀ ≤ Q) (hhi : Q ≤ q₁) :
    w.SizeParams ω S n fun _ : Unit => Q := by
  intro _
  have hQ : (0 : ℝ) < Q := by exact_mod_cast hq₀.trans_le hlo
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hQ (by exact_mod_cast hhi))
    (Nat.cast_nonneg _)) (h₁ ()).1, fun P hP => ((h₀ ()).2 P hP).trans (by exact_mod_cast hlo)⟩

theorem size_params_sum_elim {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {q : σ → ℕ} {q' : σ' → ℕ} (h : w.SizeParams ω S n q) (h' : w.SizeParams ω S n q') : w.SizeParams ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

end ZeroEstimates.Field.Quantitative2
