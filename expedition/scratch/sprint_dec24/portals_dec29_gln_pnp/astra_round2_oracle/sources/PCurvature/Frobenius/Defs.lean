import PCurvature.Defs
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.PowerSeries.Expand

noncomputable section
namespace PCurvatureTheory
open Polynomial Matrix
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

instance instUniformContinuousConstSMulPadicIntPadicAlgCl : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) := ⟨fun c => by
  simpa only [algebraMap_smul] using uniformContinuous_const_smul (X := PadicAlgCl p) (algebraMap ℤ_[p] ℚ_[p] c)⟩

def Overconvergent (q : ℤ_[p][X]) (f : ℤ_[p]⟦X⟧) : Prop :=
  ∃ C : ℕ, ∀ j : ℕ, ∃ (k : ℕ) (G : ℤ_[p][X]), k ≤ C * j ∧ G.natDegree ≤ C * j ∧ (p : ℤ_[p]⟦X⟧) ^ j ∣ (q : ℤ_[p]⟦X⟧) ^ k * f - G

def value (q : ℤ_[p][X]) (α : ℂ_[p]) (f : ℤ_[p]⟦X⟧) : ℂ_[p] :=
  Classical.epsilon fun z => ∀ (j k : ℕ) (G : ℤ_[p][X]), (p : ℤ_[p]⟦X⟧) ^ j ∣ (q : ℤ_[p]⟦X⟧) ^ k * f - G →
    ‖aeval α q ^ k * z - aeval α G‖ ≤ ‖(p : ℂ_[p])‖ ^ j

structure Crystal (T : Sys ℤ_[p] ι) where
  Y : Matrix ι ι ℤ_[p]⟦X⟧
  solves : T.Solves Y
  initial : Y.map PowerSeries.constantCoeff = 1
  g : Matrix ι ι ℤ_[p]⟦X⟧
  ginv : Matrix ι ι ℤ_[p]⟦X⟧
  mul_inverse₂ : g * ginv = 1
  overconvergent (a b) : Overconvergent T.q (g a b)
  overconvergent_inverse (a b) : Overconvergent T.q (ginv a b)
  horizontal : g * Y.map (PowerSeries.expand p (NeZero.ne p)) = Y * g.map fun f => PowerSeries.C f.constantCoeff
  independent (h : Matrix ι ι ℤ_[p][X]) : (p : ℤ_[p]⟦X⟧) ∣ ∑ a, ∑ b, (h a b : ℤ_[p]⟦X⟧) * Y a b → ∀ a b, (p : ℤ_[p][X]) ∣ h a b

def Sys.points (T : Sys ℤ_[p] ι) (n : ℕ) : Set ℂ_[p] := {α | α ^ p ^ n = α ∧ ‖aeval α T.q‖ = 1}

def Crystal.frob {T : Sys ℤ_[p] ι} (Φ : Crystal T) (n : ℕ) (α : ℂ_[p]) : Matrix ι ι ℂ_[p] :=
  ((List.range n).map fun i => Φ.g.map (value T.q (α ^ p ^ i))).prod

def Crystal.trace {T : Sys ℤ_[p] ι} (Φ : Crystal T) (n : ℕ) (α : ℂ_[p]) : ℂ_[p] := (Φ.frob n α).trace * (Φ.frob n 0)⁻¹.trace

def AtSplitPrimes (Q : ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop :=
  ∃ (p₀ : ℕ) (P : ℚ[X]), P ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → (P.map (algebraMap ℚ ℚ_[p])).Splits → Q p

def Units : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] [DecidableEq ι] (S : Sys F ι), S.IsG → S.Irred → S.Tame →
  AtSplitPrimes fun p _ => ∀ (f : F →+* ℚ_[p]) (T : Sys ℤ_[p] ι), T.map (algebraMap ℤ_[p] ℚ_[p]) = S.map f → ∀ Φ : Crystal T,
    ∀ n > 0, ∀ α ∈ T.points n, ∀ a ∈ spectrum ℂ_[p] (Φ.frob n α), ∀ b ∈ spectrum ℂ_[p] (Φ.frob n α),
      ∃ k : ℕ, IsIntegral ℤ ((p : ℂ_[p]) ^ k * (a / b))

def Purity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] [DecidableEq ι] (S S' : Sys F ι), S'.q = S.q →
  S.IsG → S.Irred → S.Tame → S'.IsG → S'.Irred → S'.Tame →
  AtSplitPrimes fun p _ => ∀ (f : F →+* ℚ_[p]) (T T' : Sys ℤ_[p] ι),
    T.map (algebraMap ℤ_[p] ℚ_[p]) = S.map f → T'.map (algebraMap ℤ_[p] ℚ_[p]) = S'.map f →
    ∀ (Φ : Crystal T) (Φ' : Crystal T') (j : ℂ_[p] ≃+* ℂ), (∀ n > 0, ∀ α ∈ T.points n, j (Φ'.trace n α) = star (j (Φ.trace n α))) →
    ∀ n > 0, ∀ α ∈ T.points n, ∀ a ∈ spectrum ℂ_[p] (Φ.frob n α), ∀ b ∈ spectrum ℂ_[p] (Φ.frob n 0), ‖j a‖ ≤ ‖j b‖

end PCurvatureTheory
