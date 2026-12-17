/- Reading edition
Defines algebraic theta null points over number fields and formulates height bounds,
tangent determinant nonvanishing, height comparisons, kernel relations for jets, torsion
value heights and density of torsion evaluations, plus their combination.
-/

import P.AdditionalResults.Z.ZilberPinkMathlibWrapper
import P.AdditionalResults.T.ThetaFunctionsWithRealCharacteristics

namespace PeriodLatticeRealization

open Transcendence.K MvPolynomial NumberField Height Module Matrix

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def thetaNullValue (M : ℕ) (Ω : Matrix ν ν ℂ) (b : LayeredIndex ν M) : ℂ := thetaChar Ω (point2 b)

noncomputable def jets (Ω : Matrix ν ν ℂ) (a : V ν) (j : Option ν) : ℂ :=
  ∑' l : ν → ℤ, j.elim 1 (fun i => (l i : ℂ) + a.1 i) *
    ex ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ hcLe2 a.2)

noncomputable def jetMatrix (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) : Matrix (LayeredIndex ν N) (Option ν) ℂ :=
  of fun b j => ex (sym (point2 b) a) * jets Ω (a + point2 b) j

noncomputable def trivialAbelianVariety (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (b : LayeredIndex ν N) : ℂ := jetMatrix N Ω a b none

noncomputable def tangent2 (N : ℕ) (Ω : Matrix ν ν ℂ) (a : V ν) (I : Option ν → LayeredIndex ν N) : ℂ :=
  ((jetMatrix N Ω a).submatrix I id).det

noncomputable def scaledShiftPoint (M : ℕ) (l : (ν → ℤ) × (ν → ℤ)) : V ν := (M : ℝ)⁻¹ • localShiftPoint l

end

def LatticeDescription {L ι : Type} [Field L] (i : L →+* ℂ) (y : ι → L) (v : ι → ℂ) : Prop := ∃ κ : ℂ, κ ≠ 0 ∧ v = κ • (i ∘ y)

structure AlgebraicThetaPoint (g M : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  i : L →+* ℂ
  y : LayeredIndex (Fin g) M → L
  siegelProof : CellAssignment Ω
  root : ∃ ζ, i ζ = ex (1 / M ^ 2)
  hMatchesClass : LatticeDescription i y (thetaNullValue M Ω)

def ThetaHeightBound2 (g M : ℕ) (C : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L),
  logHeight z.y ≤ C (finrank ℚ L) * (1 + Real.log |(discr L : ℝ)|)

def UniformThetaHeightBound (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop := ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ThetaHeightBound2 g (M g) (C g)

def TangentDeterminantNonzero (g N : ℕ) : Prop := ∀ Ω : Matrix (Fin g) (Fin g) ℂ, CellAssignment Ω → ∀ a, tangent2 N Ω a ≠ 0

def TangentHeightComparison (g N M c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L) l w,
  LatticeDescription z.i w (tangent2 N z.Ω (scaledShiftPoint M l)) → (g + 2) * logHeight z.y ≤ logHeight w + c * finrank ℚ L

def ExistsTangentComparison : Prop := ∀ g, ∃ N ≠ 0, 8 ∣ N ∧ TangentDeterminantNonzero g N ∧ ∀ M ≠ 0, N ∣ M → ∃ c, TangentHeightComparison g N M c

def ComputableTangentComparison : Prop := ∃ (N : ℕ → ℕ) (c : ℕ → ℕ → ℕ), Computable N ∧ Computable₂ c ∧
  ∀ g, N g ≠ 0 ∧ 8 ∣ N g ∧ TangentDeterminantNonzero g (N g) ∧ ∀ M ≠ 0, N g ∣ M → TangentHeightComparison g (N g) M (c g M)

def RelationGradientKernel : Prop := ∀ (g N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (Q : MvPolynomial (LayeredIndex (Fin g) N) ℂ), CellAssignment Ω →
  Q.IsHomogeneous k → (∀ a, eval (trivialAbelianVariety N Ω a) Q = 0) →
    ∀ a j, ∑ b, eval (trivialAbelianVariety N Ω a) (pderiv b Q) * jetMatrix N Ω a b j = 0

def TorsionValueHeightBound : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L), M ≠ 0 → N ∣ M →
  ∀ l, ∃ x, LatticeDescription z.i x (trivialAbelianVariety N z.Ω (scaledShiftPoint M l)) ∧ logHeight x ≤ logHeight z.y

def TorsionEvaluationDensity : Prop := ∀ (g N M k r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (S : Finset (MvPolynomial (Fin r × LayeredIndex (Fin g) N) ℂ)), CellAssignment Ω → Even N → M ≠ 0 → N * k.factorial ∣ M →
  ∑ H ∈ S, H.totalDegree ≤ k →
  (∀ H ∈ S, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
    ∃ a : Fin r → V (Fin g), eval (fun v => trivialAbelianVariety N Ω (a v.1) v.2) H ≠ 0) →
  ∃ l : Fin r → _, ∀ H ∈ S, eval (fun v => trivialAbelianVariety N Ω (scaledShiftPoint M (l v.1)) v.2) H ≠ 0

def ProjectiveChartBounds (k : ℕ → ℕ → ℕ) : Prop := ∀ (g N M : ℕ) (L : Type) [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L),
  Even N → TangentDeterminantNonzero g N → M ≠ 0 → N * (k g N).factorial ∣ M →
  ∃ (f : Option (Fin g) → LayeredIndex (Fin g) N) (d : ℕ) (ρ : LayeredIndex (Fin g) N → (Fin d → Option (Option (Fin g))) → L), d ≤ k g N ∧
    (∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (trivialAbelianVariety N z.Ω a ∘ f) Q = 0) → Q = 0) ∧
    logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ k g N * (logHeight z.y + finrank ℚ L) ∧
    ∀ b ∉ Set.range f, let Q : MvPolynomial _ ℂ := ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b f)
      (∀ a, eval (trivialAbelianVariety N z.Ω a) Q = 0) ∧ ∃ a, eval (trivialAbelianVariety N z.Ω a) (pderiv b Q) ≠ 0

def ComputableHeightBound : Prop := ∀ (e : ℕ → ℕ) (k : ℕ → ℕ → ℕ), ∃ m r : ℕ → ℕ → ℕ,
  (Computable e → Computable₂ k → Computable₂ m ∧ Computable₂ r) ∧ ∀ C, HeightFunctions.EliminationBound e C → RelationGradientKernel →
    TorsionValueHeightBound → TorsionEvaluationDensity → ProjectiveChartBounds k → ∀ g N c, N ≠ 0 → Even N → TangentDeterminantNonzero g N →
      TangentHeightComparison g N (N * (m g N + 1)) c →
        ThetaHeightBound2 g (N * (m g N + 1)) fun d => r g N * (c + 1) * d + ∑ n ∈ Finset.range (r g N), C n d

def IntegralAndThueCorollaries : Prop := ∀ e C, HeightFunctions.EliminationBound e C →
  (∃ M C', UniformThetaHeightBound M C' ∧ (Computable₂ C → ∀ g, Computable (C' g))) ∧
    (Computable e → Computable₂ C → ∃ M C', Computable M ∧ Computable₂ C' ∧ UniformThetaHeightBound M C')

end PeriodLatticeRealization
