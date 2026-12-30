module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsHeight.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open NumberField IsDedekindDomain MvPolynomial MeasureTheory

def SumLogNormEmbeddings : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    ∑ s : L →+* ℂ, Real.log ‖s c‖ = Real.log |(Algebra.norm ℚ c : ℝ)|

def FinsumPlaceOrderLog : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    (Function.support fun w : HeightOneSpectrum (𝓞 L) =>
        (placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)).Finite ∧
      ∑ᶠ w : HeightOneSpectrum (𝓞 L), (placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal) =
        Real.log |(Algebra.norm ℚ c : ℝ)|

def ArchSqNormSmul : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : TopFormModel L K g) (c : L)
    (hc : c ≠ 0) (s : L →+* ℂ), (m.smul c hc).archSqNorm s = (‖s c‖₊ : ENNReal) ^ 2 * m.archSqNorm s

def FormInSmul : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)
    (c : L) (hc : c ≠ 0) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L K K'],
    (m.smul c hc).formIn L' K' = algebraMap L K' c • m.formIn L' K'

def FormInOfSameForm : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m m' : TopFormModel L K g), m.SameForm m' →
    ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K']
      [IsScalarTower L L' K'] [IsScalarTower L K K'], m.formIn L' K' = m'.formIn L' K'

def FinLogNormSmul : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)
    (c : L) (hc : c ≠ 0) (w : HeightOneSpectrum (𝓞 L)),
    (m.smul c hc).finLogNorm w =
      m.finLogNorm w + ((-((placeOrder w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) : ℝ) : EReal)

def RelFaltingsHeightEqReal : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g),
    m.Regular → (Function.support m.finLogNorm).Finite → (∀ w, m.finLogNorm w ≠ ⊤ ∧ m.finLogNorm w ≠ ⊥) →
    m.relFaltingsHeight = ((-((∑ᶠ w : HeightOneSpectrum (𝓞 L), (m.finLogNorm w).toReal) +
      ∑ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log (m.archSqNorm s).toReal) : ℝ) : EReal)

def PolynomialZeroSetNull : Prop :=
  ∀ (g : ℕ) (P : MvPolynomial (Fin g) ℂ), P ≠ 0 → volume {z : Fin g → ℂ | eval z P = 0} = 0

def ArchSqNormRefine : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : TopFormModel L K g),
    m.ring ≤ m'.ring → (∀ j, (m.coord j : K) = m'.coord j) → (m.coeff : K) = m'.coeff →
    ∀ s : L →+* ℂ, m.archSqNorm s = m'.archSqNorm s

def ArchSqNormChangeOfCoordinates : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : TopFormModel L K g),
    m.ring = m'.ring → m.SameForm m' → ∀ s : L →+* ℂ, m.archSqNorm s = m'.archSqNorm s

def CommonRefinement : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : TopFormModel L K g),
    ∃ n n' : TopFormModel L K g, m.ring ≤ n.ring ∧ (∀ j, (m.coord j : K) = n.coord j) ∧
      (m.coeff : K) = n.coeff ∧ m'.ring ≤ n'.ring ∧ (∀ j, (m'.coord j : K) = n'.coord j) ∧
      (m'.coeff : K) = n'.coeff ∧ n.ring = n'.ring

def ThetaLineDifferentiable : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∀ (c : Characteristic g M) (z w : Fin g → ℂ),
    Differentiable ℂ fun t : ℂ => thetaFunction M τ (z + t • w) c

def ThetaRelationsIsPrime : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    (thetaRelations L i τ M).IsPrime

def ThetaRelationsHomogeneous : Prop :=
  ∀ (g M : ℕ), 0 < g → ∀ (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ P ∈ thetaRelations L i τ M, ∀ d : ℕ, homogeneousComponent d P ∈ thetaRelations L i τ M

def ThetaNullNotRelation : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Characteristic g M) ∉ thetaRelations L i τ M

def ThetaFunctionFieldTranscendenceBasis : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∃ x : Fin g → thetaFunctionField hM ρ, IsTranscendenceBasis L x

def RegularModelExists : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∃ m : TopFormModel L (thetaFunctionField hM ρ) g, m.Regular

def ThetaRelationsIsPrimeOf : Prop := ThetaLineDifferentiable → ThetaRelationsIsPrime

def ArchSqNormRefineOf : Prop := PolynomialZeroSetNull → ArchSqNormRefine

def ArchSqNormChangeOfCoordinatesOf : Prop := PolynomialZeroSetNull → ArchSqNormChangeOfCoordinates

def FinLogNormSmulOf : Prop := FormInSmul → FinLogNormSmul

def ThetaFunctionFieldTranscendenceBasisOf : Prop :=
  ThetaRelationsHomogeneous → ThetaRelationsIsPrime → ThetaFunctionFieldTranscendenceBasis

def RegularModelExistsOf : Prop := ThetaFunctionFieldTranscendenceBasis → RegularModelExists

def GaussLatticeBound : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] (g : ℕ) (x : Fin g → K'),
    IsTranscendenceBasis L' x → (⊤ : IntermediateField L' K').FG →
    ∀ (w' : HeightOneSpectrum (𝓞 L')) (t : L'), t ≠ 0 →
    w'.valuation L' t < 1 →
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ a : K', ∃ k : ℕ, algebraMap L' K' (t ^ k) * a ∈ O) ∧
      ∃ b : K', b ≠ 0 ∧ ∀ (c : K') (ω : ⋀[K']^g Ω[K'⁄L']), InLogLattice O c ω →
        ∃ a ∈ O, ω = (c * b * a) • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (x j)

def FinNormAtNonempty : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')),
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) →
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → IsAbovePlace w w' →
    (m.finNormAt (K' := K') w w').Nonempty

def FinNormAtNonemptyOf : Prop := GaussLatticeBound → FinNormAtNonempty

end AbcNumberFields.ThetaHeights
