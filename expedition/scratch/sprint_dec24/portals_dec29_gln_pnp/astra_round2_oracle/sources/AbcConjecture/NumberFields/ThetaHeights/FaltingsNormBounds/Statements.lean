module
public import AbcConjecture.NumberFields.ThetaHeights.Statements.FaltingsHeight
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open NumberField Module IsDedekindDomain MvPolynomial

variable {g M : ℕ}

section Charts

variable {L F : Type} [Field L] [Field F] [Algebra L F]

def chartRing (hM : 0 < M) (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F)
    (b : Characteristic g M) : Subalgebra L (thetaFunctionField hM ρ) :=
  Algebra.adjoin L ({k | IsAlgebraic L k} ∪
    Set.range fun c => thetaRatio hM ρ c / thetaRatio hM ρ b)

def integralChartRing [NumberField L] (hM : 0 < M)
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (b : Characteristic g M) :
    Subring (thetaFunctionField hM ρ) :=
  Subring.closure ({k | ((algebraMap L (thetaFunctionField hM ρ)).comp
      (algebraMap (𝓞 L) L)).IsIntegralElem k} ∪
    Set.range fun c => thetaRatio hM ρ c / thetaRatio hM ρ b)

def chartWedge (hM : 0 < M) (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F)
    (b : Characteristic g M) (I : Fin g → Characteristic g M) :
    ⋀[thetaFunctionField hM ρ]^g Ω[thetaFunctionField hM ρ⁄L] :=
  exteriorPower.ιMulti _ g fun j =>
    KaehlerDifferential.D L _ (thetaRatio hM ρ (I j) / thetaRatio hM ρ b)

end Charts

def InLogSpan {L K : Type} [Field L] [Field K] [Algebra L K] (S : Subring K) (c : K)
    (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (u : Fin n → Fin g → Kˣ), (∀ j, a j ∈ S) ∧
    ω = c • ∑ j, a j • exteriorPower.ιMulti K g
      (fun i => ((u j i : K)⁻¹) • KaehlerDifferential.D L K (u j i))

namespace TopFormModel

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g)

def HasUniformLattice : Prop :=
  ∃ c : L, c ≠ 0 ∧ ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K']
    [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K'),
    (∀ c' : L', w'.valuation L' c' ≤ 1 → algebraMap L' K' c' ∈ O) →
      InLogLattice O (algebraMap L K' c) (m.formIn L' K')

def HasLatticeCharts : Prop :=
  ∃ (c : L) (n : ℕ) (S : Fin n → Subring K), c ≠ 0 ∧
    (∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K a ∈ O) → ∃ k, S k ≤ O.toSubring) ∧
    ∀ k, InLogSpan (S k) (algebraMap L K c) (m.formIn L K)

end TopFormModel

def NormalizedLogAbsAlgebraMap : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')), IsAbovePlace w w' →
    ∀ c : L, normalizedLogAbs w w' (algebraMap L L' c) = normalizedLogAbs w w c

def ThetaFunctionNonzero : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ c : Characteristic g M, ∃ z : Fin g → ℂ, thetaFunction M τ z c ≠ 0

def ThetaCoordinateNonzero : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F), IsThetaCone L i τ M F ρ →
        ∀ c, thetaRatio hM ρ c ≠ 0

def ThetaCoordinateNonzeroOf : Prop := ThetaFunctionNonzero → ThetaCoordinateNonzero

def ChartCover : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F), IsThetaCone L i τ M F ρ →
        ∀ O : ValuationSubring (thetaFunctionField hM ρ), ∃ b, ∀ c,
          thetaRatio hM ρ c / thetaRatio hM ρ b ∈ O

def ChartCoverOf : Prop := ThetaCoordinateNonzero → ChartCover

def ChartSpan : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ m : TopFormModel L (thetaFunctionField hM ρ) g, m.Regular →
          ∀ b, ∃ (n : ℕ) (a : Fin n → thetaFunctionField hM ρ)
            (I : Fin n → Fin g → Characteristic g M), (∀ j, a j ∈ chartRing hM ρ b) ∧
              m.formIn L (thetaFunctionField hM ρ) = ∑ j, a j • chartWedge hM ρ b (I j)

def IntegralChartSpan : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ m : TopFormModel L (thetaFunctionField hM ρ) g, m.Regular →
          ∃ c : L, c ≠ 0 ∧ ∀ b, InLogSpan (integralChartRing hM ρ b)
            (algebraMap L (thetaFunctionField hM ρ) c) (m.formIn L (thetaFunctionField hM ρ))

def IntegralChartSpanOf : Prop := ThetaCoordinateNonzero → ChartSpan → IntegralChartSpan

def ThetaLatticeCharts : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ m : TopFormModel L (thetaFunctionField hM ρ) g, m.Regular →
          m.HasLatticeCharts

def ThetaLatticeChartsOf : Prop := ChartCover → IntegralChartSpan → ThetaLatticeCharts

def UniformLatticeOfCharts : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g),
    m.HasLatticeCharts → m.HasUniformLattice

def NormSupBound : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g),
    m.HasUniformLattice → ∃ c : L, c ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L), m.finLogNorm w ≤ (normalizedLogAbs w w c : EReal)

def FinLogNormNonnegCofinite : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ThetaRelationsDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ m : TopFormModel L (thetaFunctionField hM ρ) g, m.Regular →
          ∀ᶠ w in Filter.cofinite, 0 ≤ m.finLogNorm w

def FiniteSupportOf : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : TopFormModel L K g),
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.finLogNorm w ≤ (normalizedLogAbs w w c : EReal)) →
    (∀ᶠ w in Filter.cofinite, 0 ≤ m.finLogNorm w) → (Function.support m.finLogNorm).Finite

def NormBoundsAboveOut : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ m : TopFormModel L (thetaFunctionField hM ρ) g, m.Regular →
          ∃ c : L, c ≠ 0 ∧ ∀ w, m.finLogNorm w ≤ (normalizedLogAbs w w c : EReal)

def NormBoundsOut : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ThetaRelationsDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ m : TopFormModel L (thetaFunctionField hM ρ) g, m.Regular →
          (∃ c : L, c ≠ 0 ∧ ∀ w, m.finLogNorm w ≤ (normalizedLogAbs w w c : EReal)) ∧
          (Function.support m.finLogNorm).Finite

end AbcNumberFields.ThetaHeights
