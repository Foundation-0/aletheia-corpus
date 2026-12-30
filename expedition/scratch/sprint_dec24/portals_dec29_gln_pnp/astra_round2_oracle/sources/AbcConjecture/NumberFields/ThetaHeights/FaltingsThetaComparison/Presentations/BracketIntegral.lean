module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

def kaehlerWronskian (L' : Type) {K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (f : Fin (g + 1) → K') : ⋀[K']^g Ω[K'⁄L'] :=
  ∑ k : Fin (g + 1), ((-1 : K') ^ (k : ℕ) * f k) •
    exteriorPower.ιMulti K' g (fun j : Fin g => KaehlerDifferential.D L' K' (f (k.succAbove j)))

def normalizedBracket (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → Characteristic g M) (b : Characteristic g M) : ℂ :=
  zJacobian M τ z I / ((2 * Real.pi * Complex.I) ^ g * thetaConstant M τ b ^ 2)

def biconeWeight (g M : ℕ) : Characteristic g M ⊕ Characteristic g M → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

def UniversalBracketIntegral (g M N₁ : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → Characteristic g M) (b : Characteristic g M),
    ∃ (n : ℕ) (d : Fin n → MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℤ),
      (∀ j, (d j).IsWeightedHomogeneous (biconeWeight g M) ((j + 1) * (g + 1))) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → thetaConstant M τ b ≠ 0 → ∀ z : Fin g → ℂ,
        (N₁ * normalizedBracket M τ z I b) ^ n +
          ∑ j : Fin n, aeval (Sum.elim (fun c => thetaConstant M τ c / thetaConstant M τ b)
            (fun c => thetaFunction M τ z c)) (d j) *
            (N₁ * normalizedBracket M τ z I b) ^ (n - 1 - (j : ℕ)) = 0

def UniversalBracketIntegralOut : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    UniversalBracketIntegral g M N₁

def KaehlerWronskianQuotient : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (f : Fin (g + 1) → K'),
    f 0 ≠ 0 →
      f 0 ^ (g + 1) • exteriorPower.ιMulti K' g
          (fun j : Fin g => KaehlerDifferential.D L' K' (f j.succ / f 0)) =
        kaehlerWronskian L' f

def KaehlerWronskianExpand : Prop :=
  ∀ (g : ℕ) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] (ι : Type) [Fintype ι]
    (a : Fin (g + 1) → ι → L') (r : ι → K'),
    kaehlerWronskian L' (fun j => ∑ c, algebraMap L' K' (a j c) * r c) =
      ∑ e : Fin (g + 1) → ι, (∏ j, algebraMap L' K' (a j (e j))) •
        kaehlerWronskian L' (fun j => r (e j))

def TopFormsLine : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : TopFormModel L K g) (ω : ⋀[K]^g Ω[K⁄L]), ∃ e : K, ω = e • m.formIn L K

def WronskianBaseChange : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : TopFormModel L K g) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (f : Fin (g + 1) → K) (e : K),
    kaehlerWronskian L f = e • m.formIn L K →
      kaehlerWronskian L' (fun j => algebraMap K K' (f j)) = algebraMap K K' e • m.formIn L' K'

def RealizeInjective : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F), Siegel τ → IsThetaCone L i τ M F ρ →
    ∀ k : thetaFunctionField hM ρ,
      (∀ᵐ z, thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ (k : F) z = 0) → k = 0

def RealizeAeval : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F), Siegel τ → IsThetaCone L i τ M F ρ →
    (∀ c, ∀ᵐ z, thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ (thetaRatio hM ρ c : F) z =
      thetaFunction M τ z c / thetaFunction M τ z (zeroCharacteristic hM)) ∧
    ∀ (ι : Type) [Fintype ι] (P : MvPolynomial ι L) (k : ι → thetaFunctionField hM ρ),
      ∀ᵐ z, thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ ((aeval k P : thetaFunctionField hM ρ) : F)
        z = eval₂ i (fun j => thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ (k j : F) z) P

def RealizeWronskianCoefficient : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L) (κ : ℂ),
      thetaConstant M τ = κ • (i ∘ y) → κ ≠ 0 →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ m₀ : TopFormModel L (thetaFunctionField hM ρ) g,
          (∀ᵐ z, formDensity hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          ∀ (b : Characteristic g M) (e : Fin (g + 1) → Characteristic g M)
            (V : thetaFunctionField hM ρ), y b ≠ 0 →
            kaehlerWronskian L (fun j => thetaRatio hM ρ (e j)) =
              V • (algebraMap L (thetaFunctionField hM ρ) (y b ^ 2) • m₀.formIn L _) →
            ∀ᵐ z, thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ (V : F) z =
              normalizedBracket M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) b /
                thetaFunction M τ z (zeroCharacteristic hM) ^ (g + 1)

def BracketIntegralAtOf : Prop :=
  KaehlerWronskianQuotient → KaehlerWronskianExpand → TopFormsLine → WronskianBaseChange →
    RealizeInjective → RealizeAeval → RealizeWronskianCoefficient → ThetaChiNonvanishing →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), 4 ∣ M → UniversalBracketIntegral g M N₁ →
      BracketIntegralAt g M hM N₁


def FibreJacobianIntegral (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → Characteristic g M,
    ∃ q : Polynomial (MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℚ), q.Monic ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), Siegel τ →
        q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * thetaConstant M τ c)
            (fun c => (t : ℂ) * thetaFunction M τ z c))).toRingHom
          ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (zJacobian M τ z I / (2 * Real.pi * Complex.I) ^ g)) = 0

def UniversalBracketIntegralOf : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → FibreJacobianIntegral g M) →
    UniversalBracketIntegralOut

end AbcNumberFields.ThetaHeights
