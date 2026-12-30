module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsHeight.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial IsDedekindDomain NumberField

variable {g M : ℕ}

def zeroCharacteristic (hM : 0 < M) : Characteristic g M :=
  (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

def thetaRatio {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (c : Characteristic g M) :
    thetaFunctionField hM ρ :=
  ⟨ρ (X c) / ρ (X (zeroCharacteristic hM)), IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩

def thetaLinearForm {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) {L' K' : Type} [Field L'] [Field K']
    [Algebra L' K'] [Algebra (thetaFunctionField hM ρ) K'] (a : Characteristic g M → L') : K' :=
  ∑ c, algebraMap L' K' (a c) * algebraMap (thetaFunctionField hM ρ) K' (thetaRatio hM ρ c)

def IsGaussValuation {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
    {n : ℕ} (w' : HeightOneSpectrum (𝓞 L')) (u : Fin n → K') (O : ValuationSubring K') : Prop :=
  ∀ P : MvPolynomial (Fin n) L', aeval u P ∈ O ↔ ∀ d, w'.valuation L' (P.coeff d) ≤ 1

def twistedThetaRelations (L : Type) [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (M : ℕ) (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ) :
    Ideal (MvPolynomial (Characteristic g M) L) :=
  RingHom.ker (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    fun c z => ε c * thetaFunction M τ z (σ c))

def twistedThetaValue {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ)
    (P : MvPolynomial (Characteristic g M) L) (z : Fin g → ℂ) : ℂ :=
  MvPolynomial.eval₂ s (fun c => ε c * thetaFunction M τ z (σ c)) P

open Classical in
def thetaRealize {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (k : F) (z : Fin g → ℂ) : ℂ :=
  if h : ∃ PQ : MvPolynomial (Characteristic g M) L × MvPolynomial (Characteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 then
    twistedThetaValue s τ σ ε h.choose.1 z / twistedThetaValue s τ σ ε h.choose.2 z
  else 0

def formDensity {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F} (m : TopFormModel L (thetaFunctionField hM ρ) g)
    (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (z : Fin g → ℂ) : ℂ :=
  thetaRealize s τ σ ε ρ ((m.coeff : thetaFunctionField hM ρ) : F) z *
    (Matrix.of fun j k : Fin g =>
      fderiv ℂ (thetaRealize s τ σ ε ρ ((m.coord j : thetaFunctionField hM ρ) : F)) z
        (Pi.single k 1)).det

end AbcNumberFields.ThetaHeights
