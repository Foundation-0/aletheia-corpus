module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.Charts

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial NumberField MeasureTheory

def ChartLocalFactorialAt (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ →
          ∀ (b : Characteristic g M) (φ : chartRing hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (chartRing hM ρ b) a) = i a) →
              haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
              UniqueFactorizationMonoid (Localization.AtPrime (RingHom.ker φ))

def ChartAnalyticCoprimeAt (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ →
          ∀ (b : Characteristic g M) (φ : chartRing hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (chartRing hM ρ b) a) = i a) →
            ∀ z₀ : Fin g → ℂ,
            (∀ k : chartRing hM ρ b, IsAlgebraic L (k : thetaFunctionField hM ρ) →
              ∀ᵐ z, thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ
                ((k : thetaFunctionField hM ρ) : F) z = φ k) →
            thetaFunction M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨thetaRatio hM ρ c / thetaRatio hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                thetaFunction M τ z₀ c / thetaFunction M τ z₀ b) →
            haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
            ∀ s t : chartRing hM ρ b, t ≠ 0 →
              IsRelPrime (algebraMap (chartRing hM ρ b) (Localization.AtPrime (RingHom.ker φ)) s)
                (algebraMap (chartRing hM ρ b) (Localization.AtPrime (RingHom.ker φ)) t) →
              (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)), IsOpen U ∧ z₀ ∈ U ∧
                AnalyticOnNhd ℂ H U ∧ ∀ᵐ z ∂(volume.restrict U),
                  thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ
                    (((s : thetaFunctionField hM ρ) / (t : thetaFunctionField hM ρ) :
                      thetaFunctionField hM ρ) : F) z = H z) →
              φ t ≠ 0

def ChartLocalRegularOf : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ChartLocalFactorialAt g M hM ∧ ChartAnalyticCoprimeAt g M hM) → ChartLocalRegular

end AbcNumberFields.ThetaHeights
