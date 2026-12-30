module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open NumberField Module MvPolynomial MeasureTheory

def ThetaHolomorphic : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ c : Characteristic g M, Differentiable ℂ fun z => thetaFunction M τ z c

def ThetaImmersion : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ (b : Characteristic g M) (z : Fin g → ℂ),
      thetaFunction M τ z b ≠ 0 → ∃ I : Fin g → Characteristic g M,
        (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => thetaFunction M τ z (I j) / thetaFunction M τ z b) z
                (Pi.single k 1)).det ≠ 0

def ThetaChartPoints : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ →
          ∀ (b : Characteristic g M) (φ : chartRing hM ρ b →+* ℂ),
            (∀ a : L, φ (algebraMap L (chartRing hM ρ b) a) = i a) →
            (∀ k : chartRing hM ρ b, IsAlgebraic L (k : thetaFunctionField hM ρ) →
              ∀ᵐ z, thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ (((k : thetaFunctionField hM ρ)) : F) z = φ k) →
            ∃ z : Fin g → ℂ, thetaFunction M τ z b ≠ 0 ∧ ∀ c,
              φ ⟨thetaRatio hM ρ c / thetaRatio hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                thetaFunction M τ z c / thetaFunction M τ z b

def ChartRegularOfHolomorphic : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ →
          ∀ (b : Characteristic g M) (r : thetaFunctionField hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ H {z | thetaFunction M τ z b ≠ 0} ∧
              ∀ᵐ z, thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ (((r : thetaFunctionField hM ρ)) : F) z = H z) → r ∈ chartRing hM ρ b

def RealizeWedge : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F), IsThetaCone L i τ M F ρ →
      ∀ (m : TopFormModel L (thetaFunctionField hM ρ) g) (r : Fin g → thetaFunctionField hM ρ),
        ∃ J : thetaFunctionField hM ρ,
          exteriorPower.ιMulti _ g (fun j => KaehlerDifferential.D L _ (r j)) =
            J • m.formIn L (thetaFunctionField hM ρ) ∧
          ∀ᵐ z, thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ (((J : thetaFunctionField hM ρ)) : F) z * formDensity hM m i τ (Equiv.refl _) (fun _ => 1) z =
            (Matrix.of fun j k : Fin g => fderiv ℂ (thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : thetaFunctionField hM ρ)) : F)) z (Pi.single k 1)).det

def DensityConstantAtOrigin : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ m : TopFormModel L (thetaFunctionField hM ρ) g, m.Regular →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ᵐ z, formDensity hM m i τ (Equiv.refl _) (fun _ => 1) z = c

def ChartJacobians : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ m : TopFormModel L (thetaFunctionField hM ρ) g, m.Regular →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ (b : Characteristic g M) (I : Fin g → Characteristic g M),
            ∃ J ∈ chartRing hM ρ b, chartWedge hM ρ b I = J • m.formIn L (thetaFunctionField hM ρ) ∧
              ∀ᵐ z, c * thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ (((J : thetaFunctionField hM ρ)) : F) z = (Matrix.of fun j k : Fin g => fderiv ℂ (fun z => thetaFunction M τ z (I j) / thetaFunction M τ z b) z
                (Pi.single k 1)).det

def ChartJacobiansOf : Prop :=
  ThetaHolomorphic → RealizeWedge → DensityConstantAtOrigin → ChartRegularOfHolomorphic →
    ChartJacobians

def ChartJacobianUnit : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ m : TopFormModel L (thetaFunctionField hM ρ) g, m.Regular →
          ∀ b : Characteristic g M, ∃ (n : ℕ) (a J : Fin n → thetaFunctionField hM ρ)
            (I : Fin n → Fin g → Characteristic g M),
            (∀ k, a k ∈ chartRing hM ρ b ∧ J k ∈ chartRing hM ρ b ∧
              chartWedge hM ρ b (I k) = J k • m.formIn L (thetaFunctionField hM ρ)) ∧
            ∑ k, a k * J k = 1

def ChartJacobianUnitOf : Prop :=
  ThetaHolomorphic → ThetaImmersion → ThetaChartPoints → ChartJacobians → ChartJacobianUnit

def ChartSpanOfUnit : Prop := ChartJacobianUnit → ChartSpan

theorem chartSpan_of_holomorphic (hHol : ThetaHolomorphic) (hImm : ThetaImmersion)
    (hPts : ThetaChartPoints) (hReg : ChartRegularOfHolomorphic) (hRW : RealizeWedge)
    (hDens : DensityConstantAtOrigin) (hJac : ChartJacobiansOf) (hUnit : ChartJacobianUnitOf)
    (hSpan : ChartSpanOfUnit) : ChartSpan :=
  hSpan (hUnit hHol hImm hPts (hJac hHol hRW hDens hReg))

def ThetaAnalytic : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ c : Characteristic g M, AnalyticOnNhd ℂ (fun z => thetaFunction M τ z c) Set.univ

def AnalyticZeroSetNull : Prop :=
  ∀ (g : ℕ) (f : (Fin g → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ → (∃ z, f z ≠ 0) →
    volume {z | f z = 0} = 0

def ThetaDenominatorsAe : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (Q : MvPolynomial (Characteristic g M) L),
      Q ∉ thetaRelations L i τ M →
        ∀ᵐ z, MvPolynomial.eval₂ i (fun c => thetaFunction M τ z c) Q ≠ 0

def ThetaDenominatorsAeOf : Prop := ThetaAnalytic → AnalyticZeroSetNull → ThetaDenominatorsAe

def RealizeWedgeOf : Prop := ThetaAnalytic → ThetaDenominatorsAe → RealizeWedge

def ThetaImageClosed : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ p : Characteristic g M → ℂ, p ≠ 0 →
      (∀ P ∈ thetaRelations ℂ (RingHom.id ℂ) τ M, MvPolynomial.eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * thetaFunction M τ z c

def RealizeIndependent : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ →
      ∀ (n : ℕ) (r : Fin n → thetaFunctionField hM ρ) (c : Fin n → ℂ), c ≠ 0 →
        (∀ᵐ z, ∑ j, c j * thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ (((r j : thetaFunctionField hM ρ)) : F) z = 0) →
          ∃ e : Fin n → thetaFunctionField hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
            ∑ j, e j * r j = 0

def ThetaChartPointsOf : Prop :=
  ThetaFunctionNonzero → ThetaAnalytic → ThetaDenominatorsAe → ThetaImageClosed →
    RealizeIndependent → ThetaChartPoints

def ChartLocalRegular : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ →
          ∀ (b : Characteristic g M) (φ : chartRing hM ρ b →+* ℂ) (z₀ : Fin g → ℂ),
            (∀ a : L, φ (algebraMap L (chartRing hM ρ b) a) = i a) →
            (∀ k : chartRing hM ρ b, IsAlgebraic L (k : thetaFunctionField hM ρ) →
              ∀ᵐ z, thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ (((k : thetaFunctionField hM ρ)) : F) z = φ k) →
            thetaFunction M τ z₀ b ≠ 0 →
            (∀ c, φ ⟨thetaRatio hM ρ c / thetaRatio hM ρ b,
                Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
                thetaFunction M τ z₀ c / thetaFunction M τ z₀ b) →
            ∀ r : thetaFunctionField hM ρ, (∃ (H : (Fin g → ℂ) → ℂ) (U : Set (Fin g → ℂ)),
              IsOpen U ∧ z₀ ∈ U ∧ AnalyticOnNhd ℂ H U ∧
                ∀ᵐ z ∂(volume.restrict U), thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ (((r : thetaFunctionField hM ρ)) : F) z = H z) →
            ∃ s t : chartRing hM ρ b, φ t ≠ 0 ∧ r * t = s

def ChartRegularOfAnalytic : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ →
          ∀ (b : Characteristic g M) (r : thetaFunctionField hM ρ),
            (∃ H : (Fin g → ℂ) → ℂ, AnalyticOnNhd ℂ H {z | thetaFunction M τ z b ≠ 0} ∧
              ∀ᵐ z, thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ (((r : thetaFunctionField hM ρ)) : F) z = H z) → r ∈ chartRing hM ρ b

def ChartRegularOfAnalyticOf : Prop :=
  ThetaAnalytic → AnalyticZeroSetNull → ThetaDenominatorsAe → ThetaChartPoints →
    ChartLocalRegular → ChartRegularOfAnalytic

def ChartJacobiansOfAnalytic : Prop :=
  ThetaAnalytic → ThetaDenominatorsAe → RealizeWedge → DensityConstantAtOrigin →
    ChartRegularOfAnalytic → ChartJacobians

def ChartJacobianUnitOfAnalytic : Prop :=
  ThetaAnalytic → ThetaDenominatorsAe → ThetaImmersion → ThetaChartPoints → ChartJacobians →
    ChartJacobianUnit

theorem chartSpan_of_analytic (hNz : ThetaFunctionNonzero) (hAn : ThetaAnalytic) (hNull : AnalyticZeroSetNull)
    (hImm : ThetaImmersion) (hClosed : ThetaImageClosed) (hInd : RealizeIndependent)
    (hLoc : ChartLocalRegular) (hDens : DensityConstantAtOrigin)
    (hDenOf : ThetaDenominatorsAeOf) (hBrauerInductionImplication : RealizeWedgeOf) (hPtsOf : ThetaChartPointsOf)
    (hRegOf : ChartRegularOfAnalyticOf) (hJac : ChartJacobiansOfAnalytic)
    (hUnit : ChartJacobianUnitOfAnalytic) (hSpan : ChartSpanOfUnit) : ChartSpan := by
  have hDen := hDenOf hAn hNull
  have hPts := hPtsOf hNz hAn hDen hClosed hInd
  exact hSpan (hUnit hAn hDen hImm hPts (hJac hAn hDen (hBrauerInductionImplication hAn hDen) hDens (hRegOf hAn hNull hDen hPts hLoc)))

end AbcNumberFields.ThetaHeights
