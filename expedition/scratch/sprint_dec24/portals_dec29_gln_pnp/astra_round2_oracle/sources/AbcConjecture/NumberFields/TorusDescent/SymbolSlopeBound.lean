module
public import AbcConjecture.NumberFields.TorusDescent.Saturation
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Places

@[expose] public section

noncomputable section
namespace AbcNumberFields.TorusTowers
open Polynomial NumberField AbcNumberFields.SharpDiscriminant.StateDescentLemmas

def slope {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) (u : Fin d → ℚ) : F :=
  let μ := rootMultiplicity x₀ ((ofCoeff (charCoeff d x₀)).map (algebraMap ℚ F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀ (derivative (hasseDeriv μ (ofCoeff (charCoeff d x₀))))

def IsArc {d : ℕ} (t u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ rootSymbols γ, PowerSeries.coeff 0 f = 0 → f = 0

def logSlope {d : ℕ} (t u : Fin d → ℚ) (f : MvPolynomial (Fin d) ℚ) : ℚ :=
  (∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.eval t f

def ArcRoots : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] [IsAlgClosed L] (d : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d →
  IsArc (charCoeff d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    ofCoeff (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (slope x₀ u)

def SlopeBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → ℚ)
  (γ : Fin d → PowerSeries ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → IsArc (charCoeff d x₀) u γ →
  (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := rootSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (logSlope (charCoeff d x₀) u f : F) ≤ 1) →
    w (slope x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (slope x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (charCoeff d x₀) f ≠ 0 →
        padicNorm q (logSlope (charCoeff d x₀) u f - ρ * padicValRat q (MvPolynomial.eval (charCoeff d x₀) f)) < 1) →
        w x₀ = 1 → w (slope x₀ u) < 1

def SlopeMinor : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ) (x₀ : F)
  (σ : Fin d ≃ (F →ₐ[ℚ] L)) (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → LinearIndependent ℚ v.row →
  (∀ b, ∃ γ, IsArc (charCoeff d x₀) (v b) γ) →
    ∃ A : Fin s → Fin d, (Matrix.of fun b a => σ (A a) (slope x₀ (v b))).det ≠ 0

def LatticeRows : Prop := ∀ (ι : Type) (s q : ℕ) (x : ι → ℚ) (V : Matrix (Fin (s + 1)) ι ℚ)
  (C : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ), q.Prime → (∀ a, InLattice q x ((C * V) a)) →
    ∃ (C' : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ) (a₀ : Fin (s + 1)), C'.det = C.det ∧ InLattice q x ((C' * V) a₀) ∧
      ∀ a ≠ a₀, ∀ l, 0 ≤ padicValRat q ((C' * V) a l / x l)

def SlopeGain : Prop := ∀ (F ι : Type) [Field F] [NumberField F] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) ℚ)
  (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → LinearIndependent ℚ v.row →
  (∀ c : Fin s → ℚ, ∃ γ, IsArc (charCoeff d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ rootSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.eval (charCoeff d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : ℚ) ^ e * MvPolynomial.eval (charCoeff d x₀) f ∧
      ∀ b, V b l / x l = logSlope (charCoeff d x₀) (v b) f) →
  LatticeGain x V (s * (AbcVojtaHyperbolicity.ht x₀ - AbcVojtaHyperbolicity.normalizedLogRadical x₀ - Real.log |(discr F : ℝ)| / d) - symbolSize d)

def ArcRootsOf : Prop := SymbolSizes → SymbolsSplit → ArcRoots
def SlopeBoundsOf : Prop := SymbolSizes → ArcRoots → RootDerivative → RootDerivativeTame → SlopeBounds
def SlopeMinorOf : Prop := ArcRoots → SlopeMinor
def SlopeGainOf : Prop := SlopeBounds → SlopeMinor → LatticeRows → SlopeGain
def SymbolsOf : Prop := SymbolSizes → SlopeGain → Symbols

theorem symbols_of (h₀ : SeriesRoot) (h₁ : SymbolSizes) (h₂ : CriticalBound) (h₃ : CompanionRoots) (h₄ : SymbolsSplitOf)
    (h₅ : RootDerivativeOf) (h₆ : ArcRootsOf) (h₇ : SlopeBoundsOf) (h₈ : SlopeMinorOf) (h₉ : LatticeRows)
    (h₁₀ : SlopeGainOf) (h₁₁ : SymbolsOf) : Symbols :=
  have split := h₄ h₀ h₃
  have roots := h₅ h₃ split h₂
  have arcs := h₆ h₁ split
  h₁₁ h₁ (h₁₀ (h₇ h₁ arcs roots.1 roots.2) (h₈ arcs) h₉)

end AbcNumberFields.TorusTowers
