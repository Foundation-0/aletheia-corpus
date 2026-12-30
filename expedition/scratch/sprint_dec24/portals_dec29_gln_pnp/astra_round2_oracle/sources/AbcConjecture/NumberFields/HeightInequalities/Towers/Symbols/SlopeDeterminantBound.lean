module
public import AbcConjecture.NumberFields.TorusDescent.SymbolSlopeBound

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Symbols
open Polynomial NumberField IsDedekindDomain AbcNumberFields.TorusTowers AbcNumberFields.SharpDiscriminant.Core AbcNumberFields.SharpDiscriminant.StateDescentLemmas

def slopeMatrix {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ} (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) : Matrix (Fin s) (Fin s) L :=
  Matrix.of fun a a' => ψ a' (slope x₀ (u a))

def ramLoss {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ) (x₀ : F) : ℝ := by
  classical exact if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1 then 1 - 1 / (ord P (q : F) : ℝ) else 1

def SlopeLinear : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (x₀ : F) (c : ℚ) (u u' : Fin d → ℚ),
  slope x₀ (c • u + u') = (c : F) * slope x₀ u + slope x₀ u'

def MinorMul : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ) (x₀ : F)
  (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ),
  (slopeMatrix x₀ ψ (C * v)).det = (C.det : L) * (slopeMatrix x₀ ψ v).det

def DetOrder : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (q s : ℕ)
  (N : Matrix (Fin s) (Fin s) L) (β : Fin s → ℝ) (ℓ : Fin s → Fin s → ℝ), Over w q → (∀ a a', 0 ≤ ℓ a a') →
  (∀ a a', N a a' ≠ 0 → β a' - ℓ a a' ≤ normalisedOrderAt w q (N a a')) → N.det ≠ 0 →
    ∑ a', β a' - ∑ a, ∑ a', ℓ a a' ≤ normalisedOrderAt w q N.det

def DetArch : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

def PlaceSlope : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] (ψ : F →ₐ[ℚ] L)
  (w : HeightOneSpectrum (𝓞 L)) (q d : ℕ) (x₀ : F) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ),
  Module.finrank ℚ F = d → Over w q → x₀ ≠ 0 → x₀ ≠ 1 → IsArc (charCoeff d x₀) u γ → slope x₀ u ≠ 0 →
  let 𝒮 := rootSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, padicNorm q (logSlope (charCoeff d x₀) u f) ≤ 1) →
    cuspWeight (normalisedOrderAt w q) (ψ x₀) - d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d)) ≤
      normalisedOrderAt w q (ψ (slope x₀ u)) ∧
    (d < q → cuspWeight (normalisedOrderAt w q) (ψ x₀) ≤ normalisedOrderAt w q (ψ (slope x₀ u))) ∧
    (d < q → ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (charCoeff d x₀) f ≠ 0 →
      padicNorm q (logSlope (charCoeff d x₀) u f - ρ * padicValRat q (MvPolynomial.eval (charCoeff d x₀) f)) < 1) →
      w.valuation L (ψ x₀) = 1 → ∀ P : HeightOneSpectrum (𝓞 F), (∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) →
        1 / (ord P (q : F) : ℝ) ≤ normalisedOrderAt w q (ψ (slope x₀ u)))

def GainData {F ι : Type} [Field F] [NumberField F] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ)
    (V : Matrix (Fin s) ι ℚ) : Prop :=
  Module.finrank ℚ F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent ℚ v.row ∧
  (∀ c : Fin s → ℚ, ∃ γ, IsArc (charCoeff d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ rootSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.eval (charCoeff d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : ℚ) ^ e * MvPolynomial.eval (charCoeff d x₀) f ∧
      ∀ b, V b l / x l = logSlope (charCoeff d x₀) (v b) f

def LocalGain : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (P : Fin s → HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  GainData d s e x₀ v x V → Over w q → d < q → (∀ a' y, (P a').valuation F y < 1 ↔ w.valuation L (ψ a' y) < 1) →
  (slopeMatrix x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, InLattice q x ((C * V) a)) →
    ∑ a', (cuspWeight (normalisedOrderAt w q) (ψ a' x₀) - ramLoss (P a') q x₀) ≤ normalisedOrderAt w q (slopeMatrix x₀ ψ (C * v)).det

def LocalCoarseOrderBound : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  GainData d s e x₀ v x V → Over w q → (slopeMatrix x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, InLattice q x ((C * V) a)) →
    ∑ a', cuspWeight (normalisedOrderAt w q) (ψ a' x₀) - s * (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) ≤
      normalisedOrderAt w q (slopeMatrix x₀ ψ (C * v)).det

def ArchGain : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L)) (τ : L →+* ℂ)
  (C : Matrix (Fin s) (Fin s) ℚ), GainData d s e x₀ v x V → (slopeMatrix x₀ ψ v).det ≠ 0 → C.det ≠ 0 →
  (∀ a l, |(C * V) a l / x l| ≤ 1) →
    ∑ a', cuspWeight (fun y => -Real.log ‖τ y‖) (ψ a' x₀) -
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      -Real.log ‖τ (slopeMatrix x₀ ψ (C * v)).det‖

def CuspAvg : Prop := ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F]
  (σ : F →ₐ[ℚ] L) (w : Nat.Primes → HeightOneSpectrum (𝓞 L)) (τ : L →+* ℂ) (x : F) (S : Finset Nat.Primes),
  (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → x ≠ 1 →
  (∀ q ∉ S, ∀ g : L ≃ₐ[ℚ] L, (w q).valuation L (g (σ x)) = 1 ∧ (w q).valuation L (1 - g (σ x)) = 1) →
    AbcVojtaHyperbolicity.ht x - Real.log 2 ≤
      ((∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, cuspWeight (normalisedOrderAt (w q) q) (g (σ x)) * Real.log (q : ℕ)) +
        ∑ᶠ g : L ≃ₐ[ℚ] L, cuspWeight (fun y => -Real.log ‖τ y‖) (g (σ x))) / Nat.card (L ≃ₐ[ℚ] L)

def GaloisFrame : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L), Nonempty (Fin d ≃ (F →ₐ[ℚ] L))

def SlopeGainFrom : Prop := GaloisFrame → SlopeMinor → MinorMul → LocalGain → LocalCoarseOrderBound → ArchGain → CuspAvg →
  AvgProduct → PrimeCount → AvgRamification → SlopeGain

def LocalGainOf : Prop := LatticeRows → SlopeLinear → MinorMul → PlaceSlope → DetOrder → LocalGain
def LocalCoarseOrderBoundOf : Prop := SlopeLinear → MinorMul → PlaceSlope → DetOrder → LocalCoarseOrderBound
def ArchGainOf : Prop := MinorMul → SlopeBounds → DetArch → ArchGain
def PlaceSlopeOf : Prop := SlopeBounds → PlaceSlope
def CuspAvgOf : Prop := AvgProduct → PrimeCount → AvgHeight → CuspAvg
def MinorMulOf : Prop := SlopeLinear → MinorMul

structure GainStages : Prop where
  linear : SlopeLinear
  mul : MinorMulOf
  order : DetOrder
  arch : DetArch
  place : PlaceSlopeOf
  tame : LocalGainOf
  coarseOrderBound : LocalCoarseOrderBoundOf
  infinity : ArchGainOf
  avg : CuspAvgOf
  frame : GaloisFrame
  gain : SlopeGainFrom

theorem slopeGainOf (s : GainStages) (hP : AvgProduct) (hC : PrimeCount) (hH : AvgHeight) (hR : AvgRamification) :
    SlopeGainOf := fun hB hM hL =>
  have mul := s.mul s.linear
  have place := s.place hB
  s.gain s.frame hM mul (s.tame hL s.linear mul place s.order) (s.coarseOrderBound s.linear mul place s.order) (s.infinity mul hB s.arch)
    (s.avg hP hC hH) hP hC hR

end AbcNumberFields.Extra.Towers.Symbols
