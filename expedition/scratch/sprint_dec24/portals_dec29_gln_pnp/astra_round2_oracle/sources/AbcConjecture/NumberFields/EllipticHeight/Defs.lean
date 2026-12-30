module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.EllipticHeight

open NumberField IsDedekindDomain Real Module

open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def ordAt (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ := -WithZero.log (v.valuation F x)

def logNorm (v : HeightOneSpectrum (𝓞 F)) : ℝ := log (Ideal.absNorm v.asIdeal)

def weightedTerm (a b c : ℝ) (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℝ :=
  max 0 ((if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then 1 else 0)
    - a * max 0 (ordAt v x : ℝ) - b * max 0 (ordAt v (x - 1) : ℝ) - c * max 0 (-(ordAt v x) : ℝ))

def weightedCount (a b c : ℝ) (x : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), weightedTerm a b c v x * logNorm v) / finrank ℚ F

def IntegralAt (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  v.valuation F W.a₁ ≤ 1 ∧ v.valuation F W.a₂ ≤ 1 ∧ v.valuation F W.a₃ ≤ 1 ∧
    v.valuation F W.a₄ ≤ 1 ∧ v.valuation F W.a₆ ≤ 1

def GoodAt (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, IntegralAt v (C • W) ∧ v.valuation F (C • W).Δ = 1

def MultAt (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange F, IntegralAt v (C • W) ∧
    v.valuation F (C • W).c₄ = 1 ∧ v.valuation F (C • W).Δ < 1

def condExp (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  if GoodAt v W then 0 else if MultAt v W then 1 else 2

def badCount (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (if GoodAt v W then 0 else 1) * logNorm v) / finrank ℚ F

def condCount (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (condExp v W : ℝ) * logNorm v) / finrank ℚ F

def minDiscExp (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) : ℕ :=
  sInf {n : ℕ | ∃ C : WeierstrassCurve.VariableChange F, IntegralAt v (C • W) ∧
    ordAt v (C • W).Δ = n}

def minDiscCount (W : WeierstrassCurve F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (minDiscExp v W : ℝ) * logNorm v) / finrank ℚ F

end AbcNumberFields.EllipticHeight
