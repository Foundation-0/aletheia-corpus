module
public import AbcConjecture.NumberFields.HallLangStark.Statements.Quartic

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark

open AbcVojtaHyperbolicity AbcNumberFields.UniformBound IsDedekindDomain NumberField Real Module Height

def BraidAffine : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ) (C : ℝ), G.IsHomogeneous e ∧
    ¬ (∑ i, MvPolynomial.X i) ∣ G ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ t : Fin 4 → F, Function.Injective t → MvPolynomial.aeval t G ≠ 0 →
        logHeight (pathProduct t) ≤ collisions (fivePoints t) + ε * crossRatioSum (fivePoints t) +
          log |(discr F : ℝ)| + C

def BraidAffineOf : Prop := Braid → BraidAffine

def SymmetricNorm : Prop :=
  ∀ (G : MvPolynomial (Fin 4) ℤ) (e : ℕ), G.IsHomogeneous e → ¬ (∑ i, MvPolynomial.X i) ∣ G →
    ∃ G' : MvPolynomial (Fin 3) ℤ, G' ≠ 0 ∧ G'.IsWeightedHomogeneous ![2, 3, 4] (24 * e) ∧
      ∀ (K : Type) [Field K] (a x y : K) (t : Fin 4 → K), IsRootTuple a x y t →
        MvPolynomial.aeval ![x, y, a] G' ≠ 0 → MvPolynomial.aeval t G ≠ 0

def FivePointSizes : Prop :=
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (a b x y : ℤ) (t : Fin 4 → F),
    4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → y ^ 2 = x ^ 3 + a * x + b → IsRootTuple (a : F) x y t →
      Function.Injective t ∧
      collisions (fivePoints t) ≤ (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
        (_ : v.valuation F (((2 * (4 * a ^ 3 + 27 * b ^ 2)).natAbs : ℕ) : F) < 1),
          log (Ideal.absNorm v.asIdeal)) ∧
      crossRatioSum (fivePoints t) ≤
        C * finrank ℚ F * log (max (max |(x : ℝ)| 2) (max |(a : ℝ)| |(b : ℝ)|))

def FivePointSizesOf : Prop := QuarticIdentities → FivePointSizes

end AbcNumberFields.LangStark
