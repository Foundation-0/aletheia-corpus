import AbcConjecture.NumberFields.Foundations.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField IsDedekindDomain Module

def logRootDisc (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def threshold (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + logRootDisc F)

def PolylogAt (ε : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    AbcVojtaHyperbolicity.ht x ≤ (1 + ε) * AbcVojtaHyperbolicity.normalizedLogRadical x + threshold B F

def PolylogWith (B : ℕ → ℕ) : Prop := ∀ n : ℕ, PolylogAt (1 / (n + 1)) (B n)

def AllDegreesWith (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, AbcVojtaHyperbolicity.HeightBoundAtDegree d (1 / (n + 1)) (A n)

def AllDegrees : Prop := ∀ ε > 0, ∃ A : ℝ, ∀ d : ℕ, AbcVojtaHyperbolicity.HeightBoundAtDegree d ε A

def AllDegreesEff : Prop := ∃ A : ℕ → ℕ, Computable A ∧ AllDegreesWith A

def formRadical {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def FormPolylogAt (q : ℕ) (δ : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ), G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → B * H + threshold B F ≤ AbcVojtaHyperbolicity.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * AbcVojtaHyperbolicity.ht ((a : F) / b) ≤ formRadical q G a b

def FormPolylogWith (B : ℕ → ℕ → ℕ) : Prop := ∀ q n : ℕ, 3 ≤ q → FormPolylogAt q (1 / (n + 1)) (B q n)

def PolylogOfForm : Prop := ∀ n B : ℕ, FormPolylogAt 3 (1 / ((n + 1 : ℕ) + 1)) B → PolylogAt (1 / (n + 1)) B

def ThresholdLe : Prop := ∀ (B : ℕ) (F : Type) [Field F] [NumberField F],
  threshold B F ≤ (9 * B * B.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|)

def ThresholdLaws : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ logRootDisc F ∧
  (∀ B B' : ℕ, B ≤ B' → threshold B F ≤ threshold B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ threshold B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDisc F) ≤ threshold B F) ∧
  ∀ B c : ℕ, c * threshold B F ≤ threshold (c * B) F

theorem allDegreesWith_of (h : ThresholdLe) {B : ℕ → ℕ} (hB : PolylogWith B) :
    AllDegreesWith fun n => 9 * B n * (B n).factorial := by
  intro n d F _ _ _ x h0 h1
  have h2 := hB n F x h0 h1
  have h3 := h (B n) F
  linarith

end AbcNumberFields.DegreeFree
