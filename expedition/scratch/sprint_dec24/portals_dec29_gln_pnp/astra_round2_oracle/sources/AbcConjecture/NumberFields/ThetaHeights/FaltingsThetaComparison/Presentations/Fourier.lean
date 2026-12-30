module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

abbrev MonomialSlot (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) : Type :=
  Σ x : Characteristic g M ⊕ Characteristic g M, Fin (m x)

def slotCharacteristic {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ}
    (s : MonomialSlot m) : Characteristic g M :=
  Sum.elim id id s.1

def slotShift {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) (s : MonomialSlot m) : Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((slotCharacteristic s).1 j : ℕ) : ℚ) / M

def slotTauFrequency {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => slotShift n s j * slotShift n s k

def slotZFrequency {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if s.1.isRight then slotShift n s else 0

def slotPhase {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ}
    (n : MonomialSlot m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, slotShift n s j * (((slotCharacteristic s).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def monomialFourierCoeff (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : MonomialSlot m → Fin g → ℤ // slotTauFrequency n = A ∧ slotZFrequency n = v},
    slotPhase n.1

def biconeFourierCoeff (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ P.support, P.coeff m * monomialFourierCoeff m A v

def biconeExponential (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ∑ j, ∑ k, (A j k : ℂ) * τ j k +
    2 * Real.pi * Complex.I * ∑ j, (v j : ℂ) * z j)

def biconeThetaPoint (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    Characteristic g M ⊕ Characteristic g M → ℂ :=
  Sum.elim (thetaConstant M τ) fun c => thetaFunction M τ z c

def constantDegree (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inl c)

def functionDegree (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inr c)

def biconeComponent (d e : ℕ) (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) :
    MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ :=
  ∑ m ∈ P.support.filter (fun m => constantDegree m = d ∧ functionDegree m = e),
    monomial m (P.coeff m)

def BiconeComponentsVanish (g M : ℕ) : Prop :=
  ∀ P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ,
    P ∈ thetaBiconeIdeal g M ↔ ∀ (d e : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      Siegel τ → eval (biconeThetaPoint M τ z) (biconeComponent d e P) = 0

def MonomialFourierFinite (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ),
    Set.Finite {n : MonomialSlot m → Fin g → ℤ | slotTauFrequency n = A}

def MonomialThetaExpansion (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), Siegel τ →
    Summable (fun n : MonomialSlot m → Fin g → ℤ =>
        ‖slotPhase n * biconeExponential (slotTauFrequency n) (slotZFrequency n) τ z‖) ∧
      HasSum (fun n : MonomialSlot m → Fin g → ℤ =>
          slotPhase n * biconeExponential (slotTauFrequency n) (slotZFrequency n) τ z)
        (eval (biconeThetaPoint M τ z) (monomial m 1))

def BiconeFourierExpansion (g M : ℕ) : Prop :=
  0 < M → ∀ (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), Siegel τ →
    Summable (fun Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖biconeFourierCoeff P Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z‖) ∧
      HasSum (fun Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          biconeFourierCoeff P Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z)
        (eval (biconeThetaPoint M τ z) P)

def BiconeFourierExpansionOf : Prop :=
  ∀ g M : ℕ, MonomialFourierFinite g M → MonomialThetaExpansion g M → BiconeFourierExpansion g M

def TorusSeriesUnique : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : (ι → ℤ) → ℂ), Summable (fun n => ‖c n‖) →
    (∀ t : ι → ℝ, HasSum (fun n => c n *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) 0) → c = 0

def FourierUniquenessSiegel (g : ℕ) : Prop :=
  ∀ (D : ℕ) (c : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → ℂ), 0 < D →
    (∀ Av, c Av ≠ 0 → Av.1.IsSymm ∧ (∀ j k, ((D : ℚ) * Av.1 j k).den = 1) ∧
      ∀ j, ((D : ℚ) * Av.2 j).den = 1) →
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), Siegel τ →
      Summable (fun Av => ‖c Av * biconeExponential Av.1 Av.2 τ z‖) ∧
        HasSum (fun Av => c Av * biconeExponential Av.1 Av.2 τ z) 0) →
    c = 0

def FourierUniquenessSiegelOf : Prop :=
  TorusSeriesUnique → ∀ g : ℕ, FourierUniquenessSiegel g

def KernelSpanSubfield : Prop :=
  ∀ (K : Subfield ℂ) (S ι : Type) [Fintype S] (a : ι → S → ℂ), (∀ j s, a j s ∈ K) →
    ∀ p : S → ℂ, (∀ j, ∑ s, p s * a j s = 0) →
      p ∈ Submodule.span ℂ {q : S → ℂ | (∀ s, q s ∈ K) ∧ ∀ j, ∑ s, q s * a j s = 0}

def MonomialFourierLattice (g M : ℕ) : Prop :=
  MonomialFourierFinite g M → 0 < M →
    ∀ (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ), monomialFourierCoeff m A v ∈ levelCyclotomicField M ∧
      (monomialFourierCoeff m A v ≠ 0 → A.IsSymm ∧ (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧
        ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def MonomialFourierTwist (g M : ℕ) (hM : 0 < M) : Prop :=
  MonomialFourierFinite g M →
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (levelRootOfUnity M 1) = levelRootOfUnity M k →
    ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
    ∀ (m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ),
      φ (monomialFourierCoeff m A v) =
        (∏ x ∈ m.support, Sum.elim (twistScalar M k) (twistScalar M k) x ^ m x) *
          monomialFourierCoeff (m.mapDomain (Sum.map σ σ)) A v

def BiconeFourierCoeffTwist (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (levelRootOfUnity M 1) = levelRootOfUnity M k →
    ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
    ∀ (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ)
      (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
      biconeFourierCoeff (biconeTwist σ (twistScalar M k) (P.map (φ : ℂ →+* ℂ))) A v =
        φ (biconeFourierCoeff P A v)

def BiconeFourierCoeffTwistOf : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), MonomialFourierFinite g M → MonomialFourierTwist g M hM →
    BiconeFourierCoeffTwist g M hM

def BiconeTwistComponent (g M : ℕ) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ)
    (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) (d e : ℕ),
    biconeComponent d e (biconeTwist σ ε (P.map (φ : ℂ →+* ℂ))) =
      biconeTwist σ ε ((biconeComponent d e P).map (φ : ℂ →+* ℂ))

def CyclotomicBiconeTwistOf : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), BiconeComponentsVanish g M → MonomialFourierFinite g M →
    BiconeFourierExpansion g M → FourierUniquenessSiegel g → MonomialFourierLattice g M →
    BiconeFourierCoeffTwist g M hM → BiconeTwistComponent g M → CyclotomicBiconeTwist g M hM

def BiconeFourierDescentOf : Prop :=
  ∀ g M : ℕ, BiconeComponentsVanish g M → MonomialFourierFinite g M →
    BiconeFourierExpansion g M → FourierUniquenessSiegel g → MonomialFourierLattice g M →
    KernelSpanSubfield → BiconeFourierDescent g M

end AbcNumberFields.ThetaHeights
