module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NormalizedForm
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Fourier

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

abbrev ThetaJetVariable (g M : ℕ) : Type :=
  (Characteristic g M ⊕ Characteristic g M) ⊕ (Characteristic g M × Fin g)

def thetaFunctionDeriv (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Characteristic g M) (j : Fin g) : ℂ :=
  fderiv ℂ (fun w => thetaFunction M τ w c) z (Pi.single j 1) / (2 * Real.pi * Complex.I)

def thetaJetValue (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    ThetaJetVariable g M → ℂ :=
  Sum.elim (biconeValue M τ z) fun p => thetaFunctionDeriv M τ z p.1 p.2

def twistedThetaJetValue (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ) (z : Fin g → ℂ) :
    ThetaJetVariable g M → ℂ :=
  Sum.elim (twistedBiconeValue M τ σ ε z) fun p => ε p.1 * thetaFunctionDeriv M τ z (σ p.1) p.2

def ThetaJetTwist (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (levelRootOfUnity M 1) = levelRootOfUnity M k →
    ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
    ∀ Q : MvPolynomial (ThetaJetVariable g M) ℂ,
      (∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z, eval (thetaJetValue M τ z) Q = 0) →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ' → ∀ z : Fin g → ℂ,
        eval (twistedThetaJetValue M τ' σ (twistScalar M k) z) (Q.map (φ : ℂ →+* ℂ)) = 0

def CanonicalIdentityTwistOf : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), ThetaJetTwist g M hM → CanonicalIdentityTwist g M hM

def jetVariableCharacteristic : ThetaJetVariable g M → Characteristic g M :=
  Sum.elim (Sum.elim id id) Prod.fst

def jetVariableInZ : ThetaJetVariable g M → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun _ => true) fun _ => true

abbrev JetSlot (m : ThetaJetVariable g M →₀ ℕ) : Type :=
  Σ x : ThetaJetVariable g M, Fin (m x)

def jetSlotShift {m : ThetaJetVariable g M →₀ ℕ} (n : JetSlot m → Fin g → ℤ) (s : JetSlot m) :
    Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((jetVariableCharacteristic s.1).1 j : ℕ) : ℚ) / M

def jetSlotTauFrequency {m : ThetaJetVariable g M →₀ ℕ} (n : JetSlot m → Fin g → ℤ) :
    Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => jetSlotShift n s j * jetSlotShift n s k

def jetSlotZFrequency {m : ThetaJetVariable g M →₀ ℕ} (n : JetSlot m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if jetVariableInZ s.1 then jetSlotShift n s else 0

def jetSlotWeight {m : ThetaJetVariable g M →₀ ℕ} (n : JetSlot m → Fin g → ℤ) : ℚ :=
  ∏ s, Sum.elim (fun _ => (1 : ℚ)) (fun p : Characteristic g M × Fin g => jetSlotShift n s p.2) s.1

def jetSlotPhase {m : ThetaJetVariable g M →₀ ℕ} (n : JetSlot m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, jetSlotShift n s j * (((jetVariableCharacteristic s.1).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def jetMonomialFourierCoeff (m : ThetaJetVariable g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : JetSlot m → Fin g → ℤ // jetSlotTauFrequency n = A ∧ jetSlotZFrequency n = v},
    (jetSlotWeight n.1 : ℂ) * jetSlotPhase n.1

def jetFourierCoeff (Q : MvPolynomial (ThetaJetVariable g M) ℂ) (A : Matrix (Fin g) (Fin g) ℚ)
    (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ Q.support, Q.coeff m * jetMonomialFourierCoeff m A v

def JetFourierExpansion (g M : ℕ) : Prop :=
  0 < M → ∀ (Q : MvPolynomial (ThetaJetVariable g M) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), Siegel τ →
    Summable (fun Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖jetFourierCoeff Q Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z‖) ∧
      HasSum (fun Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          jetFourierCoeff Q Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z)
        (eval (thetaJetValue M τ z) Q)

def JetFourierLattice (g M : ℕ) : Prop :=
  0 < M → ∀ (m : ThetaJetVariable g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
    jetMonomialFourierCoeff m A v ∈ levelCyclotomicField M ∧
      (jetMonomialFourierCoeff m A v ≠ 0 → A.IsSymm ∧
        (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧ ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def JetTwistedFourierExpansion (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (levelRootOfUnity M 1) = levelRootOfUnity M k →
    ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
    ∀ (Q : MvPolynomial (ThetaJetVariable g M) ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ), Siegel τ' →
      HasSum (fun Av : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          φ (jetFourierCoeff Q Av.1 Av.2) * biconeExponential Av.1 Av.2 τ' z)
        (eval (twistedThetaJetValue M τ' σ (twistScalar M k) z) (Q.map (φ : ℂ →+* ℂ)))

def ThetaJetTwistOf : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), JetFourierExpansion g M → JetFourierLattice g M →
    FourierUniquenessSiegel g → JetTwistedFourierExpansion g M hM → ThetaJetTwist g M hM

end AbcNumberFields.ThetaHeights
