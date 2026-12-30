module
public import AbcConjecture.NumberFields.BinaryForm.Statement

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BinaryForm
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.UniformInequality

def maxOrder (q t : ℕ) : ℕ := 6 * q * (t + 1)
def lenParam (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def calcSize (s m κ d q t : ℕ) : ℕ := sizeBound d q (maxOrder q t) s (lenParam s q t) m κ
def threshold (cF : ℕ → ℕ → ℕ → ℕ) (s m d q t J₀ Q : ℕ) : ℕ :=
  (3 * aExp q s (lenParam s q t) m + 8 * d + 2 * Q + 1) * cF d q (maxOrder q t) + J₀ + Q + 1

def glueWeight (q r : ℕ) (h o A J : ℝ) (w : Letter r → ℝ) (x : Letter r) : ℝ :=
  if x = Letter.numer ∨ x = Letter.denom then (h + o) / J
  else if x = Letter.beta then (q * h - A + o) / (r * J)
  else if x = Letter.core then (A + o) / J else w x

def scaleOf (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * leadPow q m + 9 * d * q) * h

def GapLead : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : Letter (maxOrder q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * aExp q s (lenParam s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤ (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ stageSize d q (maxOrder q t) s (lenParam s q t) m κ (glueWeight q (maxOrder q t) h o A (scaleOf d q m h) w) 0 ∧
    stageSize d q (maxOrder q t) s (lenParam s q t) m κ (glueWeight q (maxOrder q t) h o A (scaleOf d q m h) w) 0 +
        1 / (calcSize s m κ d q t : ℝ) ≤
      leadExp s (lenParam s q t) m *
        (d * (leadPow q m * (h - o) + (1 - 2 / (maxOrder q t : ℝ)) * A - N - o) / scaleOf d q m h)

def SizeGapAtPositiveStage : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : Letter (maxOrder q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o → 8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ stageSize d q (maxOrder q t) s (lenParam s q t) m κ (glueWeight q (maxOrder q t) h o A (scaleOf d q m h) w) j ∧
      stageSize d q (maxOrder q t) s (lenParam s q t) m κ (glueWeight q (maxOrder q t) h o A (scaleOf d q m h) w) j +
          1 / (calcSize s m κ d q t : ℝ) ≤
        stageExp d q s (lenParam s q t) m κ j * (d * (h - o) / scaleOf d q m h)

def SizeFacts : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, stageExp d q s (lenParam s q t) m κ j ≤ calcSize s m κ d q t) ∧
    Fintype.card (Letter (maxOrder q t)) ≤ calcSize s m κ d q t ∧ 5 ≤ calcSize s m κ d q t ∧ d + 1 ≤ calcSize s m κ d q t ∧
    m + 1 ≤ calcSize s m κ d q t ∧ q + (maxOrder q t) ^ 4 + leadPow q m + 1 ≤ calcSize s m κ d q t ∧
    2 ≤ maxOrder q t ∧ 5 * s + 2 ≤ lenParam s q t ∧
    10 * d * (2 * leadPow q m + 9 * d * q) ≤ calcSize s m κ d q t

def RelationDegree : Prop :=
  ∀ (R : Type) [CommRing R] (q r K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R), 2 ≤ r → G.IsHomogeneous q →
    ∀ i, (relation R r K' G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K' + 1

def RelationCoeff : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (o : ℝ),
    2 ≤ r → 0 ≤ o → (∀ c, lh (G.coeff c) ≤ o) → r * lp s₀ ≤ o → lp n₀ ≤ o → lp M ≤ o →
    ∀ i c, lh ((relation (𝓞 F) r K' G s₀ n₀ M i).coeff c) ≤ 2 * o

def RelPointMap : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q r m K' : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p K)) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (L : LocalData p K d q),
    (∀ i, L.form i = map (σ i) G) → (∀ i, L.unitConst i = ![(s₀ : WittVector p K), n₀, M]) →
    (fun x : Fin 5 × Fin d => eval₂ ((WittVector.map (C : K →+* O K (depConj d r m))).comp (σ x.2))
        (fun y => uni p (depConj d r m) K (y, x.2)) (relation (𝓞 F) r K' G s₀ n₀ M x.1)) =
      relPoint p K d r m (L.relations r K')

def LocalDataOf : Prop :=
  RootsAt → ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d q : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (JetTheory.Kb p))),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (JetTheory.Kb p))) →
    ∀ (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ Δ₀ : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q →
      G.IsHomogeneous q → Δ = formEval G 0 1 * Δ₀ →
      u * affinePart G + w * Polynomial.derivative (affinePart G) = Polynomial.C Δ₀ →
      ¬ (p : ℤ) ∣ s₀ * n₀ * M * Algebra.norm ℤ Δ →
      ∃ L : LocalData p (JetTheory.Kb p) d q, (∀ i, L.form i = map (σ i) G) ∧
        ∀ i, L.unitConst i = ![(s₀ : WittVector p (JetTheory.Kb p)), n₀, M]

def MonomialEval : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d r m : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (JetTheory.Kb p))) (z : Letter r → 𝓞 F) (e : Fin d → ℕ),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (JetTheory.Kb p))) →
    ¬ (p : ℤ) ∣ Algebra.norm ℤ (z Letter.numer) →
    ev (JetTheory.Kb p) (depConj d r m) (fun x => σ x.2 (z x.1))
      (bar p (depConj d r m) (JetTheory.Kb p) (∏ i, X (Letter.numer, i) ^ e i)) ≠ 0

def Glue : Prop :=
  ∀ cF : ℕ → ℕ → ℕ → ℕ, FieldStage cF → AlgStage → RootsAt → ∀ s m κ d q t J₀ Q : ℕ, 1 ≤ d → 3 ≤ q →
    RootCertificate q s (lenParam s q t) m κ →
    NumberFieldCalculus d (Letter (maxOrder q t)) (Fin 5) (m + 1) (d + 1) (calcSize s m κ d q t) J₀ Q →
    FormAt d q (1 / (t + 1)) (threshold cF s m d q t J₀ Q)

def GlueOf : Prop :=
  GapLead → SizeGapAtPositiveStage → SizeFacts → RelationDegree → RelationCoeff → RelPointMap → LocalDataOf → MonomialEval → Glue

end AbcNumberFields.BinaryForm
