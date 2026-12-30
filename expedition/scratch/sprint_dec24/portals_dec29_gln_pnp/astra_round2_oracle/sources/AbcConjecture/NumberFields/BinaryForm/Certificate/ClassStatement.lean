module
public import AbcConjecture.NumberFields.BinaryForm.Certificate.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.Cert
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

def ClassDeriv : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : O K (constDepth 2 (m + 1))) (I : Mon (constDepth 2 (m + 1))),
    P ∈ formClass p K m θ r l T s → 2 * (m + 1) * deg p 1 I ≤ T → D p K I P ∈ formClass p K m θ r l T (s + 1)

def ClassIsobaric : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : O K (constDepth 2 (m + 1))), P ∈ formClass p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : O K (constDepth 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ formClass p K m θ r l T s ∧ P₁ ∈ dEq p _ K 1 γ

def CertificateOfClassNonzero : Prop :=
  ∀ q s m l κ : ℕ, ClassNonzero q s m l → ElimBound m (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    RootCertificate q (s + 1) l m κ

end AbcNumberFields.BinaryForm.Cert
