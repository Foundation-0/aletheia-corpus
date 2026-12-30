module
public import AbcConjecture.NumberFields.BinaryForm.Certificate.Defs
public import AbcConjecture.Foundations.WittJets.WittPolynomials.AuxiliaryOrder.LocalOrder

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.Cert
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

def FramePointMap : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (S : Type) [CommRing S] [Algebra K S]
    (φ : O K (constDepth 3 (m + 1)) →ₐ[K] S) (θ : WittVector p K) (e : ℕ),
    Pt.map (φ : O K (constDepth 3 (m + 1)) →+* S) (framePoint p K m θ e) =
      WittJetsTheory.act (lineMatrix θ)
        ![Pt.map (φ : O K (constDepth 3 (m + 1)) →+* S) (uni p (constDepth 3 (m + 1)) K) 1 ^ e *
            Pt.map (φ : O K (constDepth 3 (m + 1)) →+* S) (uni p (constDepth 3 (m + 1)) K) 2,
          Pt.map (φ : O K (constDepth 3 (m + 1)) →+* S) (uni p (constDepth 3 (m + 1)) K) 0]

def LineExponent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K] (m q : ℕ)
    (θ : Fin q → WittVector p K) (μ₁ μ₂ T : ℕ) (Q : O K (constDepth 2 (m + 1))),
    WittJetsTheory.Aux (fun v => lineMatrix (θ v)) m μ₁ μ₂ T (rename (fun v : Var (constDepth 2 (m + 1)) => v.1) Q) →
    ∀ (v : Fin q) (e : ℕ), ¬ p ∣ e → ∀ (I : Mon (constDepth 2 (m + 1))) (a : Mon (constDepth 3 (m + 1))),
      a ∈ (ev K _ (framePoint p K m (θ v) e) (D p K I Q)).support →
      μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * AuxiliaryOrder.wt p I ≤ a (u0 m)

def DegOneWeight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : Mon (constDepth 2 (m + 1))),
    deg p 1 a = (Finsupp.weight (WittJetsTheory.variableWeight p) (a.mapDomain fun v : Var (constDepth 2 (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m

def ClassOfAux : Prop := ∀ q c m l : ℕ, AuxExists 2 q c m l → ClassNonzero q (c + 2) m l

end AbcNumberFields.BinaryForm.Cert
