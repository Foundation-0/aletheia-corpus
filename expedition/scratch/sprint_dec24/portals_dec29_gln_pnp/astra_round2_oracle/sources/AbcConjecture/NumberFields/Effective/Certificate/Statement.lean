import AbcConjecture.NumberFields.Effective.Certificate.Defs
import AbcConjecture.Preliminaries.WittJets.MassCount
import AbcConjecture.Preliminaries.WittJets.AuxiliaryPolynomial

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Cert
open AbcFoundations.WittJets.WittPolynomials

def CountBody (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, WittJetsTheory.mass (m := m) x (WittJetsTheory.jetSigmaWeight p) (fun a => WittJetsTheory.Mon.wt (WittJetsTheory.jetTowerWeight p i) a < l * T)
      + ∑ i : Fin n, WittJetsTheory.mass (m := m) x (WittJetsTheory.jetSigmaWeight p) (fun a => (l + c) * T < WittJetsTheory.Mon.wt (WittJetsTheory.jetTowerWeight p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, WittJetsTheory.mass (m := m) x (WittJetsTheory.jetVariableWeight p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < WittJetsTheory.Mon.wt (WittJetsTheory.wy p i0) a))
    < WittJetsTheory.mass (n := n) (m := m) x (WittJetsTheory.jetSigmaWeight p) (fun _ => True)

def CountAt (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' →
    ∀ l : ℕ, CountBody n q (b + 1 + 2 * c') (mB b l) l
def CountOf : Prop := ∀ n q b c' : ℕ, CountAt n q b c'

def AuxBody (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, WittJetsTheory.Aux B' m (l * T) ((l + c) * T) T P

def AuxOf : Prop := ∀ n q c m l : ℕ, CountBody n (q + 1) c m l → AuxBody n q c m l

def AuxiliaryElementAt (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p →
    (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ PolynomialClass p K m r l T s

def AuxiliaryElementOf : Prop := ∀ c m l : ℕ, AuxBody 2 3 c m l → AuxiliaryElementAt (c + 2) m l

def ElimAt (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : O K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ dEq p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ bar p dep K h ∈ DerivativeIdeal₂ p (2 * S) Q

def ElimOf : Prop := ∀ S N₁ : ℕ, ElimAt S N₁ (iteratedEliminationBound S N₁)

def CertificateOfElimination₂ : Prop := ∀ s m l κ : ℕ, AuxiliaryElementAt s m l → ElimAt (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
  UniformInequality.HasCertificateAt (s + 1) l m κ

end AbcNumberFields.E.Cert
