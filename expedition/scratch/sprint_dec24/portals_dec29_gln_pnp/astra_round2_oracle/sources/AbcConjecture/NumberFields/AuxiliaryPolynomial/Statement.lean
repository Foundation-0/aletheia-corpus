import AbcConjecture.NumberFields.AuxiliaryPolynomial.Count
import AbcConjecture.NumberFields.Elimination.Bounds
import AbcConjecture.Foundations.WittJets.WittPolynomials.AuxiliaryOrder.GenericPoints
import AbcConjecture.Preliminaries.WittJets.SiegelLemma
import AbcConjecture.Preliminaries.WittJets.LowerTail
import AbcConjecture.Preliminaries.WittJets.Truncation

namespace AbcNumberFields.Auxiliary
def certificateDepth (l : ℕ) : ℕ := 2 ^ (l - 3)
def auxDegree (l : ℕ) : ℕ := (16 * l + 34) * (certificateDepth l + 1) ^ 2
def certificateDegreeBound (l : ℕ) : ℕ := Elimination.elimBound 2 (certificateDepth l) (auxDegree l)
end AbcNumberFields.Auxiliary

open MvPolynomial
noncomputable section
namespace AbcNumberFields.Auxiliary
open AbcFoundations.WittJets.WittPolynomials

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
def inFrame (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) : O K (constDepth 2 (m + 1)) →ₐ[K] O K (constDepth 2 (m + 1)) :=
  ev K _ (WittJetsTheory.act B' (uni p (constDepth 2 (m + 1)) K))
def chart (e : ℕ) : O K (constDepth 2 (m + 1)) →ₐ[K] O K (constDepth 2 (m + 1)) :=
  ev K _ ![WittVector.teichmuller p ((uni p (constDepth 2 (m + 1)) K 0).coeff 0) *
      WittJetsTheory.wittOneCons p (uni p (constDepth 2 (m + 1)) K 0).coeff ^ e, uni p (constDepth 2 (m + 1)) K 1]
def locus (e : ℕ) : Pt p (Fin 2) (O K (constDepth 3 (m + 1))) :=
  ![uni p (constDepth 3 (m + 1)) K 1 ^ e * uni p (constDepth 3 (m + 1)) K 2, uni p (constDepth 3 (m + 1)) K 0]
def ChartGe (e g : ℕ) (Q : O K (constDepth 2 (m + 1))) : Prop :=
  ∀ a ∈ (chart p K m e Q).support, g + tw p a 0 ≤ (e + 1) * a ⟨(0, 0), Nat.succ_pos m⟩
end Defs

def slopeWeight (p m : ℕ) (a : Mon (constDepth 2 (m + 1))) : ℕ :=
  Finsupp.weight (fun v : Var (constDepth 2 (m + 1)) => v.1.2 * p ^ v.1.2) a

def FrameLaw : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (a : Mon (constDepth 2 (m + 1))), ∀ b ∈ (inFrame p K m B' (monomial a 1)).support,
    tw p b 0 + tw p b 1 = tw p a 0 + tw p a 1 ∧ slopeWeight p m b ≤ slopeWeight p m a

def ChartLaw : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e : ℕ) (a : Mon (constDepth 2 (m + 1))),
  (∀ b ∈ (chart p K m e (monomial a 1)).support, b ⟨(0, 0), Nat.succ_pos m⟩ = tw p a 0 ∧ tw p b 1 = tw p a 1 ∧
    slopeWeight p m b ≤ slopeWeight p m a) ∧ ChartGe p K m 1 0 (monomial a 1)

def ExistsInFrames : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (q D i N : ℕ) (T : ℝ)
  (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K)), 2 ≤ q → 0 < T → 1 ≤ m → 1 ≤ i → Room q m D i N T →
  ∃ P : O K (constDepth 2 (m + 1)), P ≠ 0 ∧ P ∈ dEq p _ K 1 N ∧ ∀ v, inFrame p K m (B' v) P ∈ weightedDegreeGE p _ K (towerIndicator {0}) (D + i) ∧
    ∀ e, 1 ≤ e → ChartGe p K m e ((e - 1) * (D * p ^ m)) (inFrame p K m (B' v) P)

def LocusOrder : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e g : ℕ) (Q : O K (constDepth 2 (m + 1))),
  ¬ p ∣ e → ChartGe p K m e g Q → X (u0 m) ^ g ∣ ev K _ (locus p K m e) Q

def DerivOrder : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (e g : ℕ) (P : O K (constDepth 2 (m + 1))) (I : Mon (constDepth 2 (m + 1))), B' * B = 1 →
  X (u0 m) ^ g ∣ ev K _ (WittJetsTheory.act B' (locus p K m e)) P →
  X (u0 m) ^ g ∣ X (u0 m) ^ ((e + m) * (tw p I 0 + tw p I 1)) * ev K _ (WittJetsTheory.act B' (locus p K m e)) (D p K I P)

def AuxiliaryPolynomial : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m →
  1 ≤ i → Room 3 m D i N T → ∃ P : O K (constDepth 2 (m + 1)), P ≠ 0 ∧ P ∈ dEq p _ K 1 N ∧
    (∀ j : Fin 2, P ∈ weightedDegreeLE p _ K (towerIndicator {j}) (N - D - i)) ∧
    ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ valGe p K m v e ((e - 1) * D)

def ExistsInFramesOf : Prop := WeightedCount → FrameLaw → ChartLaw → ExistsInFrames
def AuxiliaryPolynomialOf : Prop := ExistsInFrames → LocusOrder → DerivOrder → AuxiliaryPolynomial
def CertificateOfElimination : Prop := RoomThree → AuxiliaryPolynomial → Elimination.Elim → CertificateWith 4 certificateDepth certificateDegreeBound

theorem results_of (mean : MeanDegree) (tail : DegreeTail) (pole : PoleMassOf) (count : WeightedCountOf)
    (room : RoomThree) (frame : FrameLaw) (chart : ChartLaw) (ex : ExistsInFramesOf) (locus : LocusOrder)
    (deriv : DerivOrder) (aux : AuxiliaryPolynomialOf) (cert : CertificateOfElimination) :
    AuxiliaryPolynomial ∧ (Elimination.Elim → CertificateWith 4 certificateDepth certificateDegreeBound) :=
  have h := aux (ex (count mean (pole tail)) frame chart) locus deriv
  ⟨h, cert room h⟩

end AbcNumberFields.Auxiliary
