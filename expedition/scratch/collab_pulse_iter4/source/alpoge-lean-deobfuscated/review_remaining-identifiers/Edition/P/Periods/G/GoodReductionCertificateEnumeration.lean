/- Reading edition
Defines local norm and inertia conditions on certificates and specifies a computable
enumeration of projective encodings covering all sufficiently small standard certificates
satisfying them.
-/

import P.Periods.E.EffectiveGoodReductionEnumeration
import P.Periods.T.ThetaCertificateSearchCriteria

namespace PeriodLatticeRealization

open Transcendence.K Matrix AbelianVarietyGalois NumberField IntermediateField

def DominatedAtUnitPlaces (δ u : AlgNumbers) (v : Set AlgNumbers) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p),
  ‖ι δ‖ = 1 → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def FixedByInertia (K : ComplexSubfield) (δ z : AlgNumbers) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p) (γ : absoluteGaloisGroup K),
  ‖ι δ‖ = 1 → ActsByResiduePower ι 1 γ.1 → γ.1 z = z

structure ThetaCertificate.GoodReductionAwayFrom {g k m : ℕ} (c : ThetaCertificate g k m) (K : ComplexSubfield) (δ : AlgNumbers) : Prop where
  separation2 : ∀ a b : LayeredIndex (Fin g) 8, DominatedAtUnitPlaces δ (c.thetaNullValue a) (c.thetaNullValue '' {b' | ∃ t, PiIExponential.up b' = PiIExponential.up b + 2 • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t, PiIExponential.up l = (4 * certificateDenominator g k) • (PiIExponential.up a + k • t) →
    ∀ i j, FixedByInertia K δ (c.value i l / c.value j l)

def ComputableCertificateEnumeration : Prop := ∀ [Primcodable AlgNumbers], fieldOpsComputable →
  ∃ R : ((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ → List VarietyEncoding, Computable R ∧ ∀ α δ n g H,
    (∀ x ∈ R (((α, δ), n), g, H), ∃ k m, ∃ c : ThetaCertificate g k m, c.IsValidCertificate2 ℚ⟮α⟯ n ∧ c.GoodReductionAwayFrom ℚ⟮α⟯ δ ∧
      ∀ A : AbelianVariety3 ℚ⟮α⟯, c.PresentsVariety A → QuotientRepresentation x A) ∧
    ∀ k m (c : ThetaCertificate g k m), c.IsValidCertificate2 ℚ⟮α⟯ n → c.GoodReductionAwayFrom ℚ⟮α⟯ δ → c.Small2 H →
      ∃ x ∈ R (((α, δ), n), g, H), ∀ A : AbelianVariety3 ℚ⟮α⟯, c.PresentsVariety A → QuotientRepresentation x A

end PeriodLatticeRealization
