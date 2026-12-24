/- Reading edition
Defines a level-nine p-adic balance condition, additional certificate constraints and
computable bounds and enumeration statements for certificates and period polynomial
encodings.
-/

import P.Periods.G.GoodReductionCertificateEnumeration
import P.Periods.C.ComputablePeriodEncodingEnumeration
import P.AdditionalResults.R.RationalThetaAxiomsAndCoords

namespace PeriodLatticeRealization

open Transcendence.K Matrix AbelianVarietyGalois NumberField IntermediateField

def IsBalancedAtLevelNine {p g : ℕ} [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p) (y : LayeredIndex (Fin g) 9 → AlgNumbers) : Prop :=
  ∀ a b : LayeredIndex (Fin g) 9, ∃ b' t, PiIExponential.up b' = PiIExponential.up b + 3 • t ∧ y b' ≠ 0 ∧ ‖ι (y a)‖ ≤ ‖ι (y b')‖

def IsThreeDominant {p g : ℕ} [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p) (θ : Torsion5.RatCharSpace (Fin g) → AlgNumbers) (a₀ : Torsion5.RatCharSpace (Fin g)) : Prop :=
  θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧ ∃ b, 3 • b ∈ Torsion5.intLattice (Fin g) ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖

def HasCompatiblePeriodRepresentations {K : ComplexSubfield} (A : AbelianVariety3 K) : Prop := ∀ e g (F : UniformizationData A e g), ∃ k, ∃ X : ThetaCoverData g k _ _, F.IsUniformizedBy X

structure ThetaCertificate.ThreeTorsionConditions {g k m : ℕ} (c : ThetaCertificate g k m) (K : ComplexSubfield) (δ : AlgNumbers) : Prop where
  separation2 : ∀ l, PiIExponential.up l = 0 → ∀ a b : LayeredIndex (Fin g) (16 * k), (∃ t, PiIExponential.up a = (16 * k / 9) • t) →
    (∃ t, PiIExponential.up b = (16 * k / 9) • t) →
      DominatedAtUnitPlaces δ (c.table l a) (c.table l '' {b' | ∃ t, PiIExponential.up b' = PiIExponential.up b + (16 * k / 3) • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t, PiIExponential.up l = (16 * certificateDenominator g k / 3) • (PiIExponential.up a + k • t) →
    ∀ i j, FixedByInertia K δ (c.value i l / c.value j l)

def ComputableStandardCertificateBounds (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : ComplexSubfield) [NumberField K] n (A : AbelianVariety3 K),
  2 ≤ n → Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → HasGoodReductionAbove (β n) n A →
    ∃ k m, ∃ c : ThetaCertificate (dim A) k m, 9 ∣ k ∧ c.IsValidCertificate2 K n ∧ c.Small2 (H n) ∧ c.PresentsVariety A

def ComputablePeriodEncodingEnumeration : Prop := ∀ [Primcodable AlgNumbers], fieldOpsComputable →
  ∃ R : ((AlgNumbers × AlgNumbers) × ℕ) × ℕ × ℕ → List VarietyEncoding, Computable R ∧ ∀ α δ n g H,
    (∀ x ∈ R (((α, δ), n), g, H), ∃ k m, ∃ c : ThetaCertificate g k m, 9 ∣ k ∧ c.IsValidCertificate2 ℚ⟮α⟯ n ∧ c.GoodReductionAwayFrom ℚ⟮α⟯ (2 * δ) ∧
      c.ThreeTorsionConditions ℚ⟮α⟯ (3 * δ) ∧ ∀ A : AbelianVariety3 ℚ⟮α⟯, c.PresentsVariety A → QuotientRepresentation x A) ∧
    ∀ k m (c : ThetaCertificate g k m), 9 ∣ k → c.IsValidCertificate2 ℚ⟮α⟯ n → c.GoodReductionAwayFrom ℚ⟮α⟯ (2 * δ) → c.ThreeTorsionConditions ℚ⟮α⟯ (3 * δ) →
      c.Small2 H → ∃ x ∈ R (((α, δ), n), g, H), ∀ A : AbelianVariety3 ℚ⟮α⟯, c.PresentsVariety A → QuotientRepresentation x A

end PeriodLatticeRealization
