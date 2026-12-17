/- Reading edition
Defines algebraic theta certificates, their size and realization conditions, and
computability criteria for enumerating bounded certificates and associated period
polynomial encodings.
-/

import P.Periods.C.ComputableAbelianVarietyEnumeration
import P.Periods.S.SmallHeightThetaRelations
import P.Periods.T.ThetaCoversAndHeightBoundedValues

namespace PeriodLatticeRealization

open Transcendence.K Matrix AbelianVarietyGalois NumberField IntermediateField

def certificateDenominator (g k : ℕ) : ℕ := 16 * k * relationDegree2 g (16 * k)

def HasLargePadicNormWitness (n : ℕ) (u : AlgNumbers) (v : Set AlgNumbers) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p),
  n < p → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def HasParityClassPadicBounds (n : ℕ) {g : ℕ} (y : LayeredIndex (Fin g) 8 → AlgNumbers) : Prop :=
  ∀ a b : LayeredIndex (Fin g) 8, HasLargePadicNormWitness n (y a) (y '' {b' | ∃ t, PiIExponential.up b' = PiIExponential.up b + 2 • t})

def IsFixedByLargePrimeInertia (n : ℕ) (z : AlgNumbers) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p) (γ : RingAut AlgNumbers),
  n < p → ActsByResiduePower ι 1 γ → γ z = z

def IsThetaValueTable {g N M s : ℕ} (w : LayeredIndex (Fin g) s → LayeredIndex (Fin g) N → AlgNumbers) : Prop := ∃ (e : AlgNumbers →+* ℂ) (Ω : _) (κ : ℂ),
  CellAssignment Ω ∧ κ ≠ 0 ∧ ∀ l b, trivialAbelianVariety N Ω (scaledShiftPoint M (PiIExponential.up l)) b = κ * e (w l b)

structure ThetaCertificate (g k m : ℕ) where
  classes : Set (LayeredIndex (Fin g) k)
  table : LayeredIndex (Fin g) (16 * k * certificateDenominator g k) → LayeredIndex (Fin g) (16 * k) → AlgNumbers
  thetaNullValue : LayeredIndex (Fin g) 8 → AlgNumbers
  value : Fin m → LayeredIndex (Fin g) (16 * k * certificateDenominator g k) → AlgNumbers
  origin : Fin m → AlgNumbers
  equations3 : List ((Fin (relationDegree2 g (16 * k)) → Fin m) → AlgNumbers)

namespace ThetaCertificate
variable {g k m : ℕ} (c : ThetaCertificate g k m)

def IsSymplecticOrthogonal (b : LayeredIndex (Fin g) (16 * k)) : Prop :=
  ∀ a ∈ c.classes, (k : ℤ) ∣ (PiIExponential.up b).1 ⬝ᵥ (PiIExponential.up a).2 - (PiIExponential.up b).2 ⬝ᵥ (PiIExponential.up a).1

structure IsValidCertificate2 (K : ComplexSubfield) (n : ℕ) : Prop where
  ne_zero : k ≠ 0
  zero_mem : ∃ a ∈ c.classes, PiIExponential.up a = 0
  is_theta_value_table : IsThetaValueTable (M := certificateDenominator g k) c.table
  hSpan35 : Submodule.span AlgNumbers (Set.range c.value) = Submodule.span AlgNumbers ((fun b l => c.table l b) '' {b | c.IsSymplecticOrthogonal b})
  kernel : ∀ v, (∀ l, ∑ μ, v μ * ∏ j, c.value (μ j) l = 0) ↔ v ∈ Submodule.span AlgNumbers {Q | Q ∈ c.equations3}
  hLattice10 : (∀ i, c.origin i ∈ K) ∧ ∀ Q ∈ c.equations3, ∀ μ, Q μ ∈ K
  zero : ∀ l, PiIExponential.up l = 0 → (∀ i, c.value i l = c.origin i) ∧
    ∀ b b', PiIExponential.up b' = (2 * k) • PiIExponential.up b → c.table l b' = c.thetaNullValue b
  separation2 : HasParityClassPadicBounds n c.thetaNullValue
  exists_exceptional_primes_of_discr : ∀ l, ∀ a ∈ c.classes, ∀ t, PiIExponential.up l = (4 * certificateDenominator g k) • (PiIExponential.up a + k • t) →
    ∀ i j, IsFixedByLargePrimeInertia n (c.value i l / c.value j l)

def Small2 (H : ℕ) : Prop := k + m + c.equations3.length ≤ H ∧ ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨
  (∃ Q ∈ c.equations3, ∃ μ, Q μ = z) → ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

def PresentsVariety {K : ComplexSubfield} (A : AbelianVariety3 K) : Prop := ∃ ch : importedCharts A.X (Fin m), ch.IsChartCoordinates (0 : GeometricPoint2 A).schemeHom c.origin ∧
  ∀ y : Fin m → AlgNumbers, (∃ P : GeometricPoint2 A, ch.IsChartCoordinates P.schemeHom y) ↔ y ≠ 0 ∧ ∀ Q ∈ c.equations3, ∑ μ, Q μ * ∏ j, y (μ j) = 0

end ThetaCertificate

def CertificateSoundness2 : Prop := ∀ g k m (c : ThetaCertificate g k m) (K : ComplexSubfield) [NumberField K] n, 2 ≤ n → c.IsValidCertificate2 K n →
  ∃ A : AbelianVariety3 K, HasGoodReductionAbove g n A ∧ c.PresentsVariety A

def HasComputableCertificateBound (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : ComplexSubfield) [NumberField K] n (A : AbelianVariety3 K),
  2 ≤ n → Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → HasGoodReductionAbove (β n) n A →
    ∃ k m, ∃ c : ThetaCertificate (dim A) k m, c.IsValidCertificate2 K n ∧ c.Small2 (H n) ∧ c.PresentsVariety A

def HasComputableEncodingSearch : Prop := ∀ [Primcodable AlgNumbers], fieldOpsComputable → ∃ R : (AlgNumbers × ℕ) × ℕ × ℕ → List VarietyEncoding,
  Computable R ∧ ∀ α n g H, (∀ x ∈ R ((α, n), g, H), ∃ k m, ∃ c : ThetaCertificate g k m, c.IsValidCertificate2 ℚ⟮α⟯ n ∧
    ∀ A : AbelianVariety3 ℚ⟮α⟯, c.PresentsVariety A → QuotientRepresentation x A) ∧ ∀ k m (c : ThetaCertificate g k m), c.IsValidCertificate2 ℚ⟮α⟯ n → c.Small2 H →
      ∃ x ∈ R ((α, n), g, H), ∀ A : AbelianVariety3 ℚ⟮α⟯, c.PresentsVariety A → QuotientRepresentation x A

def ThetaReductionCriterion : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (e : AlgNumbers →+* ℂ) g (F : UniformizationData A e g) Ω k n
  (y : LayeredIndex (Fin g) 8 → AlgNumbers), 2 ≤ n → k ≠ 0 → IsPeriodLatticeCommensurable F.exp.ker Ω k → LatticeDescription e y (thetaNullValue 8 Ω) →
  (HasGoodReductionAbove g n A ↔ HasParityClassPadicBounds n y ∧ ∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w) (s : absoluteGaloisGroup K) (P : GeometricPoint2 A), n < E.p →
    ActsByResiduePower E.e 1 s.1 → 4 • P = 0 → s • P = P)

def ThetaEmbeddingDescent : Prop := ∀ (K : ComplexSubfield) [NumberField K] (e : AlgNumbers →+* ℂ) (g m : ℕ) (f : (Fin g → ℂ) → Fin m → ℂ) Λ,
  IsProjectiveLatticeEmbedding f Λ → (∀ σ : AbelianVarietyGalois.Invariant2 (e '' K), (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') →
  ∃ (A : AbelianVariety3 K) (F : UniformizationData A e g) (c : importedCharts A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
    (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, LatticeDescription e y (f z) → ∃ P, CoordinateFamily.map A e rfl P = F.exp (T z)) ∧
      (∀ (P : GeometricPoint2 A) y z, CoordinateFamily.map A e rfl P = F.exp (T z) → (c.IsChartCoordinates P.schemeHom y ↔ LatticeDescription e y (f z))) ∧
      ∀ (P : GeometricPoint2 A) (y : Fin m → AlgNumbers) (s : absoluteGaloisGroup K), c.IsChartCoordinates P.schemeHom y →
        (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j)

def LatticeThetaSpanning : Prop := ∀ (g k : ℕ) (C : Type) [AddCommGroup C] Γ (X : ThetaCoverData g k C Γ) F, X.IsThetaForm2 F →
  F ∈ Submodule.span ℂ (Set.range X.val_translate)

def InertiaDiscriminantCriterion : Prop := ∀ (L : ComplexSubfield) [NumberField L] (n : ℕ),
  (∀ z ∈ L, IsFixedByLargePrimeInertia n z) ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr L

def torsionPairIndex {g r : ℕ} (b : LayeredIndex (Fin g) r) : ℕ :=
  finProdFinEquiv (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)

noncomputable def listCoordinate (t : ℕ) (w : List AlgNumbers) (i : Fin t) : AlgNumbers := w.getD i 0

structure ComputableCertificatePredicates [Primcodable AlgNumbers] : Prop where
  table : ComputablePred fun x : (ℕ × ℕ × ℕ) × List (List AlgNumbers) => x.1.2.2 ≠ 0 ∧ 8 ∣ x.1.2.1 ∧ x.1.2.1 ∣ x.1.2.2 ∧
    IsThetaValueTable (g := x.1.1) (N := x.1.2.1) (M := x.1.2.2) (s := x.1.2.1 * x.1.2.2) fun l b =>
      (x.2.getD (torsionPairIndex l) []).getD (torsionPairIndex b) 0
  hComputable16 : ComputablePred fun x : ℕ × AlgNumbers × List AlgNumbers => HasLargePadicNormWitness x.1 x.2.1 {z | z ∈ x.2.2}
  exists_exceptional_primes_of_discr : ComputablePred fun x : ℕ × AlgNumbers => IsFixedByLargePrimeInertia x.1 x.2
  adjoinMem2 : ComputablePred fun x : AlgNumbers × AlgNumbers => x.2 ∈ ℚ⟮x.1⟯
  span : ComputablePred fun x : ℕ × List AlgNumbers × List (List AlgNumbers) =>
    listCoordinate x.1 x.2.1 ∈ Submodule.span AlgNumbers (listCoordinate x.1 '' {r | r ∈ x.2.2})
  kernel : ComputablePred fun x : ℕ × List (List AlgNumbers) × List (List AlgNumbers) => ∀ v : Fin x.1 → AlgNumbers,
    (∀ r ∈ x.2.1, v ⬝ᵥ listCoordinate x.1 r = 0) ↔ v ∈ Submodule.span AlgNumbers (listCoordinate x.1 '' {r | r ∈ x.2.2})

end PeriodLatticeRealization
