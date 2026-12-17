/- Reading edition
Defines theta value tables, certificate degree bounds, Galois-stable doubling-closed
correspondences between certificate points, and the criterion propositions relating such
correspondences to isomorphism of abelian varieties over number fields.
-/

import P.Periods.E.EffectivePeriodEncodingIsomorphism
import P.Periods.C.CertificateCoordinatesAndGoodReduction

namespace PeriodLatticeRealization

open Transcendence.K Matrix AbelianVarietyGalois NumberField MvPolynomial

def IsThetaValueTable2 (ζ : AlgNumbers) {g N M s : ℕ} (w : LayeredIndex (Fin g) s → LayeredIndex (Fin g) N → AlgNumbers) : Prop := ∃ (e : AlgNumbers →+* ℂ) (Ω : _) (κ : ℂ),
  e ζ = ex (1 / M ^ 2) ∧ CellAssignment Ω ∧ κ ≠ 0 ∧ ∀ l b, trivialAbelianVariety N Ω (scaledShiftPoint M (PiIExponential.up l)) b = κ * e (w l b)

abbrev CertificatePoint (g k : ℕ) : Type := LayeredIndex (Fin g) (16 * k * certificateDenominator g k)

def densityDegreeBound (g q d : ℕ) : ℕ := relationDegree2 g (16 * q) * d + 8 * d + d * d + 1

namespace ThetaCertificate
variable {g k m m' : ℕ} (c : ThetaCertificate g k m) (c' : ThetaCertificate g k m')

structure TableCompatibility2 (ζ : AlgNumbers) (q R : ℕ) : Prop where
  dvd : q * q * R.factorial ∣ k
  exponent : ∀ a, (∃ t, PiIExponential.up a = q • t) → a ∈ c.classes
  table : IsThetaValueTable2 ζ (M := certificateDenominator g k) c.table

def RelationWitness (q d : ℕ) (S : Set (CertificatePoint g k × CertificatePoint g k)) : Prop :=
  (∀ l, (∃ t, PiIExponential.up l = q • t) → ∃ l', (l, l') ∈ S) ∧ ∃ G : Fin m' → (Fin d → Fin m) → AlgNumbers,
    (∃ i, ∑ μ, G i μ * ∏ t, c.origin (μ t) ≠ 0) ∧ ∀ p ∈ S, ∀ i j,
      (∑ μ, G i μ * ∏ t, c.value (μ t) p.1) * c'.value j p.2 = (∑ μ, G j μ * ∏ t, c.value (μ t) p.1) * c'.value i p.2

def AffineCompatible (s : RingAut AlgNumbers) (l l' : CertificatePoint g k) : Prop :=
  ∀ i j, s (c.value i l) * c.value j l' = s (c.value j l) * c.value i l'

structure IsCertificateCorrespondence (K : ComplexSubfield) (q d : ℕ) (S : Set (CertificatePoint g k × CertificatePoint g k)) : Prop where
  zero : ∃ p ∈ S, PiIExponential.up p.1 = 0 ∧ PiIExponential.up p.2 = 0
  double : ∀ p ∈ S, ∃ p' ∈ S, (∃ t, PiIExponential.up p'.1 = 2 • (PiIExponential.up p.1 + (8 * k * certificateDenominator g k) • t)) ∧
    ∃ t, PiIExponential.up p'.2 = 2 • (PiIExponential.up p.2 + (8 * k * certificateDenominator g k) • t)
  bounded_images_form_sublattice : ∀ s : absoluteGaloisGroup K, ∀ p ∈ S, ∃ p' ∈ S, c.AffineCompatible s.1 p.1 p'.1 ∧ c'.AffineCompatible s.1 p.2 p'.2
  forward : c.RelationWitness c' q d S
  backward : c'.RelationWitness c q d (Prod.swap ⁻¹' S)

def HasCorrespondence (K : ComplexSubfield) (q d : ℕ) : Prop := ∃ S, c.IsCertificateCorrespondence c' K q d S

end ThetaCertificate

def CorrespondenceImpliesIsomorphic : Prop := ∀ (K : ComplexSubfield) [NumberField K] n n' g k m m' q d ζ (c : ThetaCertificate g k m)
  (c' : ThetaCertificate g k m') (A B : AbelianVariety3 K), c.IsValidCertificate2 K n → c'.IsValidCertificate2 K n' → c.TableCompatibility2 ζ q (densityDegreeBound g q d) →
    c'.TableCompatibility2 ζ q (densityDegreeBound g q d) → c.PresentsVariety A → c'.PresentsVariety B → c.HasCorrespondence c' K q d → Isomorphic2 A B

variable (β : ℕ → ℕ)

def PolarizationComparisonBound (H : ℕ → ℕ → ℕ) : Prop := ∀ n k, HoldsForBoundedFields (β n) n fun {K A e g} F =>
  ∀ (B : AbelianVariety3 K) (F' : UniformizationData B e g) χ E E', IsCyclotomicCharacter χ → IsPolarizationForm F.complex E k.factorial →
    IsPolarizationForm F'.complex E' k.factorial → (∀ s, ScalesPolarization (F.law s) (χ s) E E) →
    (∀ s, ScalesPolarization (F'.law s) (χ s) E' E') → Isomorphic2 A B → ∃ a : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, IsUnit a ∧
      IntertwinesComplex F.complex F'.complex a ∧ (∀ s, IntertwinesGalois (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
          (F.complexᵀ * (H n k • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef

def IsomorphicImpliesCorrespondence (D : ℕ → ℕ → ℕ) : Prop := ∀ (K : ComplexSubfield) [NumberField K] n r r' g k m m' q R ζ (c : ThetaCertificate g k m)
  (c' : ThetaCertificate g k m') (A B : AbelianVariety3 K), Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → g ≤ β n →
    HasGoodReductionAbove (β n) n A → c.IsValidCertificate2 K r → c'.IsValidCertificate2 K r' → c.TableCompatibility2 ζ q R → c'.TableCompatibility2 ζ q R → c.PresentsVariety A → c'.PresentsVariety B →
      Isomorphic2 A B → c.HasCorrespondence c' K q (D n q)

def StandardCertificateExistence (q : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop := ∀ (K : ComplexSubfield) [NumberField K] n (A : AbelianVariety3 K) k R ζ, 2 ≤ n →
  Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → HasGoodReductionAbove (β n) n A → k ≠ 0 →
    q n * q n * R.factorial ∣ k → IsPrimitiveRoot ζ (2 * certificateDenominator (dim A) k ^ 2) →
      ∃ m, ∃ c : ThetaCertificate (dim A) k m, c.IsValidCertificate2 K n ∧ c.Small2 (H n k) ∧ c.PresentsVariety A ∧ c.TableCompatibility2 ζ (q n) R

structure ThetaEmbeddedCover (g q m : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  cover : ThetaCoverData g q C ⊥
  ψ : Fin m → V (Fin g) → ℂ
  action : Γ →* Module.End ℤ C
  coverSpec : cover.IsAdapted5 ψ
  conjugate : ∀ σ a a', action σ (cover.map a) = cover.map a' →
    ∃ c : ℂ, ∀ i, σ.1 (ψ i (16 • a)) = c * ψ i (16 • a')

namespace ThetaEmbeddedCover
variable {g q k m m' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  (Y : ThetaEmbeddedCover g q m C Γ) (Y' : ThetaEmbeddedCover g q m' C' Γ)

def coord10 (a : V (Fin g)) (i : Fin m) : ℂ := Y.ψ i (16 • a)

def RealizesCertificateValues (e : AlgNumbers →+* ℂ) (c : ThetaCertificate g k m) : Prop :=
  ∀ i l, Y.ψ i (scaledShiftPoint (certificateDenominator g k) (PiIExponential.up l)) = e (c.value i l)

structure IsCompatibleLift2 (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop where
  linear : ∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a, remaining_condition Y'.cover.Ω (U a) = T *ᵥ remaining_condition Y.cover.Ω a
  kernel : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0
  action : ∀ σ (n : ℕ) a a', n ≠ 0 → Y.cover.map (n • a) = 0 → Y.action σ (Y.cover.map a) = Y.cover.map a' →
    Y'.action σ (Y'.cover.map (U a)) = Y'.cover.map (U a')

def ValuesConjugate (d : ℕ) (S : Set (C × C')) (G : Fin m' → MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ i, (G i).IsHomogeneous d) ∧ (∃ i, eval (Y.coord10 0) (G i) ≠ 0) ∧
    ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → ∃ c : ℂ, ∀ i, eval (Y.coord10 a) (G i) = c * Y'.coord10 a' i

def IsDense (R : ℕ) (S : Set C) : Prop := ∀ r ≤ R, ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous r →
  (∀ a, Y.cover.map a ∈ S → eval (Y.coord10 a) Q = 0) → ∀ a, eval (Y.coord10 a) Q = 0

structure IsGoodCorrespondence (d : ℕ) (S : Set (C × C')) : Prop where
  zero : 0 ∈ S
  double : ∀ p ∈ S, 2 • p ∈ S
  bounded_images_form_sublattice : ∀ σ, ∀ p ∈ S, (Y.action σ p.1, Y'.action σ p.2) ∈ S
  dense : Y.IsDense (densityDegreeBound g q d) (Prod.fst '' S)
  galoisStable : ∃ G, Y.ValuesConjugate Y' d S G

def correspondenceGraph (U : V (Fin g) →ₗ[ℝ] V (Fin g)) : Set (C × C') := Set.range fun a => (Y.cover.map a, Y'.cover.map (U a))

end ThetaEmbeddedCover

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g q m : ℕ} (F : UniformizationData A e g)

def UniformizationData.IsAdapted5 (Y : ThetaEmbeddedCover g q m (CoordinateFamily A (e.comp (algebraMap K AlgNumbers))) (Invariant2 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, Y.cover.map a = F.exp (N *ᵥ remaining_condition Y.cover.Ω a)) ∧
    ∀ σ P, (Y.action σ P).schemeHom = CategoryTheory.CategoryStruct.comp (specMap2 (σ.1 : ℂ →+* ℂ)) P.schemeHom

structure UniformizationData.IsPeriodNormalization (Ω N : Matrix (Fin g) (Fin g) ℂ) (T : (symplecticIndex g → ℝ) ≃ₗ[ℝ] V (Fin g))
    (E : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) : Prop where
  linear : ∀ x, N *ᵥ remaining_condition Ω (T x) = F.period *ᵥ fun i => (x i : ℂ)
  integral : ∀ x : symplecticIndex g → ℤ, ∃ l, T (fun i => x i) = localShiftPoint l
  form : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y

end PeriodLatticeRealization
