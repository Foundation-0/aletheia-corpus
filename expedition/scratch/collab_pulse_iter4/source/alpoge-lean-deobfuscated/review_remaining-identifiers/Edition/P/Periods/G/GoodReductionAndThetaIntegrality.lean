/- Reading edition
Defines smooth proper models, local group-law integrality, rational period maps, isogeny
embedding data, and integrality hypotheses for theta values used to deduce good models
from good reduction.
-/

import P.Periods.P.ProperModelsAndGoodReduction
import P.Periods.B.BoundedProjectiveModelsOfAbelianVarieties
import P.Periods.A.AdelicGaloisPolarizationStatements
import P.Periods.S.SemilinearGaloisActionOnThetaSections

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField CategoryTheory AlgebraicGeometry MvPolynomial Transcendence.K Torsion5 Matrix TensorProduct

def HasSmoothProperModel {K : ComplexSubfield} [NumberField K] (A : AbelianVariety3 K) (w : FinitePlace6 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (valuationSubringOfPlace w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMap2 (valuationSubringOfPlace w).subtype)).mapGrp.obj G)

def GoodReductionGivesModel (S : ℕ → Prop) : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (w : FinitePlace6 K) (E : CoordinateRankEmbedding w),
  S E.p → GoodReduction3 A w → HasSmoothProperModel A w

def IsContentGenerator {F ι : Type} [Field F] (R : Subring F) (x : ι → F) (ν : F) : Prop :=
  ν ≠ 0 ∧ (∀ i, x i / ν ∈ R) ∧ ∃ j, x j ≠ 0 ∧ ν / x j ∈ R

structure IntegralReductionModel {K : ComplexSubfield} {A : AbelianVariety3 K} {ι F : Type} [Field F] (c : importedCharts A.X ι) (O : Subring K) (π : O)
    (i : K →+* F) (R : Subring F) : Prop where
  sub : ∀ (P Q : CoordinateFamily A i) x y, c.IsChartCoordinates P.schemeHom x → c.IsChartCoordinates Q.schemeHom y → IsContentGenerator R x 1 →
    IsContentGenerator R y 1 → ∃ z, c.IsChartCoordinates (P - Q).schemeHom z ∧ IsContentGenerator R z 1
  reduced : ∀ (Φ Ψ : MvPolynomial ι O) n m, Φ.IsHomogeneous n → Ψ.IsHomogeneous (n * m) →
    (∀ (P : GeometricPoint2 A) y, c.IsChartCoordinates P.schemeHom y → aeval y (map O.subtype (Φ ^ m - C π * Ψ)) = 0) →
    ∀ (P : CoordinateFamily A i) x, c.IsChartCoordinates P.schemeHom x → IsContentGenerator R x 1 → eval₂ (i.comp O.subtype) x Φ / i π ∈ R

def HasLocalLawAllExtensions {K : ComplexSubfield} {A : AbelianVariety3 K} {ι : Type} (c : importedCharts A.X ι) (O : Subring K) (π : O) : Prop :=
  ∀ (F : Type) [Field F] [Algebra K F] [Countable F] [IsDomain (F ⊗[K] AlgNumbers)] (R : Subring F) [IsLocalRing R],
    R.comap (algebraMap K F) = O → IntegralReductionModel c O π (algebraMap K F) R

def ModelFromLocalLaw : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (w : FinitePlace6 K) (ι : Type) [Fintype ι]
  (c : importedCharts A.X ι) π, Irreducible π → HasLocalLawAllExtensions c (valuationSubringOfPlace w).toSubring π → HasSmoothProperModel A w

def LocalLawFromComplexCase : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (w : FinitePlace6 K) (E : CoordinateRankEmbedding w) (e : AlgNumbers →+* ℂ)
  (ι : Type) (c : importedCharts A.X ι) π, (∀ (R : Subring ℂ) [IsLocalRing R], R.comap e = (padicValuationSubring E.e).toSubring →
    IntegralReductionModel c (valuationSubringOfPlace w).toSubring π (e.comp (algebraMap K AlgNumbers)) R) → HasLocalLawAllExtensions c (valuationSubringOfPlace w).toSubring π

def ModelInvariantUnderIso : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A B : AbelianVariety3 K) (w : FinitePlace6 K), Isomorphic2 A B →
  HasSmoothProperModel B w → HasSmoothProperModel A w

section
variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

def IsRationalPeriodMap (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (T : V (Fin g) →ₗ[ℝ] V (Fin h)) :
    Prop := (∃ M : Matrix _ _ ℂ, ∀ a, remaining_condition W (T a) = M *ᵥ remaining_condition Ω a) ∧ ∀ a, ∃ b, T (withTensor a) = withTensor b

structure ArithmeticThetaSystem.IsogenyEmbeddingData (X : ArithmeticThetaSystem g k Γ) (W : Matrix (Fin h) (Fin h) ℂ)
    (N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)) (Q : V (Fin h) →ₗ[ℝ] V (Fin g)) (q n : ℕ) : Prop where
  siegelProof : CellAssignment W
  hLattice10 : IsRationalPeriodMap X.Ω W N ∧ IsRationalPeriodMap X.Ω W Q' ∧ IsRationalPeriodMap W X.Ω Q
  retract : ∀ a, Q (N a) = a
  lattice_to_shift : ∀ l ∈ X.lattice, ∃ m, N (withTensor l) = localShiftPoint m
  jet_block_map_eq_top : ∀ m, ∃ l ∈ X.lattice, Q (localShiftPoint m) = withTensor l
  ne_zero : q ≠ 0
  pullback : ∀ a b, sym (N a) (N b) = q * sym a b
  adjoint : ∀ a b, sym (Q' a) b = q * sym a (Q b)
  square : ∀ a, Q (Q' a) = n • a

def HasIntegralThetaValues (r : ℕ) (W : Matrix (Fin h) (Fin h) ℂ) (κ : ℂ) (R : Subring ℂ) : Prop :=
  (r : ℂ)⁻¹ ∈ R ∧ (∀ t : ℚ, ex t ∈ R) ∧ ∀ a : RatCharSpace (Fin h),
    IsContentGenerator R (fun b : LayeredIndex (Fin h) r => κ * thetaChar W (withTensor (a + hpq2 b))) 1

def ArithmeticThetaSystem.HasIntegralTorsionValues (X : ArithmeticThetaSystem g k Γ) (r : ℕ) (R : Subring ℂ) (F : V (Fin g) → ℂ) : Prop :=
  ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (withTensor a) ∈ R

structure ArithmeticThetaSystem.IntegralSectionBasis (X : ArithmeticThetaSystem g k Γ) (r d : ℕ) (R : Subring ℂ) {ι : Type} [Fintype ι]
    (ψ : ι → V (Fin g) → ℂ) : Prop where
  form : ∀ i, IsLatticeSection X.Ω X.lattice d (ψ i)
  integral : ∀ i, X.HasIntegralTorsionValues r R (ψ i)
  hSpan35 : ∀ F, IsLatticeSection X.Ω X.lattice d F → ∃ c : ι → ℂ, F = ∑ i, c i • ψ i ∧ (X.HasIntegralTorsionValues r R F → ∀ i, c i ∈ R)

def ArithmeticThetaSystem.StableUnderInertia (X : ArithmeticThetaSystem g k Γ) (r : ℕ) (e : AlgNumbers →+* ℂ) {p : ℕ} [Fact p.Prime]
    (ι : AlgNumbers →+* PadicAlgCl p) : Prop := ∀ (σ : Γ) (s : RingAut AlgNumbers), (∀ z, σ.1 (e z) = e (s z)) → ActsByResiduePower ι 1 s →
      ∀ (j : ℕ) y, r ^ j • y = 0 → X.action σ y = y

def ArithmeticThetaSystem.TorsionFixedByFiniteSet (X : ArithmeticThetaSystem g k Γ) (e : AlgNumbers →+* ℂ) : Prop := ∀ n : ℕ, n ≠ 0 → ∃ S : Finset AlgNumbers, ∀ σ : Γ,
  (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

end

def ThetaIntegralityTransfer (r : ℕ) : Prop := ∀ g h k Γ (X : ArithmeticThetaSystem g k Γ) (W : Matrix (Fin h) (Fin h) ℂ) N Q' Q q n κ
  (R₀ R : Subring ℂ) [IsLocalRing R] (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ), X.IsogenyEmbeddingData W N Q' Q q n →
  HasIntegralThetaValues r W κ R₀ → R₀ ≤ R → X.IntegralSectionBasis r ((16 * r ^ 2 * q) ^ 2) R₀ ψ → ∀ a μ, IsContentGenerator R (ψ · a) μ →
    (∀ b ν, IsContentGenerator R (ψ · b) ν → ∃ ξ, IsContentGenerator R (ψ · (a - b)) ξ) ∧ ∀ d F,
      IsLatticeSection X.Ω X.lattice (d * (16 * r ^ 2 * q) ^ 2) F → X.HasIntegralTorsionValues r R₀ F → F a / μ ^ d ∈ R

def ExistsIntegralThetaEmbedding (r : ℕ) : Prop := ∀ (K : ComplexSubfield) [NumberField K] (e : AlgNumbers →+* ℂ) g k
  (X : ArithmeticThetaSystem g k (Invariant2 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p), ¬ p ∣ r →
  X.StableUnderInertia r e ι → X.TorsionFixedByFiniteSet e →
  ∃ (W : Matrix (Fin (8 * g)) _ ℂ) (N Q' Q q n κ : _), X.IsogenyEmbeddingData W N Q' Q q n ∧
    HasIntegralThetaValues r W κ ((padicValuationSubring ι).toSubring.map e)

def ThetaDivisibilityCriterion : Prop := ∀ (K : ComplexSubfield) [NumberField K] (e : AlgNumbers →+* ℂ) g k (X : ArithmeticThetaSystem g k (Invariant2 (e '' K)))
  (w : FinitePlace6 K) (E : CoordinateRankEmbedding w) (r s : ℕ) (π : (valuationSubringOfPlace w).toSubring), 2 ≤ r → s ≠ 0 → Even s → Irreducible π →
  X.StableUnderInertia r e E.e → X.TorsionFixedByFiniteSet e →
  (∃ κ ≠ 0, ∀ a, κ * thetaChar X.Ω (withTensor a) ∈ (padicValuationSubring E.e).toSubring.map e) →
  (∃ (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ), X.IntegralSectionBasis r (s ^ 2) ((padicValuationSubring E.e).toSubring.map e) ψ ∧
    ∀ σ i, ConjugateOnRationalClasses σ.1 (X.action σ) (ψ i) (ψ i)) ∧ ∀ d F, Even d → IsLatticeSection X.Ω X.lattice d F →
      (∀ σ, ConjugateOnRationalClasses σ.1 (X.action σ) F F) → ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → ∀ z, F (withTensor a) = e z →
        ‖E.e z‖ < 1 → F (withTensor a) / e (π : K) ∈ (padicValuationSubring E.e).toSubring.map e

def ExistsIntegralThetaScale (r : ℕ) : Prop := ∀ (K : ComplexSubfield) [NumberField K] (e : AlgNumbers →+* ℂ) g k
  (X : ArithmeticThetaSystem g k (Invariant2 (e '' K))) (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p), ¬ p ∣ r →
  X.StableUnderInertia r e ι → X.TorsionFixedByFiniteSet e → ∃ κ, HasIntegralThetaValues r X.Ω κ ((padicValuationSubring ι).toSubring.map e)

def ThetaProjectiveModelExists : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (e : AlgNumbers →+* ℂ),
  ∃ (k : ℕ) (X : ArithmeticThetaSystem (dim A) k (Invariant2 (e '' K))), X.TorsionFixedByFiniteSet e ∧
    (∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w) (r : ℕ), r.Prime → r ≠ E.p → GoodReduction3 A w → X.StableUnderInertia r e E.e) ∧
    ∀ (s m : ℕ) (ψ : Fin m → V (Fin (dim A)) → ℂ), s ≠ 0 → 16 ∣ s → (∀ i, IsLatticeSection X.Ω X.lattice (s ^ 2) (ψ i)) →
      (∀ F, IsLatticeSection X.Ω X.lattice (s ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ)) →
      (∀ σ i, ConjugateOnRationalClasses σ.1 (X.action σ) (ψ i) (ψ i)) →
      ∃ (B : AbelianVariety3 K) (c : importedCharts B.X (Fin m)) (u : V (Fin (dim A)) →+ CoordinateFamily B (e.comp (algebraMap K AlgNumbers))),
        Isomorphic2 A B ∧ Function.Surjective u ∧ ∀ a, c.IsChartCoordinates (u a).schemeHom (ψ · a)

end PeriodLatticeRealization
