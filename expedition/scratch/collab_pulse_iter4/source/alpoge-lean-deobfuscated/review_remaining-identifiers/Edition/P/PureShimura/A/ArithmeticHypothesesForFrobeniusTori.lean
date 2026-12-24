/- Reading edition
States the arithmetic hypotheses used for Frobenius-type automorphisms, covering place
existence, auxiliary units, polynomial interpolation on roots, root extraction, torsion
exponent bounds and finiteness of torsion lattices.
-/

import P.PureShimura.F.FrobeniusAndCartanCoreStatements
import P.PureShimura.E.EffectiveArithmeticInputStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Polynomial
open Transfer4 (RulePiece queryKey Eqv coordWeight)
open PadicFrobeniusLift (tailComplementSum)
open Top (TriBits)

abbrev IsIntegralAutomorph := ℂ ≃+* ℂ
def Invariant2 (k : TriBits) (σ : IsIntegralAutomorph) : Prop := ∀ a ∈ k, σ a = a
def One {p : ℕ} (v : RulePiece p) (k : TriBits) : Prop := tailComplementSum v ∧ ∀ a ∈ k, ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε
def IsFrobeniusLike {p : ℕ} (v : RulePiece p) (e : ℕ) (τ : IsIntegralAutomorph) : Prop := 0 < e ∧ ∀ a, IsAlgebraic ℚ a → v.ν a ≤ 1 → v.ν (τ a - a ^ p ^ e) < 1
def densityProperty {n : ℕ} (M : ℕ) (α β : SquareMatrix n ℚ) : Prop := ∃ (d : ℕ) (A : SquareMatrix n ℤ), d.Coprime M ∧ (d : ℚ) • (α - β) = (M : ℚ) • queryKey A
abbrev minpolyRootSet {n : ℕ} (δ : SquareMatrix n ℚ) : Set ℂ := (minpoly ℚ δ).rootSet ℂ
def IsMultiplicativeOnRoots (R : Set ℂ) (P : ℚ[X]) : Prop := ∀ a ∈ R, aeval a P ≠ 0 ∧ ∀ b ∈ R, a * b ∈ R → aeval (a * b) P = aeval a P * aeval b P

def PlaceExistenceHypothesis : Prop := ∀ (k E : TriBits) (τ : IsIntegralAutomorph) (r : ℕ), FiniteDimensional ℚ E → k ≤ E → Invariant2 k τ → 0 < r →
  ∃ (p : ℕ) (v : RulePiece p), ¬ p ∣ r ∧ One v k ∧ ∀ a ∈ E, v.σ a = τ a
def PlaceExistenceImplication : Prop := E.BoundedFrobeniusPrime → PadicFrobeniusLift.CoordinateDenominatorBound → PlaceExistenceHypothesis
def VanishingSetReductionBound : Prop := ∀ (f : ℚ[X]) (F : ℂ → ℂ), (∀ σ : IsIntegralAutomorph, ∀ a ∈ f.rootSet ℂ, σ (F a) = F (σ a)) →
  ∃ P : ℚ[X], ∀ a ∈ f.rootSet ℂ, aeval a P = F a
def BoundedDegreeAlgebraicRelations : Prop := ∀ (K : TriBits) [FiniteDimensional ℚ K] (θ : K) (m : ℕ), IsIntegral ℤ θ → 0 < m →
  (∀ q, q.Prime → q ≤ Module.finrank ℚ K → q ∣ m) → ∃ (a : K) (t : ℕ), IsIntegral ℤ ((a - θ) / m) ∧ 0 < t ∧
    ∏ φ : K →ₐ[ℚ] ℂ, φ a = t ∧ ∀ q, q.Prime → q ∣ t → ¬ q ∣ m → ∃ w : RulePiece q, One w K ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1
def AuxiliaryUnitConstruction : Prop := ∀ (k E : TriBits) (p e m : ℕ) (v : RulePiece p) (τ : IsIntegralAutomorph), FiniteDimensional ℚ E → k ≤ E → Invariant2 k τ → IsFrobeniusLike v e τ →
  0 < m → m.Coprime p → ∃ (K : TriBits) (_ : FiniteDimensional ℚ K) (a : K) (s : Finset ℕ) (j i : ℕ → ℕ), k ≤ K ∧
    IsIntegral ℤ ((a - 1) / m) ∧ ∏ φ : K →ₐ[ℚ] ℂ, φ a = (p ^ e * ∏ q ∈ s, q ^ j q : ℕ) ∧ Invariant2 E (τ ^ (1 + ∑ q ∈ s, i q * j q)) ∧
    ∀ q ∈ s, ¬ q ∣ m * p ∧ ∃ w : RulePiece q, One w k ∧ (∀ b ∈ E, w.σ b = (τ ^ i q) b) ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1
def AuxiliaryUnitFromRelations : Prop := BoundedDegreeAlgebraicRelations → AuxiliaryUnitConstruction
def FrobeniusPolynomialInterpolation : Prop := ∀ (n N : ℕ) (δ₀ : SquareMatrix n ℚ) (wt : ℂ → ℤ) (k : TriBits) (u : IsIntegralAutomorph → ℕ → SquareMatrix n ℤ), 0 < N → (minpoly ℚ δ₀).Separable →
  FiniteDimensional ℚ k → (∀ b ∈ minpolyRootSet δ₀, b ∈ k ∧ ‖b‖ = 1 ∧ |wt b| ≤ 1 ∧ wt b⁻¹ = -wt b) →
  (∀ M, 0 < M → (∀ σ σ', Invariant2 k σ → Invariant2 k σ' → sameValueAt M (u (σ * σ') M) (u σ M * u σ' M)) ∧
    (∀ σ M', Invariant2 k σ → M' ∣ M → sameValueAt M' (u σ M') (u σ M)) ∧ ∃ E : TriBits, FiniteDimensional ℚ E ∧ ∀ σ, Invariant2 E σ → sameValueAt M (u σ M) 1) →
  (∀ q (w : RulePiece q), ¬ q ∣ N → One w k → ∃ P : ℚ[X], (∀ b ∈ minpolyRootSet δ₀, ‖aeval b P‖ = 1 ∧ w.ν (aeval b P) = w.ν q ^ wt b) ∧
    ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ₀ P) (queryKey (u w.σ M))) →
  ∀ p e (v : RulePiece p) τ, Invariant2 k τ → IsFrobeniusLike v e τ → ∃ P : ℚ[X], (∀ b ∈ minpolyRootSet δ₀, ‖aeval b P‖ = 1 ∧ IsIntegral ℤ (p ^ e * aeval b P)) ∧
    ∀ M, 0 < M → M.Coprime p → Eqv p M (aeval δ₀ P) (queryKey (u τ M))
def InterpolationFromUnits : Prop := VanishingSetReductionBound → AuxiliaryUnitConstruction → FrobeniusPolynomialInterpolation
def ExistsWronskianGaloisScalar : Prop := ∀ (L : TriBits) (a : ℂ) (e : ℕ), Complex.I ∈ L → a ∈ L → FiniteDimensional ℚ L → 0 < e →
  (∀ σ, Invariant2 L σ → ∃ b, b ^ e = a ∧ σ b = b) → ∃ b ∈ L, b ^ e = a
def PolynomialRootExtraction : Prop := ∀ n, ∃ c, 0 < c ∧ ∀ (δ : SquareMatrix n ℚ) (e N : ℕ), 0 < e → 0 < N → (minpoly ℚ δ).Separable → δ.det ≠ 0 →
  (∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ N → ∃ g : SquareMatrix n ℚ_[l], g ^ e = δ.map Rat.cast) → ∃ P : ℚ[X], aeval δ P ^ e = δ ^ c ∧ IsMultiplicativeOnRoots (minpolyRootSet δ) P
def RootExtractionImplication : Prop := PlaceExistenceHypothesis → VanishingSetReductionBound → ExistsWronskianGaloisScalar → PolynomialRootExtraction
def PadicTorsionExponentBound : Prop := ∀ (n r : ℕ) [Fact r.Prime], ∃ c, 0 < c ∧ ∀ (ζ : SquareMatrix n ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1
def FrobeniusGeneratedPowers : Prop := ∀ (k : TriBits) (c N : ℕ), FiniteDimensional ℚ k → 0 < c → 0 < N → ∃ c', 0 < c' ∧
  ∀ (l : ℕ) (G : Submonoid IsIntegralAutomorph) (E : TriBits), l.Prime → FiniteDimensional ℚ E → (∀ σ, Invariant2 E σ → σ ∈ G) →
    (∀ ρ, Invariant2 k ρ → ∀ σ ∈ G, ρ * σ * ρ⁻¹ ∈ G) → (∀ p (v : RulePiece p), ¬ p ∣ N * l → One v k → v.σ ^ (c * coordWeight c p) ∈ G) →
    ∀ σ, Invariant2 k σ → σ ^ c' ∈ G
def FrobeniusPowersImplication : Prop := PlaceExistenceHypothesis → FrobeniusGeneratedPowers
def PowerVanishingDescent : Prop := ∀ (n m : ℕ) (δ : SquareMatrix n ℚ) (F : Type) [Field F] [CharZero F] (Q : MvPolynomial (Fin n × Fin n) F), 0 < m →
  (minpoly ℚ δ).Separable → densityProperty 3 δ 1 → (∀ j, MvPolynomial.eval (fun i => ((δ ^ (m * j)) i.1 i.2 : F)) Q = 0) →
    ∀ j, MvPolynomial.eval (fun i => ((δ ^ j) i.1 i.2 : F)) Q = 0
def FiniteTorsionRelationLattices : Prop := ∀ n c : ℕ, Set.Finite {R : Set (Fin n → ℤ) | ∃ (p : ℕ) (f : ℚ[X]) (a : Fin n → ℂ), p.Prime ∧ f.natDegree ≤ n ∧
  (∀ b ∈ f.rootSet ℂ, ‖b‖ = 1 ∧ IsIntegral ℤ (p ^ c * b)) ∧ (∀ i, a i ∈ f.rootSet ℂ) ∧ R = {m | IsOfFinOrder (∏ i, a i ^ m i)}}

end PureShimura2.hasTranslationInvariantSize
