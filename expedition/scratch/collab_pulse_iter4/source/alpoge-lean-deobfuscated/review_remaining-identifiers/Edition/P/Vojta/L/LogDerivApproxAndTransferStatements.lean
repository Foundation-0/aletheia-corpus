/- Reading edition
Defines valuation-character data, split-polynomial Hasse derivatives,
controlled-approximation closure, univariate and multi-variable elimination statements,
nonarchimedean character existence, and the reduction statements assembling
logarithmic-derivative transfer on germs.
-/

module
public import P.Vojta.G.GermSizeAndExtensionStatements
public import P.Vojta.V.ValuationExtensionAndJacobianBounds
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix ArithmeticCore.V.Vojta
open ArithmeticCore.V.Main7.SubstMap (subst)
open Fintype (card)

structure ValuationCharData {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (n : ℕ) where
  H : Set Ω
  ch : Ω → Ω
  ne_zero : 0 ∉ H
  unit : ∀ y, O.valuation y = 1 → y ∈ H ∧ O.valuation (ch y) < 1
  mul : ∀ y ∈ H, ∀ y' ∈ H, y * y' ∈ H ∧ O.valuation (ch (y * y') - ch y - ch y') < 1
  inv : ∀ y ∈ H, y⁻¹ ∈ H
  root : ∀ y j, 0 < j → j ≤ n → y ^ j ∈ H → y ∈ H
  integral : ∀ y ∈ H, ch y ∈ O
  nat : ∀ j : ℕ, 0 < j → j ≤ n → O.valuation (j : Ω) = 1

def ValuationCharData.ControlledApprox {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ} (𝒲 : ValuationCharData O n)
    (D : Derivation ℚ Ω Ω) (y : Ω) : Prop := y = 0 ∨ y ∈ 𝒲.H ∧ O.valuation (D y / y - 𝒲.ch y) < 1

def splitPoly {Ω : Type} [Field Ω] {n : ℕ} (a : Ω) (x : Fin n → Ω) : Polynomial Ω :=
  Polynomial.C a * ∏ i, (Polynomial.X - Polynomial.C (x i))

def splitPolyHasseDerivEval {Ω : Type} [Field Ω] {n : ℕ} (a : Ω) (x : Fin n → Ω) (m : ℕ) (i : Fin n) : Ω :=
  (Polynomial.hasseDeriv m (splitPoly a x)).eval (x i)

def elimSizeBound (r a : ℕ) : ℕ := 2 ^ (32 ^ (r + 2) * (Nat.log 2 a + 6))

def ControlledApproxClosureStatement : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (O : ValuationSubring Ω) (n : ℕ) (𝒲 : ValuationCharData O n)
  (D : Derivation ℚ Ω Ω), (∀ y y', 𝒲.ControlledApprox D y → 𝒲.ControlledApprox D y' → 𝒲.ControlledApprox D (y * y') ∧ 𝒲.ControlledApprox D y⁻¹ ∧
    (y + y' ∈ 𝒲.H → O.valuation y ≤ O.valuation (y + y') → 𝒲.ControlledApprox D (y + y'))) ∧
  (∀ y j, 0 < j → j ≤ n → 𝒲.ControlledApprox D (y ^ j) → 𝒲.ControlledApprox D y) ∧
  (∀ y ∈ 𝒲.H, y ∈ O → O.valuation (D y - y * (D y / y - 𝒲.ch y)) < 1) ∧
  ∀ (g : Polynomial Ω) (y : Ω), g ≠ 0 → g.natDegree ≤ n → (∀ k, g.coeff k = 0 ∨ g.coeff k ∈ 𝒲.H) → g.eval y = 0 → y = 0 ∨ y ∈ 𝒲.H

def RootProductDifferentialCongruence : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (O : ValuationSubring Ω) (n m : ℕ) (a ρ : Ω)
  (x : Fin n → Ω) (U : Finset (Fin n)) (l : Fin n), a ≠ 0 → ρ ≠ 0 →
  (∀ k, k ∈ U ↔ O.valuation (x l - x k) ≤ O.valuation ρ) → U.card = m + 1 →
    let η := splitPolyHasseDerivEval a x m l / (a * ρ * ∏ k ∈ Uᶜ, (x l - x k)) - ∑ k ∈ U, (x l - x k) / ρ
    O.valuation η < 1 ∧ ∀ D : Derivation ℚ Ω Ω, D ρ / ρ ∈ O → (∀ k, D (x l - x k) / (x l - x k) ∈ O) → O.valuation (D η) < 1

open Classical in
def LinearFormClusterSumStatement : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (O : ValuationSubring Ω) (N n c : ℕ)
  (𝒲 : ValuationCharData O N) (D : Derivation ℚ Ω Ω) (p : Fin n → Fin c → Ω) (r : Fin c → Ω) (i : Fin n) (j₀ : Fin c),
  (∀ l j, p l j = 0 ∨ p l j ∈ 𝒲.H ∧ D (p l j) / p l j ∈ O) → (∀ j, r j ∈ 𝒲.H ∧ p i j / r j ∈ O) →
  O.valuation (p i j₀ / r j₀) = 1 →
  (∀ α, 𝒲.ControlledApprox D ((∏ l, (1 - ∑ j, MvPolynomial.X j * MvPolynomial.C (p l j)) : MvPolynomial (Fin c) Ω).coeff α)) →
    O.valuation (∑ l with ∀ j, O.valuation ((p l j - p i j) / r j) < 1, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀))) < 1

def RootDifferenceApproxStatement : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (O : ValuationSubring Ω) (N n : ℕ) (𝒲 : ValuationCharData O N)
  (D : Derivation ℚ Ω Ω) (a : Ω) (x : Fin n → Ω), n ≤ N → a ≠ 0 → 𝒲.ControlledApprox D a →
  (∀ (m i : Fin n), 𝒲.ControlledApprox D (splitPolyHasseDerivEval a x m i)) → ∀ i k, 𝒲.ControlledApprox D (x i - x k)

def UnivariateRootDiffTestStatement : Prop := ∀ (Ω γ : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (y : γ → Ω) (b : ℕ)
  (g : Polynomial (MvPolynomial γ ℤ)), 0 < b → UnivariateCoefficientBound b g → ∃ S : Finset (MvPolynomial γ ℤ),
    S.card ≤ (b + 1) ^ 19 ∧ (∀ s ∈ S, Bounded2 (576 * b ^ 9) s) ∧
    ∀ (O : ValuationSubring Ω) (N : ℕ) (𝒲 : ValuationCharData O N) (D : Derivation ℚ Ω Ω), b ≤ N →
      (∀ s ∈ S, 𝒲.ControlledApprox D (MvPolynomial.aeval y s)) → let g' := g.map (MvPolynomial.aeval y).toRingHom
        𝒲.ControlledApprox D g'.leadingCoeff ∧ ∀ x ∈ g'.roots, ∀ x' ∈ g'.roots, 𝒲.ControlledApprox D (x - x')

def SingleVarElimApproxStatement : Prop := ∀ (Ω γ : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (y : Option γ → Ω) (v : Derivation ℚ Ω Ω) (b : ℕ)
  (S : Finset (MvPolynomial (Option γ) ℤ)), 0 < b → v (y none) ≠ 0 → (∀ k, v (y (some k)) = 0) → (∀ s ∈ S, Bounded2 b s) →
  ∃ S' : Finset (MvPolynomial γ ℤ), S'.card ≤ S.card ^ 2 * (2 * b + 1) ^ 19 ∧
    (∀ s ∈ S', Bounded2 (576 * (2 * b) ^ 9) s) ∧ ∀ (O : ValuationSubring Ω) (N : ℕ) (𝒲 : ValuationCharData O N) (D : Derivation ℚ Ω Ω),
      2 * b ≤ N → (∀ P, Bounded2 (2 * b) P → MvPolynomial.aeval y P = 0 ∨ MvPolynomial.aeval y P ∈ 𝒲.H) →
      (∀ s ∈ S', 𝒲.ControlledApprox D (MvPolynomial.aeval (y ∘ some) s)) → ∃ c : Ω, ∀ s ∈ S, 𝒲.ControlledApprox (D + c • v) (MvPolynomial.aeval y s)

def BoundedAlgebraicRelation (a : ℕ) {K γ κ ι : Type} [Field K] (y : γ → K) (t : κ → K) (ξ : ι → K) : Prop :=
  ∀ l, ∃ G : MvPolynomial (γ ⊕ Option κ) ℤ, Bounded2 a G ∧ subst y G ≠ 0 ∧
    MvPolynomial.aeval (Sum.elim y fun o : Option κ => o.elim (ξ l) t) G = 0

def DualDerivationAlgIndepStatement : Prop := ∀ (K κ : Type) [Field K] [CharZero K] (t : κ → K) (v : κ → Derivation ℚ K K)
  (P : MvPolynomial κ K), (∀ i k, v i (t k) = 0 ↔ i ≠ k) → (∀ i α, v i (P.coeff α) = 0) → MvPolynomial.eval t P = 0 → P = 0

def MultiVarElimApproxStatement : Prop := ∀ (Ω γ ι : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Fintype ι] (r a : ℕ) (y : γ → Ω)
  (t : Fin r → Ω) (ξ : ι → Ω) (v : Fin r → Derivation ℚ Ω Ω), card ι ≤ a → (∀ i k, v i (t k) = 0 ↔ i ≠ k) →
  (∀ i k, v i (y k) = 0) → BoundedAlgebraicRelation a y t ξ → ∃ S : Finset (MvPolynomial γ ℤ), S.card ≤ elimSizeBound r a ∧
    (∀ s ∈ S, Bounded2 (elimSizeBound r a) s) ∧ ∀ (O : ValuationSubring Ω) (𝒲 : ValuationCharData O (elimSizeBound r a))
      (D : Derivation ℚ Ω Ω), (∀ P, Bounded2 (elimSizeBound r a) P →
        MvPolynomial.aeval (Sum.elim y t) P = 0 ∨ MvPolynomial.aeval (Sum.elim y t) P ∈ 𝒲.H) →
      (∀ s ∈ S, 𝒲.ControlledApprox D (MvPolynomial.aeval y s)) → ∃ c : Fin r → Ω, ∀ l, 𝒲.ControlledApprox (D + ∑ i, c i • v i) (ξ l)

def NonarchValuationCharStatement : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [CharZero F] (z : RationalPoint2 K F) (n q : ℕ) (ρ : ℚ)
  (w : AbsoluteValue F ℝ), Main7.InvMemOfValNeZero z → q.Prime → n < q → IsNonarchimedean w → w q < 1 → w ρ ≤ 1 →
    ∃ (O : ValuationSubring (AlgebraicClosure K)) (𝒲 : ValuationCharData O n), (∀ y, ∃ e : ℚ, 𝒲.ch y = e) ∧ ∀ f ∈ z.A,
      let f' := algebraMap K (AlgebraicClosure K) f
      (w (z.val f) ≤ 1 ↔ f' ∈ O) ∧ (w (z.val f) < 1 ↔ O.valuation f' < 1) ∧
        ∀ e : ℤ, w (z.val f) = w q ^ e → f' ∈ 𝒲.H ∧ 𝒲.ch f' = (ρ * e : ℚ)

def Germ.canTransfer {F : Type} [Field F] (𝒢 : Germ F) (n M : ℕ) {ι μ κ β : Type} [Fintype κ] [Fintype β] (ξ : ι → 𝒢.K)
    (f : μ → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  ∀ (w : AbsoluteValue F ℝ) (C : β → ℚ), let a := fun l => ((Rat.cast ∘ C) ᵥ* 𝒢.derivationEvalMatrix u f) l / 𝒢.z.val (f l)
    let b := fun (C' : κ → F) l => (C' ᵥ* 𝒢.derivationEvalMatrix v ξ + (Rat.cast ∘ C) ᵥ* 𝒢.derivationEvalMatrix u ξ) l / 𝒢.z.val (ξ l)
    (∀ d : ℕ, (∀ j : ℕ, j ≠ 0 → 1 ≤ w j * j ^ d) → (∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ M ^ (d + 1)) ∧
    ∀ q : ℕ, q.Prime → n < q → IsNonarchimedean w → w q < 1 → ((∀ l, w (a l) ≤ 1) → ∃ C', ∀ l, w (b C' l) ≤ 1) ∧
      ∀ ρ : ℚ, w (q * ρ) ≤ 1 → (∀ l, ∃ e : ℤ, w (𝒢.z.val (f l)) = w q ^ e ∧ w (a l - ρ * e) ≤ 1) →
        ∃ C', ∀ l, w (q * b C' l) ≤ 1 ∧ ∀ e : ℤ, w (𝒢.z.val (ξ l)) = w q ^ e → w (q * (b C' l - ρ * e)) < 1

def GermLogDerivTransferStatement : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a a' X L r : ℕ) (ι γ β : Type) [Fintype ι]
  [Fintype γ] [Fintype β] (ξ : ι → 𝒢.K) (y : γ → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K)
  (u : β → Derivation ℚ 𝒢.K 𝒢.K), elimSizeBound r a ^ 2 ≤ a' → 𝒢.s ≤ a → 𝒢.Admissible4 a' X L 6 → 𝒢.NonexceptionalSUnitValuationBound a X L ξ →
  𝒢.CompleteDerivationFrame X L v u → card γ ≤ a → (∀ k, 𝒢.weightedSimplex X L (y k) ∧ ∃ c : ℚ, 𝒢.z.val (y k) = c) →
  (∀ k, ∃ c : ℚ, 𝒢.z.val (ξ (I k)) = c) → (∀ i k, v i (y k) = 0) → logJacobianDet v (ξ ∘ I) ≠ 0 →
  LinearIndependent F (𝒢.derivationEvalMatrix u y).row → BoundedAlgebraicRelation a y (ξ ∘ I) ξ →
    ∃ (N : ℕ) (τ : Fin N → MvPolynomial γ ℤ), let f := fun l => MvPolynomial.aeval y (τ l)
      (∀ l, Bounded2 (elimSizeBound r a) (τ l)) ∧ 𝒢.NonexceptionalSUnitValuationBound (2 * elimSizeBound r a) X (L + endpointCutWeight a' 1) f ∧
        LinearIndependent F (𝒢.derivationEvalMatrix u f).row ∧ 𝒢.canTransfer a' (X ^ size (L + endpointCutWeight a' 6)) ξ f v u

def ResidueSumStatement : Prop := ControlledApproxClosureStatement → LinearFormClusterSumStatement
def RootDiffApproxReduction : Prop := ControlledApproxClosureStatement → RootProductDifferentialCongruence → RootDifferenceApproxStatement
def SingleVarElimReduction : Prop := ControlledApproxClosureStatement → UnivariateRootDiffTestStatement → SingleVarElimApproxStatement
def DerivationLiftStatement : Prop := DualDerivationAlgIndepStatement → UnivariateRootDiffTestStatement → SingleVarElimApproxStatement → MultiVarElimApproxStatement
def GermTransferAssemblyReduction : Prop := TensorValuationExtension.DerivationStatement → ValuationAdaptedLogJacobian → GermBasicProperties → PerturbationStabilityStatement → DualFrameNormalization → IntegralValueAbsBound →
  MultiVarElimApproxStatement → NonarchValuationCharStatement → GermLogDerivTransferStatement

end ArithmeticCore.V.AtlasAssembly
