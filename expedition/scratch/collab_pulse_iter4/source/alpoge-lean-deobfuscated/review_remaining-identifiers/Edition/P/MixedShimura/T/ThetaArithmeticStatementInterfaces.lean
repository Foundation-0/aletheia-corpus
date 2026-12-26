/- Reading edition
Defines valuation-based height comparisons and states, as propositions, theta
nonvanishing, dyadic relations, Galois transport, translation bounds, isogeny existence
and field growth used elsewhere as hypotheses.
-/

import P.MixedShimura.T.ThetaHeightAndDependencePrinciples
import P.MixedShimura.M.MixedSiegelJacobiWeaklySpecialFramework

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField MixedShimura2.Special2
open ThetaMatrixArithmetic (hIdem4 logDeriv2 normSq2 augmentedCoords survives twistedTranslate thetaChar ArithmeticCompatibleForms Std riemannQuarticRelation cellsFromWires IsRat queryKey realMatrix IntLatticeEnd Small2)

def RulePiece {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (t : Γ) : Prop :=
  1 ≤ t ∧ ∀ a b, ν (a + b) ≤ t * max (ν a) (ν b)
def supCoordinateValuation {Γ κ : Type} [LinearOrderedCommGroupWithZero Γ] [Fintype κ] (ν : ℂ →*₀ Γ) (x : κ → ℂ) : Γ :=
  Finset.univ.sup fun i => ν (x i)
def flagWeightsSatisfy {κ : Type} (x : κ → ℂ) : Prop := ∀ i, IsAlgebraic ℚ (x i)
def Le {κ κ' : Type} [Fintype κ] [Fintype κ'] (e : ℕ) (x : κ → ℂ) (y : κ' → ℂ) : Prop :=
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, RulePiece ν t → supCoordinateValuation ν x ≤ t ^ e * supCoordinateValuation ν y
def firstRadius {κ : Type} (k : ComplexSubfield) (x : κ → ℂ) : Prop := ∀ i j, x i / x j ∈ k
def IsTrivialOn (k : ComplexSubfield) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a

def HeightAxioms : Prop := (∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ) (y : κ' → ℂ) (e : ℕ), Le e x y →
    (flagWeightsSatisfy y → flagWeightsSatisfy x) ∧ (HasBoundedAnnihilatingPolynomial y → x ≠ 0 → HasBoundedAnnihilatingPolynomial x ∧ projectiveHeight x ≤ projectiveHeight y + e)) ∧
  (∀ (κ : Type) [Fintype κ] (x : κ → ℂ), HasBoundedAnnihilatingPolynomial x → (∀ s : ℂ, s ≠ 0 → HasBoundedAnnihilatingPolynomial (s • x) ∧ projectiveHeight (s • x) = projectiveHeight x) ∧
    ∀ n : ℕ, HasBoundedAnnihilatingPolynomial (x ^ n) ∧ projectiveHeight (x ^ n) = n * projectiveHeight x) ∧
  ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ) (y : κ' → ℂ), HasBoundedAnnihilatingPolynomial x → HasBoundedAnnihilatingPolynomial y →
    HasBoundedAnnihilatingPolynomial (fun p : κ × κ' => x p.1 * y p.2) ∧ projectiveHeight (fun p : κ × κ' => x p.1 * y p.2) = projectiveHeight x + projectiveHeight y

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def arithmeticSubgroup (θ : (ι → ℝ) → ℂ) : Prop := ∀ P, ∃ c, θ (P + cellsFromWires c) ≠ 0
def translatedThetaQuadraticTerm {r : ℕ} (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (v : Matrix ι (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℂ)
    (a : (ι → ℤ) × (Fin r → ℤ)) : ℂ :=
  twistedTranslate E (survives N a.1) θ (v *ᵥ augmentedCoords a.2) * exp ((fun j => (a.2 j : ℂ)) ⬝ᵥ S *ᵥ fun j => (a.2 j : ℂ))
def thetaCoordAt : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g (H n r : ℕ) v S c₀,
  thetaChar E J θ → riemannQuarticRelation g E θ → arithmeticSubgroup θ → 0 < H → 0 < n → valClosure E θ (4 * H) 0 c₀ ≠ 0 →
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, RulePiece ν t →
    let ψ := fun a => supCoordinateValuation ν fun c : ι → Fin (4 * H) =>
      translatedThetaQuadraticTerm E θ (4 * H * n) v S (a + (fun i => ((n * c i : ℕ) : ℤ), 0)) / valClosure E θ (4 * H) 0 c₀
    BoxRow (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) (2 * H) (t ^ 2 ^ Fintype.card ι * supCoordinateValuation ν ![1, 1 / 2] ^ g)
      (supCoordinateValuation ν (coordinateRatio (valClosure E θ (4 * H) 0))) (fun a => ν (translatedThetaQuadraticTerm E θ (4 * H * n) v S a / valClosure E θ (4 * H) 0 c₀)) ψ ∧ ∀ a, ψ a ≠ 0
def ThetaNonvanishing4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g, thetaChar E J θ → riemannQuarticRelation g E θ → arithmeticSubgroup θ
def ParallelogramFromHypotheses : Prop := GlobalSections2 → HeightAxioms → HasPairedFlagTransfer → thetaCoordAt → ThetaNonvanishing4 → hNPos4

def ThetaSiegelLemma : Prop := ∀ (K : ComplexSubfield) [NumberField K] [IsGalois ℚ K] (T G R C : Type) [AddCommGroup T] [Finite T] [Group G]
  [Finite G] [Fintype R] [DistribMulAction G T] (s : G →* (K ≃ₐ[ℚ] K)) (S₀ : AddSubgroup T) (w : T) (n ν d ρ : ℕ)
  (π : C → T) (Φ : R → C → K) (η ε : ℝ) (y : Fin (2 * ρ + 1) → R),
  (∀ γ : G, ∀ x ∈ S₀, γ • x ∈ S₀) → 2 ^ n • w ∈ S₀ → Nat.card {x : T // 2 • x = 0} ≤ ν →
  Module.finrank ℚ K ≤ d * Nat.card s.range → 0 ≤ η → 0 < ε → (∀ b, projectiveHeight (fun a => (Φ a b : ℂ)) ≤ η) →
  (∀ γ : G, ∃ (p : R ≃ R) (f : C ≃ C) (c : C → ℂ), ∀ b, c b ≠ 0 ∧ π (f b) = γ • π b ∧
    ∀ a, (s γ (Φ a b) : ℂ) = c b * Φ (p a) (f b)) →
  (∀ (a : Fin (2 * ρ + 1) → R) (ξ : Fin (2 * ρ + 1) → ℂ) (b : C) (j : ℤ),
    (∀ b', π b' - (π b - j • w) ∈ S₀ → ∑ i, ξ i * Φ (a i) b' = 0) →
      ‖∑ i, ξ i * Φ (a i) b‖ ≤ ε * ((∑ i, ‖ξ i‖) * ⨆ a, ‖(Φ a b : ℂ)‖)) →
  (∃ P : Finset C, P.card ≤ ρ ∧ ∀ b, π b ∈ S₀ → ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y i) b : ℂ) = c * Φ (y i) p) →
  2 * ν * d * (η + Real.log (2 * ρ + 1)) < -Real.log ε →
  ∃ ξ : Fin (2 * ρ + 1) → ℂ, ξ ≠ 0 ∧ ∀ b (j : ℤ), π b - j • w ∈ S₀ → ∑ i, ξ i * Φ (y i) b = 0
def IsGoodPlace2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : ComplexSubfield) [NumberField k]
  (η : ℝ) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℤ), thetaChar E J θ → 0 < N' → 1 ≤ η → 60 * R * normSq2 E J w ≤ 1 →
  (∀ σ, IsTrivialOn k σ → ∀ N, 0 < N → ∃ (u : _) (b : ι → ℤ), ThetaLineGaloisCompatibility E θ N σ u w (N' • b)) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → HasBoundedAnnihilatingPolynomial (valClosure E θ N ((t : ℝ) • w)) ∧ projectiveHeight (valClosure E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp η * ‖twistedTranslate E (survives N' a) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a : ι → ℤ, ∑ i, ξ i * twistedTranslate E (survives N' (y i)) θ (((j : ℝ) / 2 ^ n) • w + augmentedCoords (N' • a)) = 0
def ThetaStructureProperties : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ, thetaChar E J θ →
  (∀ N (σ : ℂ ≃+* ℂ) u w c, 0 < N → ThetaLineGaloisCompatibility E θ N σ u w c → ∀ (q : ℤ) (l : ι → ℤ),
    ThetaLineGaloisCompatibility E θ N σ u ((q : ℝ) • w + augmentedCoords l) (q • c + (u *ᵥ l - l))) ∧
  (arithmeticSubgroup θ → ∀ (W : Submodule ℝ (ι → ℝ)) (L : ℕ), IsRat W → W ≠ ⊥ → ∃ y : Fin L → ι → ℤ, ∀ ξ : Fin L → ℂ,
    (∀ x ∈ W, ∑ i, ξ i * twistedTranslate E (survives (2 * L) (y i)) θ x = 0) → ξ = 0) ∧
  ∀ w, ∃ W, IsLeast (ThetaMatrixArithmetic.rationalInvariantSubspaces J w) W
def GaloisTransportAlongLattice {r : ℕ} (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (k : ComplexSubfield) (v : Matrix ι (Fin r) ℝ) : Prop :=
  ∀ σ, IsTrivialOn k σ → ∀ N, 0 < N → ∀ n, ∃ u c, ThetaLineGaloisCompatibility E θ N σ u (v *ᵥ augmentedCoords n) c
def IsTranslationBound {r : ℕ} {κ : Type} {R : Type} [Ring R] (v : Matrix κ (Fin r) R) (Y : ℝ) : Prop := ∀ n : Fin r → ℤ,
  (∃ (e : ℕ) (a : κ → ℤ), 0 < e ∧ e • (v *ᵥ fun j => (n j : R)) = fun i => (a i : R)) → ∃ q : ℤ, q ≠ 0 ∧
    q • n ∈ Submodule.span ℤ {b : Fin r → ℤ | (∀ j, |(b j : ℝ)| ≤ Y) ∧ ∃ (e : ℕ) (a : κ → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
      e • (v *ᵥ fun j => (b j : R)) = fun i => (a i : R)}
def BoundedWeightEigenbasis : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M r : ℕ), 4 ∣ M → 0 < M → ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ g
  (k : ComplexSubfield) [NumberField k] (X : ℝ) (v : Matrix ι (Fin r) ℝ), thetaChar E J θ → riemannQuarticRelation g E θ → g ≤ Fintype.card ι → Std E →
  Module.finrank ℚ k ≤ X → (∀ i j, |J i j| ≤ X) → HasBoundedAnnihilatingPolynomial (valClosure E θ M 0) → projectiveHeight (valClosure E θ M 0) ≤ X →
  (∀ j, HasBoundedAnnihilatingPolynomial (valClosure E θ M (vᵀ j)) ∧ projectiveHeight (valClosure E θ M (vᵀ j)) ≤ X) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp X * ‖valClosure E θ M P a‖) → GaloisTransportAlongLattice E θ k v → IsTranslationBound v ((X + 2) ^ c)
def TranslationBoundForExponentials : Prop := ∀ r : ℕ, ∃ c : ℕ, ∀ (k : ComplexSubfield) [NumberField k] (X : ℝ) (z : Fin r → ℂ), Module.finrank ℚ k ≤ X →
  (∀ j, Siegel2.ex (z j) ∈ k ∧ projectiveHeight ![1, Siegel2.ex (z j)] ≤ X) → IsTranslationBound (replicateRow Unit z) ((X + 2) ^ c)

def rowSchedule (κ : Type) [DecidableEq κ] {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × κ) (ι × κ) R :=
  blockDiagonal fun _ => A
def EquivariantBasisChanges {κ : Type} [Fintype κ] [DecidableEq κ] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (A : Matrix (ι × κ) (ι × κ) ℤ)
    (D : ℕ) : Prop := 0 < D ∧ Aᵀ * rowSchedule κ E * A = ((D : ℤ) ^ 2) • rowSchedule κ E ∧ queryKey A ∈ IntLatticeEnd (rowSchedule κ J)
def ThetaProductExpansion (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
  (A : Matrix (ι × κ) (ι × κ) ℤ) (D : ℕ), EquivariantBasisChanges E J A D → ∃ s : ℂ, s ≠ 0 ∧ ∀ M : ℕ, 0 < M → ∀ c : ι × κ → ℤ,
    ∃ (ζ : (ι × κ → Fin (2 * D)) → ℂ) (x : (ι × κ → Fin (2 * D)) → ι × κ → ℤ),
      (∀ m, ζ m ^ (2 * (2 * D ^ 2 * M) ^ 2) = 1) ∧ ∀ y : ι × κ → ℝ,
      s * ∏ j, twistedTranslate E (survives M fun i => c (i, j)) θ (fun i => ((D : ℝ)⁻¹ • realMatrix (queryKey A) *ᵥ y) (i, j)) =
        ∑ m, ζ m * ∏ j, twistedTranslate E (survives (2 * D ^ 2 * M) fun i => x m (i, j)) θ fun i => y (i, j)
def ThetaSymmetry : Prop := ModularTransformationAxioms ∧ ∀ g, ∀ τ ∈ Siegel2.siegelProof g, ThetaProductExpansion (-J (Fin g) ℤ) (-Siegel2.hcLe2 τ) (Siegel2.ThetaAndLieBounds.realOrder τ)
def upperRightBlock {R : Type} (A : Matrix (ι × Fin 2) (ι × Fin 2) R) : Matrix ι ι R := of fun i j => A (i, 0) (j, 1)
def BoundedBasisChangeSpanning : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ m c : ℕ, ∀ (E : Matrix ι ι ℤ) J (X : ℝ), ArithmeticCompatibleForms E J → Std E →
  0 ≤ X → Small2 (IntLatticeEnd J) X → ∃ (A : Fin m → Matrix (ι × Fin 2) (ι × Fin 2) ℤ) (D : Fin m → ℕ),
    (∀ l, EquivariantBasisChanges E J (A l) (D l) ∧ (D l : ℝ) ≤ (X + 2) ^ c ∧ queryKey (upperRightBlock (A l)) ∈ IntLatticeEnd J ∧ ∀ p q, |(A l p q : ℝ)| ≤ (X + 2) ^ c) ∧
      IntLatticeEnd J ⊆ Submodule.span ℚ (Set.range fun l => queryKey (upperRightBlock (A l)))
def MixedArithmeticStatement : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ A (D M : ℕ) (p : ι → ℝ) (k : ComplexSubfield),
  thetaChar E J θ → arithmeticSubgroup θ → ThetaProductExpansion E J θ → EquivariantBasisChanges E J A D → 0 < M → 2 ∣ M → let N := 2 * D ^ 2 * M
  let p' := (D : ℝ)⁻¹ • realMatrix (queryKey (upperRightBlock A)) *ᵥ p
  (HasBoundedAnnihilatingPolynomial (valClosure E θ N p) → HasBoundedAnnihilatingPolynomial (valClosure E θ N 0) → HasBoundedAnnihilatingPolynomial (valClosure E θ M p') ∧
    projectiveHeight (valClosure E θ M p') ≤ projectiveHeight (valClosure E θ N p) + projectiveHeight (valClosure E θ N 0) + (2 * D) ^ (2 * Fintype.card ι)) ∧
  (Siegel2.ex (1 / (2 * N ^ 2 : ℕ)) ∈ k → firstRadius k (valClosure E θ N p) → firstRadius k (valClosure E θ N 0) → firstRadius k (valClosure E θ M p'))
def HeightTransfer4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : ComplexSubfield) [NumberField k]
  (w : ι → ℝ) (N : ℕ), thetaChar E J θ → 0 < N → (∀ σ, IsTrivialOn k σ → ∃ u b, ThetaLineGaloisCompatibility E θ N σ u w b) → ∃ k' : ComplexSubfield,
    FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ firstRadius k' (valClosure E θ N w)
def IsogenyExistenceStatement : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (r : ℕ), ∃ c : ℕ,
  ∀ (E : Matrix ι ι ℤ) J (U : Submodule ℚ (Matrix ι (Fin r) ℚ)) (D₁ D₂ : Matrix (Fin r) κ ℤ) (X : ℕ), ArithmeticCompatibleForms E J → Std E →
  SpannedByBounded U X → (∀ w ∈ U, J * MixedShimura2.realMatrix w ∈ baseChangeSubmodule ℝ U) → (∀ i j, |D₁ i j| ≤ X ∧ |D₂ i j| ≤ X) → D₂ * D₁ᵀ = 0 →
  (∀ w ∈ U, ∀ w' ∈ U, (wᵀ * queryKey E * w' * (D₁ * D₁ᵀ - D₂ * D₂ᵀ).map Int.cast).trace = 0) →
  ∃ A D, EquivariantBasisChanges E J A D ∧ D ≤ (X + 2) ^ c ∧ ∀ w ∈ baseChangeSubmodule ℝ U,
    (D : ℝ)⁻¹ • realMatrix (queryKey A) *ᵥ (fun p => (w * D₁.map (Int.cast : ℤ → ℝ)) p.1 p.2) =
      fun p => (w * D₂.map (Int.cast : ℤ → ℝ)) p.1 p.2
def RationalRelationApproximation : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∃ c : ℕ, ∀ (X : ℕ) (𝒮 : Set (Matrix m n ℤ)) (x : Matrix m n ℂ),
  (∀ i j, |(x i j).re| ≤ X) → (∀ a ∈ 𝒮, (∀ i j, |a i j| ≤ X) ∧ ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X ∧
    e * ∑ i, ∑ j, a i j * x i j = z) →
  ∃ (q : ℕ) (z : Matrix m n ℤ) (U : Submodule ℚ (Matrix m n ℚ)), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |z i j| ≤ (X + 2) ^ c) ∧
    SpannedByBounded U ((X + 2) ^ c) ∧ (∀ w, w ∈ U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0) ∧
    (∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * (x i j + z i j / q) = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (w : Matrix m n K), w ∈ baseChangeSubmodule K U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0

end MixedShimura2.MixedArithmeticBounds
