/- Reading edition
Defines normalized projective heights and formulates estimates for theta translates,
quadratic forms, Galois determinants, and linear dependence on dyadic grids.
-/

import P.Siegel.D.DyadicThetaDependenceHypotheses
import P.MixedShimura.P.PlaceCountsAndSpecialHeights

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex NumberField
open ThetaMatrixArithmetic (hIdem4 logDeriv2 normSq2 augmentedCoords survives twistedTranslate thetaChar IsHolomorphicAtIdentity riemannQuarticRelation cellsFromWires rationalInvariantSubspaces Dual)

section
variable {κ : Type} [Fintype κ]
def HasProjectiveHeight (v : κ → ℂ) (t : ℝ) : Prop := ∃ (K : ComplexSubfield) (_ : NumberField K) (x : κ → K) (s : ℂ), s ≠ 0 ∧ x ≠ 0 ∧
  (∀ i, v i = s * x i) ∧ Height.logHeight x = t * Module.finrank ℚ K
def HasBoundedAnnihilatingPolynomial (v : κ → ℂ) : Prop := ∃ t, HasProjectiveHeight v t
def projectiveHeight (v : κ → ℂ) : ℝ := sInf {t | HasProjectiveHeight v t}
end
def GlobalSections2 : Prop := (∀ (κ : Type) [Fintype κ] (v : κ → ℂ), (∀ t, HasProjectiveHeight v t → projectiveHeight v = t ∧ 0 ≤ t) ∧
    (HasBoundedAnnihilatingPolynomial v ↔ v ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (v i / v j)) ∧ (∀ σ : ℂ ≃+* ℂ, projectiveHeight (fun i => σ (v i)) = projectiveHeight v) ∧
    ∀ (k : ComplexSubfield) [NumberField k] (y : κ × κ → k), v ≠ 0 → (∀ i, (y i : ℂ) = coordinateRatio v i) →
      projectiveHeight v ≤ ht y ∧ ht y ≤ Fintype.card κ ^ 2 * projectiveHeight v) ∧
  ∀ (K : ComplexSubfield) [NumberField K] (ι : Type) [Fintype ι] (κ : ι → Type) [∀ i, Fintype (κ i)] (x : ∀ i, κ i → K) (a : ι → ℤ)
    (c : ℝ), (∀ i, x i ≠ 0) → (∀ v : AbsoluteValue K ℝ, ∑ i, a i * Real.log (⨆ j, v (x i j)) ≤ c) →
    (∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∑ i, a i * Real.log (⨆ j, v (x i j)) ≤ 0) →
      ∑ i, a i * projectiveHeight (fun j => (x i j : ℂ)) ≤ c

structure BoxRow {𝔸 Λ Γ : Type} [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
    (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ) : Prop where
  one : 1 ≤ K ∧ 1 ≤ lam
  even : ∀ a, φ (-a) = φ a
  exists_complex_compatible_form : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m, φ a * φ b * φ c * φ d ≤
    K * (φ (a + y + H • j m) * φ (b + y + H • j m) * φ (c + y + H • j m) * φ (d + y + H • j m))
  le : ∀ a m, φ (a + j m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + j m) = ψ a
  up : ψ 0 ≤ lam
  cls : ∀ m, ∃ m', 1 ≤ lam * φ (j (m + (2 : ℤ) • m'))
def HasPairedFlagTransfer : Prop := ∃ e : ℕ, ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), BoxRow j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def valClosure (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (P : ι → ℝ) (a : ι → Fin N) : ℂ :=
  twistedTranslate E (survives N fun i => ((a i : ℕ) : ℤ)) θ P
def hPos13 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g, thetaChar E J θ → riemannQuarticRelation g E θ →
  (∀ P, ∃ c, twistedTranslate E (cellsFromWires c) θ P ≠ 0) ∧ ∀ (M : ℕ) (b : ℝ), 4 ∣ M → 0 < M → 1 ≤ b →
    (∀ a a', valClosure E θ M 0 a ≠ 0 → ‖valClosure E θ M 0 a'‖ ≤ b * ‖valClosure E θ M 0 a‖) →
    ∀ P x, ∃ c, ‖θ x‖ ≤ (2 ^ Fintype.card ι * b) ^ 100 * ‖twistedTranslate E (cellsFromWires c) θ P‖
def hNPos4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ), 4 ∣ M → 0 < M → ∃ c : ℝ, ∀ (E : Matrix ι ι ℤ) J θ g,
  thetaChar E J θ → riemannQuarticRelation g E θ → g ≤ Fintype.card ι → HasBoundedAnnihilatingPolynomial (valClosure E θ M 0) → ∃ 𝒜 : Submodule ℚ (ι → ℝ),
    (∀ P, P ∈ 𝒜 ↔ HasBoundedAnnihilatingPolynomial (valClosure E θ M P)) ∧ (∀ a, augmentedCoords a ∈ 𝒜) ∧ ∀ P ∈ 𝒜, (∀ N, 0 < N → M ∣ N → HasBoundedAnnihilatingPolynomial (valClosure E θ N P) ∧
      projectiveHeight (valClosure E θ N P) ≤ projectiveHeight (valClosure E θ M P) + c * (projectiveHeight (valClosure E θ M 0) + 1)) ∧ ∀ Q ∈ 𝒜,
      |projectiveHeight (valClosure E θ M (P + Q)) + projectiveHeight (valClosure E θ M (P - Q)) - 2 * projectiveHeight (valClosure E θ M P) - 2 * projectiveHeight (valClosure E θ M Q)| ≤
        c * (projectiveHeight (valClosure E θ M 0) + 1)
def ApproximateQuadraticFormPrinciple : Prop := ∀ (A : Type) [AddCommGroup A] [Module ℚ A] (h : A → ℝ) (C : ℝ), (∀ x, 0 ≤ h x) →
  (∀ x y, |h (x + y) + h (x - y) - 2 * h x - 2 * h y| ≤ C) → ∃ B : A →ₗ[ℚ] A →ₗ[ℚ] ℝ, (∀ x y, B x y = B y x) ∧
    ∀ x, 0 ≤ B x x ∧ |B x x - h x| ≤ C
def ModularTransformationAxioms : Prop := ∀ g (A : Siegel2.MatrixFamily g ℤ) (D : ℕ), 0 < D → Aᵀ * J (Fin g) ℤ * A = ((D : ℤ) ^ 2) • J (Fin g) ℤ →
  ∀ τ ∈ Siegel2.siegelProof g, ∀ τ' ∈ Siegel2.siegelProof g, Siegel2.toR (Siegel2.intToRat A) * Siegel2.hcLe2 τ = Siegel2.hcLe2 τ' * Siegel2.toR (Siegel2.intToRat A) →
  ∃ (s : ℂ) (n : (Siegel2.SymplecticIndex g → Fin (2 * D)) → ℤ) (x : (Siegel2.SymplecticIndex g → Fin (2 * D)) → Siegel2.SymplecticIndex g → ℤ), s ≠ 0 ∧ ∀ y,
    s * Siegel2.ThetaAndLieBounds.realOrder τ' ((D : ℝ)⁻¹ • Siegel2.toR (Siegel2.intToRat A) *ᵥ y) =
      ∑ m, hIdem4 (n m / (8 * D ^ 4)) * twistedTranslate (-J (Fin g) ℤ) (survives (2 * D ^ 2) (x m)) (Siegel2.ThetaAndLieBounds.realOrder τ) y
def hSmulUnit : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒜 : Submodule ℚ (ι → ℝ)) (B : 𝒜 →ₗ[ℚ] 𝒜 →ₗ[ℚ] ℝ)
  (f f' : 𝒜 →ₗ[ℚ] 𝒜) (φ φ' : Matrix ι ι ℚ) (Q : Matrix ι ι ℝ), (∀ x y, B x y = B y x) → (∀ x, 0 ≤ B x x) →
  (∀ x, (f x : ι → ℝ) = ThetaMatrixArithmetic.realMatrix φ *ᵥ x ∧ (f' x : ι → ℝ) = ThetaMatrixArithmetic.realMatrix φ' *ᵥ x) → (∀ x y, B x (f y) = B (f' x) y) →
  Q.PosDef → (ThetaMatrixArithmetic.realMatrix φ)ᵀ * Q = Q * ThetaMatrixArithmetic.realMatrix φ' → ∀ x, B (f x) (f x) ≤ ((φ' * φ).trace : ℚ) * B x x
def CanonicalThetaHeightBounds : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∃ c : ℝ, ∀ τ ∈ Siegel2.siegelProof g, HasBoundedAnnihilatingPolynomial (Siegel2.thetaConstantAtLevel M τ) →
  ∃ (𝒜 : Submodule ℚ (Siegel2.SymplecticIndex g → ℝ)) (B : 𝒜 →ₗ[ℚ] 𝒜 →ₗ[ℚ] ℝ), (∀ P, P ∈ 𝒜 ↔ HasBoundedAnnihilatingPolynomial (thetaAtLevel M τ P)) ∧ (∀ x y, B x y = B y x) ∧
    (∀ a, ∃ h : augmentedCoords a ∈ 𝒜, B ⟨_, h⟩ ⟨_, h⟩ = 0) ∧ ∀ x : 𝒜, 0 ≤ B x x ∧ B x x ≤ projectiveHeight (thetaAtLevel M τ x) + c * (projectiveHeight (Siegel2.thetaConstantAtLevel M τ) + 1) ∧
      (∀ N, 0 < N → M ∣ N → HasBoundedAnnihilatingPolynomial (thetaAtLevel N τ x) ∧ projectiveHeight (thetaAtLevel N τ x) ≤ B x x + c * (projectiveHeight (Siegel2.thetaConstantAtLevel M τ) + 1)) ∧
      ∀ φ : Siegel2.MatrixFamily g ℤ, Siegel2.hcLe2 τ * Siegel2.toR (Siegel2.intToRat φ) = Siegel2.toR (Siegel2.intToRat φ) * Siegel2.hcLe2 τ → ∃ y : 𝒜,
        (y : Siegel2.SymplecticIndex g → ℝ) = Siegel2.toR (Siegel2.intToRat φ) *ᵥ x ∧ B y y ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * B x x

def hMulBound6 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J (f : (ι → ℝ) → ℂ) (β a : ℝ) (q w : ι → ℝ) (R : ℕ),
  IsHolomorphicAtIdentity E J f → (∀ x, ‖f x‖ ≤ β) → 0 ≤ normSq2 E J w → 60 * R * normSq2 E J w ≤ 1 →
  (∀ j : ℤ, |a + j| ≤ R → f (q + (a + j) • w) = 0) → ∀ t : ℝ, |t| ≤ R → ‖f (q + t • w)‖ ≤ β * Real.exp (-(R / 2))
def BinaryPolynomial2 : Prop := ∀ (K : ComplexSubfield) [NumberField K] [IsGalois ℚ K] (G R : Type) [Group G] [Fintype G] [Fintype R]
  (s : G →* (K ≃ₐ[ℚ] K)) (d r : ℕ) (x : Fin r → R → K) (A : Matrix (Fin r) (Fin r) K) (η : ℝ) (γ : G → ℝ),
  Module.finrank ℚ K ≤ d * Nat.card s.range → A.det ≠ 0 → 0 ≤ η →
  (∀ i j (v : AbsoluteValue K ℝ), v (A i j) ≤ ⨆ a, v (x j a)) → (∀ j, projectiveHeight (fun a => (x j a : ℂ)) ≤ η) →
  (∀ σ, ‖(s σ A.det : ℂ)‖ ≤ r ^ r * Real.exp (-γ σ) * ∏ j, ⨆ a, ‖(s σ (x j a) : ℂ)‖) →
    ∑ σ, γ σ ≤ d * Nat.card G * (r * (η + Real.log r))
def ThetaLineGaloisCompatibility (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) (w : ι → ℝ) (c : ι → ℤ) : Prop :=
  (∀ j : ℤ, ∃ s : ℂ, ∀ a, σ (twistedTranslate E (survives N a) θ (((j : ℝ) / N) • w)) =
    s * twistedTranslate E (survives N (u *ᵥ a)) θ (((j : ℝ) / N) • (w + augmentedCoords c))) ∧
  ∀ a b, σ (hIdem4 (logDeriv2 E (survives N a) (survives N b) / 2)) = hIdem4 (logDeriv2 E (survives N (u *ᵥ a)) (survives N (u *ᵥ b)) / 2)
def hErrorNonneg2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : ComplexSubfield) [NumberField k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℝ), thetaChar E J θ → 0 < N' → 1 ≤ η →
  (∀ a : ι → ℤ, N' • a ∈ L) → (∀ i, Dual E L (y i)) → 60 * R * normSq2 E J w ≤ 1 →
  (∀ σ : ℂ ≃+* ℂ, (∀ x ∈ k, σ x = x) → ∀ N, 0 < N → ∃ u, ∃ b ∈ L, ThetaLineGaloisCompatibility E θ N σ u w b ∧ ∀ a ∈ L, u *ᵥ a ∈ L) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → HasBoundedAnnihilatingPolynomial (valClosure E θ N ((t : ℝ) • w)) ∧ projectiveHeight (valClosure E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ h, ‖θ x‖ ≤ Real.exp η * ‖twistedTranslate E (cellsFromWires h) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a ∈ L, ∑ i, ξ i * twistedTranslate E (y i) θ (((j : ℝ) / 2 ^ n) • w + augmentedCoords a) = 0
def hProductNonneg2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
  (L : AddSubgroup (ι → ℤ)) (N : ℕ) (w : ι → ℝ) W, 0 < N → (∀ a : ι → ℤ, N • a ∈ L) → (∀ i, IsHolomorphicAtIdentity E J (f i)) →
  IsLeast (rationalInvariantSubspaces J w) W → (∀ n : ℕ, ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ 2 ^ n → ∀ a ∈ L,
    ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • w + augmentedCoords a) = 0) → ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ x ∈ W, ∑ i, ξ i * f i x = 0
def BoundedSeminormKernelGenerators : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (ν : (Fin n → ℤ) → ℝ) (X : ℝ), 1 ≤ X → (∀ a b, ν (a + b) ≤ ν a + ν b) →
  (∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) → (∀ i, ν (Pi.single i 1) ≤ X) → (∀ a, ν a * X < 1 → ν a = 0) →
  ∀ a, ν a = 0 → ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c}
def SmallHeightRootOfUnityBound : Prop := ∃ c : ℕ, ∀ (k : ComplexSubfield) [NumberField k] (x : k), x ≠ 0 →
  Height.logHeight₁ x * (Module.finrank ℚ k + 2) ^ c < 1 → ∃ e : ℕ, 0 < e ∧ e ≤ (Module.finrank ℚ k + 2) ^ c ∧ x ^ e = 1
def ThetaHeightReduction : Prop := Siegel2.ThetaBaseExistence → Siegel2.AdaptedPolynomialBasis → Siegel2.ThetaAndLieBounds.hOneLe11 → Siegel2.ThetaAndLieBounds.ValuationFieldModels → Siegel2.ThetaAndLieBounds.IntegerRelationBound → ThetaMatrixArithmetic.hKPow → ThetaMatrixArithmetic.ValuativeCertificate → ThetaTransportProperties → GlobalSections2 → hPos13 → CanonicalThetaHeightBounds → hErrorNonneg2 → hProductNonneg2 → UnipotentCriterion

end MixedShimura2.Special2
