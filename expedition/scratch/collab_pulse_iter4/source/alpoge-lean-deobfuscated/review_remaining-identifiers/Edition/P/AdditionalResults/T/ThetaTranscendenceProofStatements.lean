/- Reading edition
Lists the propositional statements of a transcendence argument with theta functions,
including translation rules, interpolation decay bounds, Galois descent, and a polynomial
bound on denominators of the pairing on the least rational subspace.
-/

import P.AdditionalResults.T.ThetaFunctionsAndHodgeLieAlgebras

noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex

def FirstAuxIndex : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ),
  (∀ y z f, twistedTranslate E y (twistedTranslate E z f) = hIdem4 (logDeriv2 E z y / 2) • twistedTranslate E (y + z) f) ∧
  (∀ y f, IsHolomorphicAtIdentity E J f → IsHolomorphicAtIdentity E J (twistedTranslate E y f)) ∧
  ∀ (r : ℕ) (ξ : Fin r → ℂ) (f : Fin r → (ι → ℝ) → ℂ), (∀ i, IsHolomorphicAtIdentity E J (f i)) →
    IsHolomorphicAtIdentity E J fun p => ∑ i, ξ i * f i p

def SecondAuxIndex : Prop := ∀ (F : ℂ → ℂ) (β s : ℝ), 0 < s → Differentiable ℂ F →
  (∀ t, ‖F t‖ ≤ β * Real.exp (Real.pi * ‖t‖ ^ 2 * s / 2)) → (∀ j : ℤ, F j = 0) →
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖F t‖ ≤ 3 * β * Real.exp (-1 / (90 * s)) * Real.exp (Real.pi * t ^ 2 * s / 2)

def hHost : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (f : (ι → ℝ) → ℂ) (β : ℝ)
  (q w : ι → ℝ), IsHolomorphicAtIdentity E J f → (∀ x, ‖f x‖ ≤ β) → 0 < normSq2 E J w → (∀ j : ℤ, f (q + (j : ℝ) • w) = 0) →
  ∀ t : ℝ, ‖f (q + t • w)‖ ≤ 3 * β * Real.exp (-1 / (90 * normSq2 E J w))

def hFamily7 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Submodule ℝ (ι → ℝ)) (L : AddSubgroup (ι → ℤ)) (N : ℕ),
  0 < N → (∀ a : ι → ℤ, N • a ∈ L) →
  IsRat U ∨ ∃ w ∉ U, ∀ t : ℝ, t • w ∈ closure {x | ∃ u ∈ U, ∃ a ∈ L, x = u + augmentedCoords a}

def hFamilyBound2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (f : (ι → ℝ) → ℂ)
  (L : AddSubgroup (ι → ℤ)) (N : ℕ) (ω : ι → ℤ), 0 < N → (∀ a : ι → ℤ, N • a ∈ L) → IsHolomorphicAtIdentity E J f →
  (∀ (n : ℕ) (j : ℤ), ∀ a ∈ L, f (((j : ℝ) / 2 ^ n) • augmentedCoords ω + augmentedCoords a) = 0) →
  ∃ W ∈ rationalInvariantSubspaces J (augmentedCoords ω), ∀ x ∈ W, f x = 0

def AnalyticRigidity : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (f g : (ι → ℝ) → ℂ),
  IsHolomorphicAtIdentity E J f → IsHolomorphicAtIdentity E J g → (∀ x, f x * g x = 0) → f = 0 ∨ g = 0

def hBOne : Prop := ∀ (T G : Type) [AddCommGroup T] [Finite T] [Group G] [Finite G]
  [DistribMulAction G T] (S₀ : AddSubgroup T) (w : T) (n ν : ℕ), (∀ γ : G, ∀ s ∈ S₀, γ • s ∈ S₀) →
  2 ^ n • w ∈ S₀ → Nat.card {x : T // 2 • x = 0} ≤ ν →
  ∃ S : ℕ → Set T, S 0 = S₀ ∧ Monotone S ∧ (∀ t (γ : G), ∀ p ∈ S t, γ • p ∈ S t) ∧
    (∀ t, ∀ p ∈ S t, ∀ s ∈ S₀, p + s ∈ S t) ∧
    (∀ t, ∀ p ∈ S (t + 1), Nat.card G ≤ ν * Nat.card {γ : G // ∃ j : ℤ, γ • p - j • w ∈ S t}) ∧
    ∀ s ∈ S₀, ∀ j : ℤ, ∃ t, s + j • w ∈ S t

def hMonoParams : Prop := ∀ (K T : Type) [Field K] (r : ℕ) (col : T → Fin r → K) (S : ℕ → Set T),
  Submodule.span K (col '' ⋃ t, S t) = ⊤ →
  ∃ (p : Fin r → T) (t : Fin r → ℕ), LinearIndependent K (fun j => col (p j)) ∧ (∀ j, p j ∈ S (t j)) ∧
    ∀ j n, t j = n + 1 → ∀ q ∈ S n, col q ∈ Submodule.span K ((fun i => col (p i)) '' {i | i < j})

def hInitialBound3 : Prop := ∀ (r : ℕ) (v : Fin r → Fin r → ℂ) (β : Fin r → ℝ),
  (∀ j (ξ : Fin r → ℂ), (∀ a, ‖ξ a‖ ≤ 1) → (∀ i < j, ∑ a, ξ a * v i a = 0) → ‖∑ a, ξ a * v j a‖ ≤ β j) →
  ‖(Matrix.of v).det‖ ≤ ∏ j, β j

def SubstitutionDerivativeSystem : Prop := ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [IsGalois ℚ K] (G : Type)
  [Group G] [Fintype G] (s : G →* (K ≃ₐ[ℚ] K)) (d : ℕ) (D : K) (C : ℝ) (g : G → ℝ),
  Module.finrank ℚ K ≤ d * Nat.card s.range → D ≠ 0 → IsIntegral ℤ D → 1 ≤ C →
  (∀ σ : K ≃ₐ[ℚ] K, ‖(σ D : ℂ)‖ ≤ C) → (∀ γ, ‖(s γ D : ℂ)‖ ≤ C * Real.exp (-g γ)) →
  ∑ γ, g γ ≤ d * Nat.card G * Real.log C

def VanishingCombinationExists : Prop := ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [IsGalois ℚ K] (T G R : Type)
  [AddCommGroup T] [Finite T] [Group G] [Finite G] [DistribMulAction G T] (s : G →* (K ≃ₐ[ℚ] K))
  (S₀ : AddSubgroup T) (w : T) (n ν d ρ : ℕ) (Φ : R → T → K) (B ε : ℝ) (y : Fin (2 * ρ + 1) → R),
  (∀ γ : G, ∀ x ∈ S₀, γ • x ∈ S₀) → 2 ^ n • w ∈ S₀ → Nat.card {x : T // 2 • x = 0} ≤ ν →
  Module.finrank ℚ K ≤ d * Nat.card s.range → 1 ≤ B → 0 < ε →
  (∀ a b, IsIntegral ℤ (Φ a b)) → (∀ (σ : K ≃ₐ[ℚ] K) a b, ‖(σ (Φ a b) : ℂ)‖ ≤ B) →
  (∀ (γ : G) a, ∃ (a' : R) (c : ℂ), ‖c‖ = 1 ∧ ∀ b, (s γ (Φ a b) : ℂ) = c * Φ a' (γ • b)) →
  (∀ (a : Fin (2 * ρ + 1) → R) (ξ : Fin (2 * ρ + 1) → ℂ) (q : T) (j : ℤ),
    (∀ x ∈ S₀, ∑ i, ξ i * Φ (a i) (q + x) = 0) →
      ‖∑ i, ξ i * Φ (a i) (q + j • w)‖ ≤ ε * (B * ∑ i, ‖ξ i‖)) →
  (∃ P : Finset T, P.card ≤ ρ ∧ ∀ x ∈ S₀, ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y i) x : ℂ) = c * Φ (y i) p) →
  2 * ν * d * Real.log ((2 * ρ + 1) * B) < -Real.log ε →
  ∃ ξ : Fin (2 * ρ + 1) → ℂ, ξ ≠ 0 ∧ ∀ x ∈ S₀, ∀ j : ℤ, ∑ i, ξ i * Φ (y i) (x + j • w) = 0

def ArithmeticComputability : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (σ : ℂ ≃+* ℂ) (u : Matrix ι ι ℤ)
  (N : ℕ), 0 < N → (∀ m, 0 < m → IsGaloisCompatible E θ (N * m) σ u → IsGaloisCompatible E θ N σ u) ∧
  (IsUnit E.det → IsGaloisCompatible E θ N σ u → IsCoprime u.det (2 * (N : ℤ) ^ 2))

def PointMorphisms : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (s : Set ℂ), s.Finite →
  (∀ x ∈ s, IsIntegral ℚ x) → ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧
    k ≤ K ∧ s ⊆ K ∧ ∀ σ : K ≃ₐ[ℚ] K, ∃ σ' : ℂ ≃+* ℂ, ∀ x : K, σ' x = σ x

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def reduce2 (N : ℕ) (a : ι → ℤ) : ι → ZMod (2 * N ^ 2) := fun i => (a i : ZMod (2 * N ^ 2))
def constrainedValue (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (a b : ι → ZMod (2 * N ^ 2)) : ℂ :=
  twistedTranslate E (survives N fun i => ((a i).val : ℤ)) θ (survives N fun i => ((b i).val : ℤ))
def absoluteGaloisGroup (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ)
    (Q : ℕ → Matrix ι ι ℤ → Prop) : Prop :=
  ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ k, σ x = x) → ∀ N, 0 < N → ∃ u, IsGaloisCompatible E θ N σ u ∧ Q N u

def LevelFourPeriodicVectorsFixed : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ), thetaChar E J θ →
  (∀ N, 0 < N → ∀ a b, constrainedValue E θ N (reduce2 N a) (reduce2 N b) = twistedTranslate E (survives N a) θ (survives N b)) ∧
  (∀ (L : AddSubgroup (ι → ℤ)) (p : ι → ℝ), ∀ a ∈ L, ∃ c : ℂ, ∀ y, Dual E L y →
    twistedTranslate E y θ (p + augmentedCoords a) = c * twistedTranslate E y θ p) ∧
  ∀ (L : AddSubgroup (ι → ℤ)) (N' : ℕ) (y : ι → ℝ), 0 < N' → (∀ a : ι → ℤ, N' • a ∈ L) → Dual E L y →
    ∃ b, y = survives N' b

def recursive_bound_spec : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (k K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (η : ℝ) (N m : ℕ) (L : AddSubgroup (ι → ℤ))
  (hΦ : ∀ a b, constrainedValue E θ N a b ∈ K), thetaChar E J θ → IntegralBoundedRelation k θ η → 0 < N → Even N → k ≤ K →
  hIdem4 (1 / (2 * N ^ 2)) ∈ K → (∀ σ : K ≃ₐ[ℚ] K, ∃ σ' : ℂ ≃+* ℂ, ∀ x : K, σ' x = σ x) →
  absoluteGaloisGroup E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L) →
  ∃ 𝒢 : Subgroup ((K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))),
    (∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, (x : ℂ) ∈ k → σ x = x) → ∃ u, (σ, u) ∈ 𝒢) ∧ ∀ γ ∈ 𝒢,
      (∀ a ∈ L, ∃ a' ∈ L, γ.2 (reduce2 N (m • a)) = reduce2 N (m • a')) ∧
      ∀ a, ∃ (a' : _) (c : ℂ), ‖c‖ = 1 ∧ ∀ b, (γ.1 ⟨_, hΦ a b⟩ : ℂ) = c * constrainedValue E θ N a' (γ.2 b)

def IdentityPrincipleOnCover : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (∀ (L : AddSubgroup (ι → ℤ)) (M : ℕ), 0 < M →
    ∃ P : Finset (ι → ℤ), P.card ≤ M ^ Fintype.card ι ∧ ∀ a ∈ L, ∃ p ∈ P, ∃ b ∈ L, a = p + M • b) ∧
  ∀ N, 0 < N → Nat.card {x : ι → ZMod (2 * N ^ 2) // 2 • x = 0} ≤ 2 ^ Fintype.card ι

def hTwoLeC : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η : ℝ) (L : AddSubgroup (ι → ℤ)) (N' M : ℕ)
  (ω : ι → ℤ) (y : Fin (2 * M ^ Fintype.card ι + 1) → ι → ℝ), thetaChar E J θ → IntegralBoundedRelation k θ η → 0 < N' →
  (∀ a : ι → ℤ, N' • a ∈ L) → ω ∈ L → ω ≠ 0 → absoluteGaloisGroup E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L) → 0 < M →
  (∀ i, Dual E L (y i)) →
  2 * 2 ^ Fintype.card ι * Module.finrank ℚ k * (Real.log (2 * M ^ Fintype.card ι + 1) + η) + Real.log 3
    < M ^ 2 / (90 * normSq2 E J (augmentedCoords ω)) →
  ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, ∀ a ∈ L,
    ∑ i, ξ i * twistedTranslate E (y i) θ (((j : ℝ) / 2 ^ n) • augmentedCoords ω + augmentedCoords a) = 0

def FieldEmbeddingTransfer : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (d : ℕ) (η s : ℝ), 0 ≤ η → 0 < s → ∃ M : ℕ, 0 < M ∧
  2 * 2 ^ n * d * (Real.log (2 * M ^ n + 1) + η) + Real.log 3 < M ^ 2 / (90 * s) ∧
  (2 * M ^ n : ℝ) ≤ (d + η + s + 2) ^ c

def DiagonalAbsoluteValueEstimates : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
  (L : AddSubgroup (ι → ℤ)) (N : ℕ) (ω : ι → ℤ) (W : Submodule ℝ (ι → ℝ)), 0 < N → (∀ a : ι → ℤ, N • a ∈ L) →
  (∀ i, IsHolomorphicAtIdentity E J (f i)) → IsLeast (rationalInvariantSubspaces J (augmentedCoords ω)) W →
  (∀ n : ℕ, ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, ∀ a ∈ L,
    ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • augmentedCoords ω + augmentedCoords a) = 0) →
  ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ x ∈ W, ∑ i, ξ i * f i x = 0

def ValuativeCertificate : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (L : AddSubgroup (ι → ℤ))
  (W : Submodule ℝ (ι → ℝ)) (r : ℕ), Eᵀ = -E → (∃ y, Dual E L y ∧ θ y ≠ 0) →
  (∀ y : Fin r → ι → ℝ, (∀ i, Dual E L (y i)) →
    ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ x ∈ W, ∑ i, ξ i * twistedTranslate E (y i) θ x = 0) →
  ∃ δ : ℕ, 0 < δ ∧ δ < r ∧ ∀ w ∈ W, ∀ w' ∈ W, Dual E L w → Dual E L w' → ∃ z : ℤ, δ * logDeriv2 E w w' = z

def DualPairingDenominatorBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' : ℕ) (ω : ι → ℤ) (W : Submodule ℝ (ι → ℝ)), thetaChar E J θ → IntegralBoundedRelation k θ η →
  0 < N' → (∀ a : ι → ℤ, N' • a ∈ L) → (∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) → ω ∈ L → ω ≠ 0 →
  absoluteGaloisGroup E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L) → IsLeast (rationalInvariantSubspaces J (augmentedCoords ω)) W →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + normSq2 E J (augmentedCoords ω) + 2) ^ c ∧
    ∀ w ∈ W, ∀ w' ∈ W, Dual E L w → Dual E L w' → ∃ z : ℤ, δ * logDeriv2 E w w' = z

end ThetaMatrixArithmetic
