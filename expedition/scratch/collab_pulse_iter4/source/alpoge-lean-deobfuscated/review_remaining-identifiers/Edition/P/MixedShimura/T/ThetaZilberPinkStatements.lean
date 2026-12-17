/- Reading edition
Defines theta functions with characteristic, homogeneous systems, special subdomains,
Galois orbit sets and local degree sums, then states height and orbit conjectures for
theta coordinates.
-/

import P.Siegel.S.SiegelThetaAndLieDomainFoundations
import P.MixedShimura.O.OptimalAndAtypicalSubvarietyFramework

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2 NumberField IsDedekindDomain
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ}

abbrev ComplexSubfield := IntermediateField ℚ ℂ
abbrev Y (g n : ℕ) := CoordinateFamily g × (SymplecticIndex g → ℝ) × (Fin n → ℂ)
abbrev complementDigitSum (g M n : ℕ) := (LayeredIndex g M × LayeredIndex g M) ⊕ (LayeredIndex g M × LayeredIndex g M) ⊕ Fin n
def thetaChar2 (τ : CoordinateFamily g) (y : SymplecticIndex g → ℚ) (z : Fin g → ℂ) : ℂ :=
  ∑' l : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => l j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ (b + z) - a ⬝ᵥ b / 2)
def thetaAtLevel (M : ℕ) (τ : CoordinateFamily g) (p : SymplecticIndex g → ℝ) (c : LayeredIndex g M) : ℂ := thetaChar2 τ (fun i => ((c i : ℕ) : ℚ) / M) (remaining_condition τ p)
def co (M : ℕ) (x : Y g n) : complementDigitSum g M n → ℂ
  | .inl c => thetaConstantAtLevel M x.1 c.1 / thetaConstantAtLevel M x.1 c.2
  | .inr (.inl c) => thetaAtLevel M x.1 x.2.1 c.1 / thetaAtLevel M x.1 x.2.1 c.2
  | .inr (.inr j) => ex (x.2.2 j)
def seq2 (M : ℕ) : ℂ := ex (1 / (8 * M ^ 2))
abbrev IsPowerProductForm (g M n : ℕ) := LayeredIndex g M ⊕ LayeredIndex g M ⊕ Fin n
def isWeightedHomogeneousOver {M : ℕ} (K : ComplexSubfield) (F : MvPolynomial (IsPowerProductForm g M n) ℂ) : Prop := (∀ m, F.coeff m ∈ K) ∧
  ∃ e : ℕ × ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) (Sum.elim (fun _ => (0, 1)) fun _ => (0, 0))) e
def vanishingLocus {M : ℕ} (𝒢 : Set (MvPolynomial (IsPowerProductForm g M n) ℂ)) : Set (Y g n) := {x | x.1 ∈ siegelProof g ∧ ∀ F ∈ 𝒢,
  MvPolynomial.eval (Sum.elim (thetaConstantAtLevel M x.1) (Sum.elim (thetaAtLevel M x.1 x.2.1) fun j => ex (x.2.2 j))) F = 0}
def isLinearlyIsolated (V : Set (Y g n)) (x : Y g n) : Prop := ∀ (v : Fin g → ℂ) (v' : Fin n → ℂ),
  (∀ (t : ℂ) p', remaining_condition x.1 p' = remaining_condition x.1 x.2.1 + t • v → (x.1, p', x.2.2 + t • v') ∈ V) → v = 0 ∧ v' = 0

structure Db (g n : ℕ) where
  𝔥 : Lie g
  B : Submodule ℚ (SymplecticIndex g → ℚ)
  v₀ : SymplecticIndex g → ℚ
  L : Submodule ℚ (Fin n → ℚ)
  w₀ : Fin n → ℚ
abbrev Db.algebraicPeriodicity (D : Db g n) : Submodule ℝ (SymplecticIndex g → ℝ) := spanOver2 ℝ (D.B : Set (SymplecticIndex g → ℚ))
abbrev Db.MixedArithmeticBounds (D : Db g n) : Submodule ℂ (Fin n → ℂ) := spanOver2 ℂ (D.L : Set (Fin n → ℚ))
def Db.withinBounds (D : Db g n) : Prop := IsSymplecticLieSubalgebra D.𝔥 ∧ ∀ A ∈ D.𝔥, ∀ b ∈ D.B, A *ᵥ b ∈ D.B
def Db.hermitianDomain2 (D : Db g n) : Set (Y g n) := {x | x.1 ∈ domain2 D.𝔥 ∧ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.algebraicPeriodicity ∧
  (x.2.2 - fun j => (D.w₀ j : ℂ)) ∈ D.MixedArithmeticBounds}
def exists_local_minimal_denominator (x : Y g n) : Set (Y g n) := {x' | ∀ D : Db g n, D.withinBounds → x ∈ D.hermitianDomain2 → x' ∈ D.hermitianDomain2}
def Db.KernelTestBounds (D : Db g n) (N : ℕ) : Prop := PrimePowerOrbitLocalSpec (D.𝔥 : Set (MatrixFamily g ℚ)) N ∧
  (∃ P : MatrixFamily g ℤ, Pᵀ * J (Fin g) ℤ = J (Fin g) ℤ * P ∧ (∀ v, intToRat P *ᵥ v ∈ D.B) ∧ ∀ v ∈ D.B, intToRat P *ᵥ v = (N : ℚ) • v) ∧
  (∀ i, (D.v₀ i).den ∣ N) ∧ (∀ j, (D.w₀ j).den ∣ N) ∧
  ∃ b : Fin n → Fin n → ℤ, (∀ i j, |b i j| ≤ N) ∧ D.L = Submodule.span ℚ (Set.range fun i j => (b i j : ℚ))
def Small2 (x : Y g n) (X : ℝ) : Prop := ∃ (D : Db g n) (N : ℕ), D.withinBounds ∧ D.hermitianDomain2 = exists_local_minimal_denominator x ∧ D.KernelTestBounds N ∧ (N : ℝ) ≤ X
def Db.FormAlgebra (D : Db g n) (x : Y g n) : Prop := D.withinBounds ∧ TorsionMatrixCompatibility D.𝔥 x.1 ∧ (∀ b ∈ D.algebraicPeriodicity, hcLe2 x.1 *ᵥ b ∈ D.algebraicPeriodicity) ∧
  ∀ A ∈ D.𝔥, toR A *ᵥ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.algebraicPeriodicity
def Db.translateLocus (D : Db g n) (x : Y g n) : Set (Y g n) :=
  {x' | x'.1 ∈ lieLocus D.𝔥 x.1 ∧ x'.2.1 - x.2.1 ∈ D.algebraicPeriodicity ∧ x'.2.2 - x.2.2 ∈ D.MixedArithmeticBounds}
def pair2 (x x' : Y g n) : Y (g + g) (n + n) :=
  (reindex finSumFinEquiv finSumFinEquiv (fromBlocks x.1 0 0 x'.1),
    Sum.elim (Fin.append (x.2.1 ∘ .inl) (x'.2.1 ∘ .inl)) (Fin.append (x.2.1 ∘ .inr) (x'.2.1 ∘ .inr)),
    Fin.append x.2.2 x'.2.2)
def Lift (M : ℕ) (ξ : complementDigitSum g M n → ℂ) (x : Y g n) : Prop := x.1 ∈ siegelProof g ∧ co M x = ξ
def RepSubgroupConjAndIndex (M : ℕ) (X : ℝ) (ξ baseHom2 : complementDigitSum g M n → ℂ) : Prop := ∃ x x', Lift M ξ x ∧ Lift M baseHom2 x' ∧
  ∃ (D : Db (g + g) (n + n)) (N : ℕ), D.withinBounds ∧ D.KernelTestBounds N ∧ (N : ℝ) ≤ X ∧ pair2 x x' ∈ D.hermitianDomain2 ∧
    ∀ x'', pair2 x x'' ∈ D.hermitianDomain2 → x'' ∈ exists_local_minimal_denominator x'
def hasDegenerateConjugate (M : ℕ) (𝒩 : Set (Db g n)) (ξ : complementDigitSum g M n → ℂ) : Prop := ∃ x, Lift M ξ x ∧ ∃ D ∈ 𝒩, D.FormAlgebra x ∧
  D.translateLocus x ⊆ exists_local_minimal_denominator x ∧ ∃ x' ∈ D.translateLocus x, x' ≠ x

section
variable {κ : Type} [Fintype κ]
def HasBoundedDuplicationModel (K : ComplexSubfield) (ξ : κ → ℂ) : Set (κ → ℂ) := {baseHom2 | ∃ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) ∧ baseHom2 = fun i => σ (ξ i)}
def ht {k : ComplexSubfield} [NumberField k] (y : κ → k) : ℝ := (∑ i, Height.logHeight₁ (y i)) / Module.finrank ℚ k
def logRootDiscriminant2 (k : ComplexSubfield) [NumberField k] : ℝ := Real.log |(discr k : ℝ)| / Module.finrank ℚ k
def IsInertiaOnAlgebraic (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1
def LaurentPoly (k : ComplexSubfield) [NumberField k] (P : ValuationSubring ℂ → Prop) (t : ℝ) : Prop :=
  ∀ S : Finset (HeightOneSpectrum (𝓞 k)), (∀ v ∈ S, ∃ O, P O ∧ ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ v.asIdeal) →
    ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ t * Module.finrank ℚ k
def isInertConjugate (ξ baseHom2 : κ → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ σ, IsInertiaOnAlgebraic O σ ∧ baseHom2 = fun i => σ (ξ i)
end
def errorSubspace {M : ℕ} (ξ : complementDigitSum g M n → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ j, O.valuation (ξ (.inr (.inr j))) ≠ 1

def LargeGaloisOrbitStatement : Prop := ∀ g n, EventuallyOnPositiveMultiples fun M => ∀ (K : ComplexSubfield) [NumberField K] (𝒢 : Set (MvPolynomial (IsPowerProductForm g M n) ℂ)) (C : ℝ → ℝ),
  (∀ F ∈ 𝒢, isWeightedHomogeneousOver K F) → ∃ (c κ : ℕ) (𝒩 : Set (Db g n)), 𝒩.Finite ∧ ∀ x ∈ vanishingLocus 𝒢, ∀ (k : ComplexSubfield) [NumberField k],
    (∀ i, co M x i ∈ k) → isLinearlyIsolated (vanishingLocus 𝒢) x →
    (∀ ε X : ℝ, 0 < ε → 1 ≤ X → ({baseHom2 ∈ HasBoundedDuplicationModel K (co M x) | RepSubgroupConjAndIndex M X (co M x) baseHom2}.ncard : ℝ) ≤ C ε * X ^ ε) →
      Small2 x (c * (Module.finrank ℚ k : ℝ) ^ κ) ∨ ∃ baseHom2 ∈ HasBoundedDuplicationModel K (co M x), hasDegenerateConjugate M 𝒩 baseHom2

def OrderDiscriminantBound : Prop := ∀ (K : ComplexSubfield) [NumberField K], ∃ c : ℝ, ∀ (κ : Type) [Fintype κ] (ξ : κ → ℂ) (k : ComplexSubfield) [NumberField k]
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = HasBoundedDuplicationModel K ξ \ {ξ} →
  (∀ baseHom2 ∈ T, ∀ (k' : ComplexSubfield) [NumberField k'], k ≤ k' → (∀ i, baseHom2 i ∈ k') → LaurentPoly k' (isInertConjugate ξ baseHom2) (lam baseHom2)) →
    logRootDiscriminant2 k ≤ c * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ baseHom2 ∈ T, lam baseHom2
def ResidueBox : Prop := ∀ g n, EventuallyOnPositiveMultiples fun M => ∀ (K : ComplexSubfield) [NumberField K] (𝒢 : Set (MvPolynomial (IsPowerProductForm g M n) ℂ)),
  (∀ F ∈ 𝒢, isWeightedHomogeneousOver K F) → ∃ C : ℝ, ∀ x ∈ vanishingLocus 𝒢, ∀ (k : ComplexSubfield) [NumberField k] (y : complementDigitSum g M n → k) (t : ℝ), K ≤ k → seq2 M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → isLinearlyIsolated (vanishingLocus 𝒢) x → LaurentPoly k (errorSubspace (co M x)) t → ht y ≤ C * (logRootDiscriminant2 k + t + Module.finrank ℚ k)
def GaloisConjugateDichotomy : Prop := ∀ g n, EventuallyOnPositiveMultiples fun M => ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ 𝒩 : Set (Db g n), 𝒩.Finite ∧
  ∀ (x : Y g n) (baseHom2 : complementDigitSum g M n → ℂ) (k : ComplexSubfield) [NumberField k] (y : complementDigitSum g M n → k), x.1 ∈ siegelProof g → seq2 M ∈ k →
    (∀ i, (y i : ℂ) = co M x i) → (∀ i, baseHom2 i ∈ k) →
    LaurentPoly k (fun O => isInertConjugate (co M x) baseHom2 O ∧ (baseHom2 ≠ co M x ∨ errorSubspace baseHom2 O)) (ht y / A + A ^ c) ∨
      hasDegenerateConjugate M 𝒩 baseHom2 ∧ RepSubgroupConjAndIndex M (A ^ c) (co M x) baseHom2
def MixedArithmeticBounds : Prop := ∀ g n, EventuallyOnPositiveMultiples fun M => ∃ c : ℕ, ∀ (x : Y g n) (k : ComplexSubfield) [NumberField k] (y : complementDigitSum g M n → k),
  x.1 ∈ siegelProof g → (∀ i, (y i : ℂ) = co M x i) → Small2 x ((Module.finrank ℚ k + ht y + 2) ^ c)
def PolynomialBoundAssembly : Prop := OrderDiscriminantBound → ResidueBox → GaloisConjugateDichotomy → MixedArithmeticBounds → LargeGaloisOrbitStatement

def ThetaHeightBound4 : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ C : ℝ, ∀ τ ∈ siegelProof g, ∀ (k : ComplexSubfield) [NumberField k] (y : LayeredIndex g M × LayeredIndex g M → k),
  seq2 M ∈ k → (∀ c, (y c : ℂ) = thetaConstantAtLevel M τ c.1 / thetaConstantAtLevel M τ c.2) → ht y ≤ C * (logRootDiscriminant2 k + Module.finrank ℚ k)
def IsThetaTransport (σ : ℂ ≃+* ℂ) (τ τ' : CoordinateFamily g) (u : ℕ → MatrixFamily g ℤ) (p p' : SymplecticIndex g → ℝ) (c : ℕ → SymplecticIndex g → ℤ) : Prop :=
  (∀ (N N' : ℕ) i, 0 < N' → N ∣ N' → (N : ℤ) ∣ c N i - c N' i) ∧ ∀ (N N' : ℕ) (j : ℤ), 0 < N' → 2 * N ^ 2 ∣ N' → ∃ s : ℂ, s ≠ 0 ∧ ∀ a : SymplecticIndex g → ℤ,
    σ (thetaChar2 τ (fun i => (a i : ℚ) / N) (remaining_condition τ fun i => j * p i / N)) =
      s * thetaChar2 τ' (fun i => ((u N' *ᵥ a) i : ℚ) / N) (remaining_condition τ' fun i => j * (p' i + c N' i) / N)
def ThetaTransportProperties : Prop := ∀ g σ (τ τ' : CoordinateFamily g) u, GaloisCompatibleData σ τ τ' u → (∀ p, ∃ p' c, IsThetaTransport σ τ τ' u p p' c) ∧
  (∀ p p' c q q' e, IsThetaTransport σ τ τ' u p p' c → IsThetaTransport σ τ τ' u q q' e → IsThetaTransport σ τ τ' u (p + q) (p' + q') (c + e)) ∧
  ∀ (φ φ' : MatrixFamily g ℤ) p p' c, hcLe2 τ * toR (intToRat φ) = toR (intToRat φ) * hcLe2 τ → IsRationallyIntertwined u u (intToRat φ) (intToRat φ') →
    IsThetaTransport σ τ τ' u p p' c → IsThetaTransport σ τ τ' u (toR (intToRat φ) *ᵥ p) (toR (intToRat φ') *ᵥ p') fun N => φ' *ᵥ c N
def thetaRatiosInField (M : ℕ) (k : ComplexSubfield) (τ : CoordinateFamily g) (p : SymplecticIndex g → ℝ) : Prop := ∀ c c', thetaAtLevel M τ p c / thetaAtLevel M τ p c' ∈ k
def UnipotentCriterion : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ c : ℕ, ∀ τ ∈ siegelProof g, ∀ (k : ComplexSubfield) [NumberField k] (y : LayeredIndex g M × LayeredIndex g M → k),
  seq2 M ∈ k → (∀ c, (y c : ℂ) = thetaConstantAtLevel M τ c.1 / thetaConstantAtLevel M τ c.2) → ∃ (G : AddSubgroup (SymplecticIndex g → ℝ)) (q : (SymplecticIndex g → ℝ) → ℝ),
    (∀ p, thetaRatiosInField M k τ p → p ∈ G) ∧ (∀ p ∈ G, 0 ≤ q p ∧ ∀ p' ∈ G, q (p + p') + q (p - p') = 2 * q p + 2 * q p') ∧
    (∀ p (z : LayeredIndex g M × LayeredIndex g M → k), (∀ c, (z c : ℂ) = thetaAtLevel M τ p c.1 / thetaAtLevel M τ p c.2) → q p ≤ ht z + c * (ht y + 1)) ∧
    (∀ φ : MatrixFamily g ℤ, hcLe2 τ * toR (intToRat φ) = toR (intToRat φ) * hcLe2 τ → ∀ p ∈ G, toR (intToRat φ) *ᵥ p ∈ G ∧
      q (toR (intToRat φ) *ᵥ p) ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * q p) ∧
    ∀ p ∈ G, q p * (Module.finrank ℚ k + ht y + 2) ^ c < 1 → ∃ (e : ℕ) (l : SymplecticIndex g → ℤ), 0 < e ∧
      (e : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c ∧ (e : ℝ) • p = fun i => (l i : ℝ)

end MixedShimura2.Special2
