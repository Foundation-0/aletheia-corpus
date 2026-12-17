/- Reading edition
Defines ultrafilter height sequences with small and bounded germs, then states derivation,
analytic vanishing, theta addition, Wronskian and determinant hypotheses feeding theta
height bounds.
-/

import P.MixedShimura.P.PlaceCountsAndSpecialHeights
import P.MixedShimura.M.MixedSiegelJacobiWeaklySpecialFramework
import P.MixedShimura.T.ThetaHeightAndDependencePrinciples

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2 NumberField Filter Topology IsDedekindDomain
open Real (posLog)

structure UltraHeightData where
  𝒰 : Ultrafilter ℕ
  k : ℕ → ComplexSubfield
  binaryEquiv : ∀ m, NumberField (k m)
  h : ℕ → ℝ
  pos : ∀ m, 0 < h m
  hundred_le_lam : Tendsto (fun m => (@logRootDiscriminant2 (k m) (binaryEquiv m) + Module.finrank ℚ (k m)) / h m) 𝒰 (𝓝 0)
abbrev UltraHeightData.G (S : UltraHeightData) := Germ (S.𝒰 : Filter ℕ) ℂ
def UltraHeightData.ht (S : UltraHeightData) (x : ∀ m, S.k m) (m : ℕ) : ℝ :=
  haveI := S.binaryEquiv m; Height.logHeight₁ (x m) / Module.finrank ℚ (S.k m) / S.h m
def UltraHeightData.hgZero2 (S : UltraHeightData) (x : ∀ m, S.k m) : S.G := (fun m => (x m : ℂ) : ℕ → ℂ)
def UltraHeightData.o (S : UltraHeightData) : Set S.G := {a | ∃ x, a = S.hgZero2 x ∧ Tendsto (S.ht x) S.𝒰 (𝓝 0)}
def UltraHeightData.CoordPolynomial (S : UltraHeightData) : Set S.G := {a | ∃ x C, a = S.hgZero2 x ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht x m ≤ C}
def hNeg : Prop := ∀ S : UltraHeightData, ∃ k₀ k₁ : Subfield S.G, ↑k₀ = S.o ∧ ↑k₁ = S.CoordPolynomial ∧ k₀ ≤ k₁ ∧
  ∀ x, IsAlgebraic k₀ (S.hgZero2 x) → S.hgZero2 x ∈ k₀
def DerivationHeightStatement : Prop := ∀ (S : UltraHeightData) (k₀ : Subfield S.G) (ν β : Type) [Fintype ν] [Fintype β] (κ : β → Type) [∀ b, Fintype (κ b)]
  (ρ a n : ℕ) (ξ : ν → ∀ m, S.k m) (δ : Fin ρ → Derivation k₀ S.G S.G) (hXi3 : Fin ρ → ν → ∀ m, S.k m)
  (x : ∀ m b, κ b → S.k m) (e : β → ℤ) (isGood : ℕ → ValuationSubring ℂ → Prop) (w : ℕ → ℝ), ↑k₀ ⊆ S.o →
  (∀ j, S.hgZero2 (ξ j) ∈ S.CoordPolynomial) → Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range fun j => S.hgZero2 (ξ j))) = ρ →
  (∀ i j, δ i (S.hgZero2 (ξ j)) = S.hgZero2 (hXi3 i j)) → (∀ m, @LaurentPoly (S.k m) (S.binaryEquiv m) (isGood m) (w m)) →
  Tendsto (fun m => w m / S.h m) S.𝒰 (𝓝 0) →
  (∀ᶠ m in (S.𝒰 : Filter ℕ), (∀ b, x m b ≠ 0) ∧ ∀ (v : AbsoluteValue (S.k m) ℝ) (s : ℝ), 0 ≤ s →
    (∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) → ∃ (I : Fin ρ → ν) (size2 : Fin ρ → Bool),
      (Matrix.of fun i j => hXi3 i (I j) m).det ≠ 0 ∧ (∀ j, size2 j = true → ξ (I j) m ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
        (∀ p : S.k m, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ isGood m O → v (ξ (I j) m) = 1) ∧
      ∑ b, e b * Real.log (⨆ i, v (x m b i)) ≤ a * (Real.log (v (Matrix.of fun i j => hXi3 i (I j) m).det) -
        ∑ j, if size2 j then Real.log (v (ξ (I j) m)) else 2 * posLog (v (ξ (I j) m))) + n * s) →
  ∀ ε > 0, ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ b, e b * projectiveHeight (fun i => (x m b i : ℂ)) ≤ ε * S.h m
def transcendentalRatioDiscVariation : Prop := ∀ (𝒰 : Ultrafilter ℕ) (ν : Type) [Fintype ν] (ξ hXi3 : ℕ → ν → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (c : Set ν) (𝓔 : Finset (MvPolynomial ν ℤ)),
  (∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => hXi3 m j : ℕ → ℂ)) → (∀ j ∈ c, ∀ m, hXi3 m j = 0) →
  (∀ f ∈ 𝓔, ∀ m, MvPolynomial.aeval (ξ m) f = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 ∧
    x 0 = ξ m ∧ HasDerivAt x (hXi3 m) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ j ∈ c, x s j = ξ m j) ∧ ∀ f ∈ 𝓔, MvPolynomial.aeval (x s) f = 0
def SolutionCurveVanishing : Prop := ∀ (𝒰 : Ultrafilter ℕ) (K : Subfield ℂ) (ν : Type) [Fintype ν] (ξ : ℕ → ν → ℂ) (𝒟 : ν → MvPolynomial ν K)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (𝒢 : Set (MvPolynomial ν K)),
  (∀ a ∈ K, δ (fun _ => a : ℕ → ℂ) = 0) →
  (∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => MvPolynomial.aeval (ξ m) (𝒟 j) : ℕ → ℂ)) →
  (∀ f ∈ 𝒢, ∀ m, MvPolynomial.aeval (ξ m) f = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∀ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 → x 0 = ξ m →
    (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt x (fun j => MvPolynomial.aeval (x s) (𝒟 j)) s) →
      ∀ f ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.aeval (x s) f = 0

variable {g : ℕ}
def thetaCharAtLevel (M : ℕ) (τ : CoordinateFamily g) (c : LayeredIndex g M) (z : Fin g → ℂ) : ℂ := thetaChar2 τ (fun i => ((c i : ℕ) : ℚ) / M) z
def thetaRatioDirectionalDeriv (M : ℕ) (τ : CoordinateFamily g) (c₁ : LayeredIndex g M) (z v : Fin g → ℂ) (c : LayeredIndex g M) : ℂ :=
  deriv (fun s : ℂ => thetaCharAtLevel M τ c (z + s • v) / thetaCharAtLevel M τ c₁ (z + s • v)) 0
def thetaDirectionalDerivLogDeriv (M : ℕ) (τ : CoordinateFamily g) (c : LayeredIndex g M) (z v : Fin g → ℂ) : ℂ := deriv (logDeriv fun s : ℂ => thetaCharAtLevel M τ c (z + s • v)) 0
def monomialProduct (M : ℕ) (τ : CoordinateFamily g) (c₀ : LayeredIndex g M) (p q : LayeredIndex g M → ℂ) : Option (Fin 4 × LayeredIndex g M) → ℂ :=
  fun o => o.elim (seq2 M) fun i => ![valueRatio M c₀ τ, fun c => (valueRatio M c₀ τ c)⁻¹, p, q] i.1 i.2
def ThetaAdditionFormula : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∀ a b c c' : LayeredIndex g M, (∀ i, 2 ∣ (a i : ℕ) + b i + c i + c' i) →
  ∃ (n : (SymplecticIndex g → Fin 2) → ℕ) (p : (SymplecticIndex g → Fin 2) → Fin 4 → LayeredIndex g M), ∀ τ ∈ siegelProof g, ∀ z w,
    2 ^ g * (thetaCharAtLevel M τ a (z + w) * thetaCharAtLevel M τ b (z - w) * thetaConstantAtLevel M τ c * thetaConstantAtLevel M τ c') = ∑ η, seq2 M ^ n η *
      (thetaCharAtLevel M τ (p η 0) z * thetaCharAtLevel M τ (p η 1) z * thetaCharAtLevel M τ (p η 2) w * thetaCharAtLevel M τ (p η 3) w)
def DerivationFromBoundedRelations : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∀ (Z : Set (LayeredIndex g M)) (c₀ c₁ : LayeredIndex g M),
  ∃ (𝒟 : LayeredIndex g M → LayeredIndex g M → MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ) (W : MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ),
    ∀ τ ∈ siegelProof g, {c | thetaConstantAtLevel M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, thetaCharAtLevel M τ c₁ z ≠ 0 →
      (∀ c, thetaRatioDirectionalDeriv M τ c₁ z v c = ∑ b, MvPolynomial.aeval (monomialProduct M τ c₀ 0 fun e => thetaCharAtLevel M τ e z / thetaCharAtLevel M τ c₁ z) (𝒟 c b) *
        thetaRatioDirectionalDeriv M τ c₀ 0 v b) ∧ thetaDirectionalDerivLogDeriv M τ c₁ z v - thetaDirectionalDerivLogDeriv M τ c₀ 0 v =
        MvPolynomial.aeval (monomialProduct M τ c₀ (thetaRatioDirectionalDeriv M τ c₀ 0 v) fun e => thetaCharAtLevel M τ e z / thetaCharAtLevel M τ c₁ z) W
def LocalDerivativeMatrixBound : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∃ n : ℕ, ∀ τ ∈ siegelProof g, ∀ (k : ComplexSubfield) (c₀ c₁ : LayeredIndex g M) (z : Fin g → ℂ)
  (u x : LayeredIndex g M → k) (v : AbsoluteValue k ℝ) (κ : ℝ), seq2 M ∈ k → thetaConstantAtLevel M τ c₀ ≠ 0 → thetaCharAtLevel M τ c₁ z ≠ 0 →
  (∀ c, (u c : ℂ) = valueRatio M c₀ τ c ∧ (x c : ℂ) = thetaCharAtLevel M τ c z / thetaCharAtLevel M τ c₁ z ∧ v (x c) ≤ 1) → 0 ≤ κ →
  (∀ p q, v (p + q) ≤ Real.exp κ * max (v p) (v q)) → ∃ A : Matrix (LayeredIndex g M) (LayeredIndex g M) k,
    (∀ b c, v (A b c) ≤ Real.exp (n * (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))))) ∧
    ∀ w b, thetaRatioDirectionalDeriv M τ c₀ 0 w b = ∑ c, (A b c : ℂ) * thetaRatioDirectionalDeriv M τ c₁ z w c
def GaloisEquivarianceOfCharpoly : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r (𝒰 : Ultrafilter ℕ) (T : ℕ → CoordinateFamily (g + r)) (hXi3 : ℕ → PreservesUpper g r M × PreservesUpper g r M → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)), (∀ m, T m ∈ siegelBlockMatrices g r) →
  (∀ j, δ (fun m => coordinateRatio (MixedShimura2.co M (T m)) j : ℕ → ℂ) = (fun m => hXi3 m j : ℕ → ℂ)) →
  (∀ c c' m, hXi3 m ((none, c), (none, c')) = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ Δ : CoordinateFamily (g + r), Δ.IsSymm ∧ tau2 Δ = 0 ∧
    ∀ j, MixedShimura2.co M (T m) j.2 ≠ 0 → HasDerivAt (fun s : ℂ => coordinateRatio (MixedShimura2.co M (T m + s • Δ)) j) (hXi3 m j) 0
def ThetaMonomialRationality : Prop := consistentBlockSum fun g r M 𝔲 D => (∀ T ∈ siegelBlockMatrices g r, ∀ (k : ComplexSubfield) (e : PreservesUpper g r M → ℤ), seq2 M ∈ k →
    (∀ i, coordinateRatio (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (pairIndicatorQuadraticValue S) = 0) →
      ∏ j, MixedShimura2.co M T j ^ e j ∈ k) ∧
  ∀ i i', (∃ T ∈ siegelBlockMatrices g r, D.θ T i * D.θ T i' ≠ 0) → ∑ j, D.α i j = ∑ j, D.α i' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((D.α i j : ℚ) - D.α i' j) * j.1.elim 0 (pairIndicatorQuadraticValue S) = 0
def DeterminantRatioDichotomy : Prop := ∀ (F : Type) [Field F] (k₀ : Subfield F) (ρ a : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (Ω : α → Fin ρ → F) (l : β → Fin ρ → F), (Matrix.of Ω).rank = a → (Matrix.of (Sum.elim Ω l)).rank = ρ → 0 < ρ →
  (∀ I I' : Fin ρ → α ⊕ β, (∀ j, ((I j).isLeft = true ↔ (j : ℕ) < a) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < a)) →
    (Matrix.of fun j => Sum.elim Ω l (I j)).det / (Matrix.of fun j => Sum.elim Ω l (I' j)).det ∈ k₀) →
  (∃ x : Fin ρ → F, x ≠ 0 ∧ (∀ b, Ω b ⬝ᵥ x = 0) ∧ ∀ b, l b ⬝ᵥ x ∈ k₀) ∨ ∃ (X : Matrix (Fin ρ) (Fin ρ) F) (I : Fin ρ → α),
    Matrix.of (fun j => Ω (I j)) * X = 1 ∧ ∀ b j, (Matrix.of Ω * X) b j ∈ k₀
def selectByKeyOrder (N : ℕ) (τ : CoordinateFamily g) (z : Fin g → ℂ) (I : Option (Fin g) → LayeredIndex g N) : ℂ :=
  (Matrix.of fun i j : Option (Fin g) => j.elim (thetaCharAtLevel N τ (I i) z) fun l =>
    deriv (fun s : ℂ => thetaCharAtLevel N τ (I i) (z + s • Pi.single l 1)) 0).det
def WronskianNonvanishingBounds : Prop := ∀ g, ∃ N : ℕ, 0 < N ∧ 8 ∣ N ∧ (∀ τ ∈ siegelProof g, ∀ z, selectByKeyOrder N τ z ≠ 0) ∧
  (∀ M, 0 < M → N ∣ M → ∃ c : ℝ, ∀ τ ∈ siegelProof g, ∀ l : SymplecticIndex g → ℤ, HasBoundedAnnihilatingPolynomial (thetaConstantAtLevel M τ) → HasBoundedAnnihilatingPolynomial (selectByKeyOrder N τ (remaining_condition τ fun i => l i / M)) →
    (g + 2) * projectiveHeight (thetaConstantAtLevel M τ) ≤ projectiveHeight (selectByKeyOrder N τ (remaining_condition τ fun i => l i / M)) + c) ∧
  ∀ (M k r : ℕ) (𝒮 : Finset (MvPolynomial (Fin r × LayeredIndex g N) ℂ)), ∀ τ ∈ siegelProof g, 0 < M → N * k.factorial ∣ M →
    ∑ H ∈ 𝒮, H.totalDegree ≤ k → (∀ H ∈ 𝒮, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
      ∃ p : Fin r → SymplecticIndex g → ℝ, MvPolynomial.eval (fun v => thetaAtLevel N τ (p v.1) v.2) H ≠ 0) →
    ∃ l : Fin r → SymplecticIndex g → ℤ, ∀ H ∈ 𝒮, MvPolynomial.eval (fun v => thetaAtLevel N τ (fun i => l v.1 i / M) v.2) H ≠ 0
def ThetaHeightReduction2 : Prop := GlobalSections2 → hNPos4 → hNeg → DerivationHeightStatement → GaloisEquivarianceOfCharpoly → WronskianNonvanishingBounds → ThetaHeightBound4
def DerivationInputsReduction : Prop := GlobalSections2 → ThetaHeightBound4 → hNeg → DerivationHeightStatement → SolutionCurveVanishing → DerivationFromBoundedRelations → LocalDerivativeMatrixBound → GaloisEquivarianceOfCharpoly → ThetaMonomialRationality → DeterminantRatioDichotomy → MumfordTateAlgebraStatement → HeightBoundStatement5

end MixedShimura2.Special2
