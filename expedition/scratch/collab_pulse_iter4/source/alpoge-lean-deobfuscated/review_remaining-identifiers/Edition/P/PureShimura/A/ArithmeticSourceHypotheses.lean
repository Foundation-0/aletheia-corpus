/- Reading edition
Defines the arithmetic source hypotheses, including Frobenius descent data, separable
adjoint conditions over r0-adic fields, Galois compatibility of steps, unipotent Zariski
vanishing, local Cartan refinements, and generation of GL2(𝔽ₚ).
-/

import P.PureShimura.F.FrobeniusTransportAndWeightedLieData
import P.PureShimura.T.TopLevelFrameAndLiftSpecifications

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SourceHypotheses
open Matrix Complex Datum2
open Transfer4 (RulePiece queryKey Lower2 Eqv logT digitIndex ForwardStep boundedIntegralGeneratorData coordWeight WeightedLieData)

variable {D : Datum2} (C : D.ThetaFamilyData) {p n : ℕ} (v : RulePiece p)
def Good (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ T ∈ C.𝒯 3, v.ν (∏ i ∈ T, C.θ 3 y i) = digitIndex C v y ^ T.card) ∧
  ∀ i j (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (C.θ 3 y i / C.θ 3 y j - q) < ε
structure shareChannel (r₀ : ℕ) (y : Vec2 D.n ℝ) (γ : ℕ → SquareMatrix D.n ℤ) (c E e : ℕ) (x : Vec2 D.n ℝ) (w : ℕ → IntGL D.n) (𝔱 : RationalSubspace D.n)
    (δ₀ δ : SquareMatrix D.n ℚ) : Prop where
  tor : D.IsAdmissibleExtension 𝔱 x ∧ (∀ b, b ∈ 𝔱 ↔ ∀ a ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧ ∀ a, a ∈ 𝔱 ↔ δ₀ *ᵥ a = a
  reg : D.Hom D δ₀ ∧ ∃ N ≤ E, Lower2 N δ₀
  sep : (minpoly ℚ δ₀).Separable ∧ D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱
  action_entry_compatible : ∀ M, logT p M → w M ∈ D.level2 3 ∧ ∀ M', logT p M' → M ∣ M' → sameValueAt M (w M).1 (w M').1
  frob : 0 < e ∧ e ≤ E ∧ D.Hom D δ ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧ (∃ N ≤ E, Lower2 N δ) ∧ Lower2 (p ^ E) (δ ^ e) ∧
    IsIntegral ℤ ((p : ℚ) ^ c • δ) ∧ ∀ M, logT p M → Eqv p M (queryKey (w M).1 * δ ^ e) (queryKey (γ M ^ (c * e) * (w M).1))
  one : ∀ j : ℕ, ∃ (d : ℕ) (A : SquareMatrix D.n ℤ), d.Coprime (3 * r₀) ∧ let M := (3 * r₀) ^ (j + 1)
    (d : ℚ) • (queryKey (w M).1 * δ - queryKey (γ M ^ c * (w M).1)) = (M : ℚ) • queryKey A
  step : ∀ M, logT p M → ForwardStep C v E M y (act2 (w M) x) ∧ ForwardStep C v E M (act2 (w M) x) y
  fix : ∀ M, logT p M → ∀ a, matrixCentralizer a ∈ 𝔱 → ∀ i, (M : ℤ) ∣ (γ M *ᵥ (w M).1 *ᵥ a - (w M).1 *ᵥ a) i
section
variable (D : Datum2) (r₀ : ℕ) [Fact r₀.Prime]
def residualTerm2 (h : Vec2 D.n ℚ_[r₀]) : Prop :=
  ∃ s : Finset ℤ, Polynomial.aeval (ad D.L ℚ_[r₀] h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0
def CentralizerWitnessesForSeparableAdjoints (U₀ : RationalSubspace D.n) : Prop := ∀ a : Vec2 D.n ℚ_[r₀], (minpoly ℚ_[r₀] (ad D.L ℚ_[r₀] a)).Separable →
  (∀ x ∈ U₀, ad D.L ℚ_[r₀] a *ᵥ (fun i => (x i : ℚ_[r₀])) ∈
    Submodule.span ℚ_[r₀] ((fun (x : Vec2 D.n ℚ) i => (x i : ℚ_[r₀])) '' (U₀ : Set (Vec2 D.n ℚ)))) →
  ∃ h h', residualTerm2 D r₀ h ∧ residualTerm2 D r₀ h' ∧ ad D.L ℚ_[r₀] h *ᵥ a = 0 ∧
    (∀ b b', ad D.L ℚ_[r₀] h *ᵥ b = 0 → ad D.L ℚ_[r₀] h *ᵥ b' = 0 → ad D.L ℚ_[r₀] b *ᵥ b' = 0) ∧
    ∀ b, ad D.L ℚ_[r₀] a *ᵥ b = 0 ↔ ad D.L ℚ_[r₀] h' *ᵥ b = 0
def Condition (y : Vec2 D.n ℝ) : Prop := ∃ U₀, D.IsAdmissibleExtension U₀ y ∧ CentralizerWitnessesForSeparableAdjoints D r₀ U₀
end
def uniformPrimeForSubspacePoints : Prop := ∀ D U₀, Top.boundedSubspaceWithPrime D U₀ → ∃ (r₀ : ℕ) (_ : Fact r₀.Prime), 2 < r₀ ∧ ∀ y ∈ D.X, y ∈ project2 U₀ → Condition D r₀ y
def weightedSimplex (r₀ : ℕ) (γ : ℕ → SquareMatrix D.n ℤ) (t : Vec2 D.n ℤ) : Prop := ∃ m : ℕ, ∀ a b : Vec2 D.n ℤ, ∀ j : ℕ, ad D.L ℤ t *ᵥ a = 0 →
  ad D.L ℤ t *ᵥ b = 0 → (∀ i, (r₀ : ℤ) ^ (j + m) ∣ (γ (r₀ ^ (j + m)) *ᵥ a - a) i ∧
    (r₀ : ℤ) ^ (j + m) ∣ (γ (r₀ ^ (j + m)) *ᵥ b - b) i) → ∀ i, (r₀ : ℤ) ^ j ∣ (ad D.L ℤ a *ᵥ b) i
def GaloisPreservesIntegerSteps (S : Scheme2) : Prop := ∀ (D : Datum2) σ y u U, (S.C D).GaloisCompatibleData σ y y u → D.IsAdmissibleExtension U y → IsModularlyIntertwined u U U
def uniformAuxiliaryPrimeGenerators (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c c' : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧
  ∀ p (v : RulePiece p) y γ, Condition D r₀ y → sameValueAt r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → Good (S.C D) v y → (S.C D).GaloisCompatibleData v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, shareChannel (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ coordWeight c p ∧ boundedIntegralGeneratorData p (p ^ c') γ w δ
def BoundedSplitDataTransport (S : Scheme2) : Prop := UniformDedekindZetaZeroFreeRegion → ∀ D, Top.IsVariableOrZero D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : Vec2 D.n ℤ) (B : ℕ), Condition D r₀ y → (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → D.IsAdmissibleExtension U y → D.PrimePowerOrbitLocalSpec U B →
  (∀ i, |t i| ≤ B) → matrixCentralizer t ∈ U → (∀ a ∈ U, ad D.L ℚ (matrixCentralizer t) *ᵥ a = 0) →
  (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (matrixCentralizer t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ k₁ ≤ c' * Module.finrank ℚ k ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧
    ∀ p (v : RulePiece p) γ, ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).GaloisCompatibleData v.σ y y γ → sameValueAt r₀ (γ r₀) 1 → weightedSimplex r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, shareChannel (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ coordWeight c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        Transfer4.Sub p E U t y x γ w 𝔱
def UnipotentClosureVanishing (S : Scheme2) : Prop := ∀ D y k, (S.C D).Support2 k y → ∀ l (v : RulePiece l), ∃ (s : ℕ) (Z : Fin s → Vec2 D.n ℂ) (g : SquareMatrix D.n ℂ),
  (∀ i, Z i ∈ Submodule.span ℂ (permutationTags '' (project2 (D.partner y) : Set (Vec2 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ (A : SquareMatrix D.n ℚ) (Q : MvPolynomial (Fin D.n × Fin D.n) ℂ),
    (∀ a, A *ᵥ a ∈ Submodule.span ℚ {b | ∃ x ∈ D.partner y, ∃ x' ∈ D.partner y, b = ad D.L ℚ x *ᵥ x'}) →
    (∀ σ u, (∀ a ∈ k, σ a = a) → (S.C D).GaloisCompatibleData σ y y u → Filter.Tendsto (fun j => v.ν (MvPolynomial.eval
      (fun i => ((queryKey (u (l ^ j)) * A) i.1 i.2 : ℂ)) Q)) Filter.atTop (nhds 0)) →
    ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval (fun i =>
      (g * (1 + (z - 1) • D.bracket2 y + (z⁻¹ - 1) • D.pm y) * g⁻¹ * A.map (Rat.cast : ℚ → ℂ)) i.1 i.2) Q = 0

variable {l : ℕ} (H : WeightedLieData n l) (Ψ : Set (Fin l → ℤ)) {R : Type} [CommRing R]
def rangeSubfield2 (A : Subring R) : Submonoid (SquareMatrix n R) := Submonoid.closure {g | (∃ (lam : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧
  u⁻¹.1 ∈ A ∧ g = H.scale2 lam u) ∨ ∃ i, H.wt i ≠ 0 ∧ H.wt i ∈ Ψ ∧ ∃ a ∈ A, ∃ h, 2 * h = 1 ∧
    g = 1 + a • ad H.L R (Pi.single i 1) + (h * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2}
def InDoubleCoset (A : Subring R) (μ : Fin l → ℤ) (ϖ : Rˣ) (b : SquareMatrix n R) : Prop :=
  ∃ k ∈ rangeSubfield2 H Ψ A, ∃ k' ∈ rangeSubfield2 H Ψ A, b = k * H.scale2 μ ϖ * k'
def isPrimrecApproximation (A : Subring R) (ϖ : Rˣ) (lam : Fin l → ℤ) (k : SquareMatrix n R) : Prop :=
  k ∈ rangeSubfield2 H Ψ A ∧ H.scale2 (-lam) ϖ * k * H.scale2 lam ϖ ∈ rangeSubfield2 H Ψ A
def Loc (Q : ∀ {n l : ℕ} (_ : WeightedLieData n l) (_ : Set (Fin l → ℤ)) (_ : ℕ) (F : Type) [Field F], ValuationSubring F → Fˣ → Prop) :
    Prop := ∀ n l (H : WeightedLieData n l) (Ψ : AddSubgroup (Fin l → ℤ)),
  (∀ i, ad H.L ℤ (Pi.single i 1) ^ 3 = 0 ∨ H.wt i = 0) → (killingMatrix2 H.L ℚ).det ≠ 0 →
  (∀ f : Fin n → ℤ, (∀ i j k, H.L.c i k j ≠ 0 → f k = f i + f j) → ∃ lam, ∀ i, f i = H.wt i ⬝ᵥ lam) →
  ∃ c : ℕ, ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ) (hϖ : ϖ.1 ∈ O),
    IsLocalRing.maximalIdeal O = Ideal.span {⟨ϖ.1, hϖ⟩} → IsNoetherianRing O → IsUnit (c.factorial : O) →
    Q H Ψ c F O ϖ
def CartanDoubleCosetRefinement : Prop := Loc fun H Ψ _ _ _ O ϖ => ∀ μ lam b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → InDoubleCoset H Ψ O.toSubring μ ϖ b →
  InDoubleCoset H Ψ O.toSubring μ ϖ (H.scale2 (-lam) ϖ * b * H.scale2 lam ϖ) → ∃ μ' k₀ k k',
    (∃ w ∈ rangeSubfield2 H Ψ O.toSubring, ∀ u, w * H.scale2 μ u = H.scale2 μ' u * w) ∧ isPrimrecApproximation H Ψ O.toSubring ϖ lam k₀ ∧
    isPrimrecApproximation H Ψ O.toSubring ϖ (lam + μ') k ∧ isPrimrecApproximation H Ψ O.toSubring ϖ lam k' ∧ b = k₀ * k * H.scale2 μ' ϖ * k'
def PolynomialDeformationToTorus : Prop := Loc fun H Ψ c F _ O ϖ => ∀ lam k, isPrimrecApproximation H Ψ O.toSubring ϖ lam k → ∃ B : SquareMatrix _ (Polynomial F),
  (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ (B.map (Polynomial.eval 1)).IsDiag ∧
    isPrimrecApproximation H Ψ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) lam B
def DiagonalAndIrreducibleGenerateGL2 : Prop := ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → ∀ G : Subgroup (GL (Fin 2) (ZMod p)),
  (∀ g : GL (Fin 2) (ZMod p), g.1.IsDiag → g ∈ G) →
  (∃ h ∈ G, h.1.trace ≠ 0 ∧ ∀ a : ZMod p, (h.1 - a • (1 : SquareMatrix 2 (ZMod p))).det ≠ 0) → G = ⊤

end PureShimura2.SourceHypotheses
