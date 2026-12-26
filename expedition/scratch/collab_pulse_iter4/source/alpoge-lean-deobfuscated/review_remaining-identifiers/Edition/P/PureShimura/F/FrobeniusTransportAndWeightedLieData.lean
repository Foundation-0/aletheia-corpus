/- Reading edition
Defines Frobenius-type absolute value data, p-adic steps and shared channel conditions on
Lie algebra lattices, weighted Lie structures with torus elements, and double-coset
conditions for parahoric-type subgroups.
-/

import P.PureShimura.Z.ZilberPinkReductionInputs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Transfer4
open Matrix Complex Datum2

structure RulePiece (p : ℕ) where
  ν : AbsoluteValue ℂ ℝ
  σ : ℂ ≃+* ℂ
  add7 : IsNonarchimedean ν
  hp : p.Prime ∧ ν p = (p : ℝ)⁻¹
  fr : ∀ a, ν (σ a) = ν a ∧ (ν a ≤ 1 → ν (σ a - a ^ p) < 1)
variable {D : Datum2} (C : D.ThetaFamilyData) {p n : ℕ} (v : RulePiece p)
def realMatrix (α : SquareMatrix n ℚ) : SquareMatrix n ℝ := α.map Rat.cast
def queryKey (A : SquareMatrix n ℤ) : SquareMatrix n ℚ := A.map Int.cast
def Lower2 (N : ℕ) (α : SquareMatrix n ℚ) : Prop := 0 < N ∧ α.det ≠ 0 ∧ ∃ A B, queryKey A = (N : ℚ) • α ∧ queryKey B = (N : ℚ) • α⁻¹
def Eqv (p M : ℕ) (α β : SquareMatrix n ℚ) : Prop := ∃ (j : ℕ) (A : SquareMatrix n ℤ), (p : ℚ) ^ j • (α - β) = (M : ℚ) • queryKey A
def logT (p M : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M.Coprime p
def digitIndex (y : Vec2 D.n ℝ) : ℝ := ⨆ i, v.ν (C.θ 3 y i)
def Good (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ T ∈ C.𝒯 3, v.ν (∏ i ∈ T, C.θ 3 y i) = digitIndex C v y ^ T.card) ∧
  ∀ τ : ℂ ≃+* ℂ, (∀ a, v.ν (τ a) = v.ν a) → ∀ i j, τ (C.θ 3 y i / C.θ 3 y j) = C.θ 3 y i / C.θ 3 y j
def CoordDual (M κ : ℕ) (f : Vec2 D.n ℝ → ℂ) : Prop := f ∈ D.polynomialGrowthFunctions ∧ (∀ y ∈ D.X, v.ν (f y) ≤ digitIndex C v y ^ κ) ∧
  ∀ γ ∈ D.level2 M, ∀ y ∈ D.X, ∀ s : ℂ, C.θ 3 (act2 γ y) = s • C.θ 3 y → f (act2 γ y) = s ^ κ * f y
def IsAdaptedPoint (D : Datum2) (f : Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) (m : ℕ) : Prop :=
  Asymptotics.IsBigO (nhdsWithin y D.X) f fun x => ‖x - y‖ ^ m
def ForwardStep (E M : ℕ) (y₀ y₁ : Vec2 D.n ℝ) : Prop := ∀ κ m f, CoordDual C v M κ f → IsAdaptedPoint D f y₀ m → ∃ (α : SquareMatrix D.n ℚ) (j : ℕ),
  D.Hom D α ∧ p ^ j ≤ E ∧ Lower2 (p ^ j) α ∧ Eqv p M α 1 ∧
    v.ν (f (realMatrix α *ᵥ y₁)) ≤ digitIndex C v (realMatrix α *ᵥ y₁) ^ κ * (p : ℝ) ^ ((E * κ : ℝ) - m / E)
structure shareChannel (y : Vec2 D.n ℝ) (γ : ℕ → SquareMatrix D.n ℤ) (c E e : ℕ) (x : Vec2 D.n ℝ) (w : ℕ → IntGL D.n) (𝔱 : RationalSubspace D.n)
    (δ₀ δ : SquareMatrix D.n ℚ) : Prop where
  tor : D.IsAdmissibleExtension 𝔱 x ∧ (∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧ ∀ a, a ∈ 𝔱 ↔ δ₀ *ᵥ a = a
  reg : D.Hom D δ₀ ∧ ∃ N ≤ E, Lower2 N δ₀
  action_entry_compatible : ∀ M, logT p M → w M ∈ D.level2 3 ∧ ∀ M', logT p M' → M ∣ M' → sameValueAt M (w M).1 (w M').1
  frob : 0 < e ∧ e ≤ E ∧ D.Hom D δ ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧ (∃ N ≤ E, Lower2 N δ) ∧ Lower2 (p ^ E) (δ ^ e) ∧
    ∀ M, logT p M → Eqv p M (queryKey (w M).1 * δ ^ e) (queryKey (γ M ^ (c * e) * (w M).1))
  step : ∀ M, logT p M → ForwardStep C v E M y (act2 (w M) x) ∧ ForwardStep C v E M (act2 (w M) x) y
  fix : ∀ M, logT p M → ∀ a, matrixCentralizer a ∈ 𝔱 → ∀ i, (M : ℤ) ∣ (γ M *ᵥ (w M).1 *ᵥ a - (w M).1 *ᵥ a) i
def Sub (p E : ℕ) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (y x : Vec2 D.n ℝ) (γ : ℕ → SquareMatrix D.n ℤ) (w : ℕ → IntGL D.n) (𝔱 : RationalSubspace D.n) : Prop :=
  x ∈ D.subspaceSlice U y ∧ 𝔱 ≤ U ∧ (∀ M, logT p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, queryKey (w M).1 *ᵥ a ∈ U) ∧
  ∀ (N : ℕ) (g : SquareMatrix D.n ℚ), logT p N → D.Hom D g → g *ᵥ matrixCentralizer t = matrixCentralizer t → Lower2 N g → (∃ A, queryKey (γ (N ^ 2)) * g = g * queryKey A) →
    Set.encard {Λ : Set (SquareMatrix D.n ℚ) | ∃ (s : SquareMatrix D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ Lower2 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : SquareMatrix D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * queryKey (w (N ^ 2))⁻¹.1 * g * queryKey A}} ≤ E
def weightedSimplex (γ : ℕ → SquareMatrix D.n ℤ) (t : Vec2 D.n ℤ) : Prop := ∃ m : ℕ, ∀ a b : Vec2 D.n ℤ, ∀ j : ℕ, ad D.L ℤ t *ᵥ a = 0 →
  ad D.L ℤ t *ᵥ b = 0 → (∀ i, (3 : ℤ) ^ (j + m) ∣ (γ (3 ^ (j + m)) *ᵥ a - a) i ∧ (3 : ℤ) ^ (j + m) ∣ (γ (3 ^ (j + m)) *ᵥ b - b) i) →
    ∀ i, (3 : ℤ) ^ j ∣ (ad D.L ℤ a *ᵥ b) i
def boundedIntegralGeneratorData (p E : ℕ) (γ : ℕ → SquareMatrix D.n ℤ) (w : ℕ → IntGL D.n) (δ : SquareMatrix D.n ℚ) : Prop :=
  (UniformDedekindZetaZeroFreeRegion → ∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, Lower2 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧
  ∀ (N : ℕ) (g : SquareMatrix D.n ℚ), logT p N → D.Hom D g → Lower2 N g → (∃ A, queryKey (γ (N ^ 2)) * g = g * queryKey A) →
    Set.encard {Λ : Set (SquareMatrix D.n ℚ) | ∃ s ∈ Algebra.adjoin ℚ {δ}, ∃ d : ℕ, D.Hom D s ∧ d.Coprime N ∧ Lower2 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : SquareMatrix D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * queryKey (w (N ^ 2))⁻¹.1 * g * queryKey A}} ≤ E
def coordWeight (c p : ℕ) : ℕ := c * p ^ c * ∏ i ∈ Finset.Icc 1 c, (p ^ i - 1) ^ c
def uniformAuxiliaryPrimeGenerators (P : Datum2 → Prop) (S : Scheme2) : Prop := ∀ D, P D → ∃ (c : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧
  ∀ p (v : RulePiece p) y γ, c < p → v.σ ζ = ζ → Good (S.C D) v y → (S.C D).GaloisCompatibleData v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, shareChannel (S.C D) v y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ coordWeight c p ∧ boundedIntegralGeneratorData p (p ^ c) γ w δ
def BoundedSplitDataTransport (P : Datum2 → Prop) (S : Scheme2) : Prop := UniformDedekindZetaZeroFreeRegion → ∀ D, P D → ∃ c : ℕ, 0 < c ∧ ∀ y k η U (t : Vec2 D.n ℤ) (B : ℕ), (S.C D).Support2 k y →
  (S.C D).HasIntegralHeightBound k y η → D.IsAdmissibleExtension U y → D.PrimePowerOrbitLocalSpec U B → (∀ i, |t i| ≤ B) → matrixCentralizer t ∈ U → (∀ a ∈ U, ad D.L ℚ (matrixCentralizer t) *ᵥ a = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c ∧ Module.finrank ℚ k₁ ≤ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧
    ∀ p (v : RulePiece p) γ, ¬ p ∣ r → (∀ a ∈ k ⊔ k₁, v.σ a = a) → (S.C D).GaloisCompatibleData v.σ y y γ → weightedSimplex γ t →
      ∃ E e x w 𝔱 δ₀ δ, shareChannel (S.C D) v y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ coordWeight c p ∧ (E : ℝ) ≤ (X + p) ^ c ∧ Sub p E U t y x γ w 𝔱
def UnipotentClosureVanishing (S : Scheme2) : Prop := ∀ D y k, (S.C D).Support2 k y → ∀ l (v : RulePiece l), ∃ (s : ℕ) (Z : Fin s → Vec2 D.n ℂ) (g : SquareMatrix D.n ℂ),
  (∀ i, Z i ∈ Submodule.span ℂ (permutationTags '' (project2 (D.partner y) : Set (Vec2 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℂ,
    (∀ σ u, (∀ a ∈ k, σ a = a) → (S.C D).GaloisCompatibleData σ y y u → Filter.Tendsto
      (fun j => v.ν (MvPolynomial.eval (fun i => (u (l ^ j) i.1 i.2 : ℂ)) Q)) Filter.atTop (nhds 0)) →
    ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval
      (fun i => (g * (1 + (z - 1) • D.bracket2 y + (z⁻¹ - 1) • D.pm y) * g⁻¹) i.1 i.2) Q = 0

structure WeightedLieData (n l : ℕ) where
  L : LieLattice2 n
  wt : Fin n → Fin l → ℤ
  inducedMap : ∀ i j k, L.c i k j ≠ 0 → wt k = wt i + wt j
  one : ∀ i j, wt i = wt j → wt i ≠ 0 → i = j
  isCartan : ∀ i j, wt i = 0 → ad L ℤ (Pi.single i 1) *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)}
variable {l : ℕ} (H : WeightedLieData n l) {R : Type} [CommRing R]
def WeightedLieData.scale2 (lam : Fin l → ℤ) (ϖ : Rˣ) : SquareMatrix n R := diagonal fun i => ((ϖ ^ (H.wt i ⬝ᵥ lam) : Rˣ) : R)
def WeightedLieData.K (A : Subring R) : Submonoid (SquareMatrix n R) := Submonoid.closure {g | (∃ (lam : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧ u⁻¹.1 ∈ A ∧
  g = H.scale2 lam u) ∨ ∃ i, H.wt i ≠ 0 ∧ ∃ a ∈ A, ∃ h, 2 * h = 1 ∧
    g = 1 + a • ad H.L R (Pi.single i 1) + (h * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2}
def WeightedLieData.InDoubleCoset (A : Subring R) (μ : Fin l → ℤ) (ϖ : Rˣ) (b : SquareMatrix n R) : Prop :=
  ∃ k ∈ H.K A, ∃ k' ∈ H.K A, b = k * H.scale2 μ ϖ * k'
def BoundedModelPairsExist : Prop := ∀ n l (H : WeightedLieData n l) (μ : Fin l → ℤ), (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → (∀ i, ad H.L ℤ (Pi.single i 1) ^ 3 = 0 ∨
    H.wt i = 0) → (killingMatrix2 H.L ℚ).det ≠ 0 → ∃ c : ℕ, ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ) (hϖ : ϖ.1 ∈ O),
  IsLocalRing.maximalIdeal O = Ideal.span {⟨ϖ.1, hϖ⟩} → IsNoetherianRing O → IsUnit (c.factorial : O) →
  ∀ lam b, H.InDoubleCoset O.toSubring μ ϖ b → H.InDoubleCoset O.toSubring μ ϖ (H.scale2 (-lam) ϖ * b * H.scale2 lam ϖ) →
    ∃ B : SquareMatrix n (Polynomial F), (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = b ∧
      (B.map (Polynomial.eval 1)).IsDiag ∧ let A := (Polynomial.mapRingHom O.subtype).range
      let π := Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ
      H.InDoubleCoset A μ π B ∧ H.InDoubleCoset A μ π (H.scale2 (-lam) π * B * H.scale2 lam π)

end PureShimura2.Transfer4
