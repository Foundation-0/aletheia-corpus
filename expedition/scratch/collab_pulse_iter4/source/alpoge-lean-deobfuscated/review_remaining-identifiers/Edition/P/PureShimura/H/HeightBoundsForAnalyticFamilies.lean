/- Reading edition
Defines bracket closed subspaces, orbit covers, polynomial height bounds, analytic family
covers and valuation closeness used to state height and prime counting hypotheses for the
main argument.
-/

import P.PureShimura.S.SmallPrimeLevelGaloisStructures

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H
open Matrix Complex MvPolynomial PureShimura2.Datum2 Filter Topology Metric
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval diagonalEqualizer HasPermutationExpansion IC ImportedModel SeparatedByPoints IsSaturated2)
open Siegel2.uniformHeightOrSubspace (IsHeightBounded3 complexify2 IsSmallRationalPoint upperRay IsSpanQuotient upper_companion IsValuationCompatible netParams shiftedRenamedPoly IsInertiaOnAlgebraic)
open Siegel2.AnalyticUniformization (upperHalf)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum ThetaCoordinateChange ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
variable (D : Datum2)
def Eqv (κ : ℝ) (y y' : Vec2 D.n ℝ) : Prop := ∀ x, x ⬝ᵥ D.twistedKillingForm y' *ᵥ x ≤ κ * (x ⬝ᵥ D.twistedKillingForm y *ᵥ x) ∧ x ⬝ᵥ D.twistedKillingForm y *ᵥ x ≤ κ * (x ⬝ᵥ D.twistedKillingForm y' *ᵥ x)
def IsSubalgebraAdmissible (U : RationalSubspace D.n) (y : Vec2 D.n ℝ) : Prop := D.IsAdmissibleExtension U y ∧ ∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.partner y
def Small2 (y : Vec2 D.n ℝ) (Y : ℝ) : Prop := ∃ (U : RationalSubspace D.n) (X : ℕ), U ≠ ⊥ ∧ D.IsMinimalLie U y ∧ U ≤ D.partner y ∧ D.PrimePowerOrbitLocalSpec U X ∧ (X : ℝ) ≤ Y
def HasTaggedMatrixLimit (β : ℂ → Vec2 D.n ℝ) (b : Vec2 D.n ℝ) : Prop := b ∈ D.X ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def SourceCodeIndex (β : ℂ → Vec2 D.n ℝ) : Prop := ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ ∈ D.level2 3, ‖act2 γ (β (y * I))‖ ≤ B
structure pairConsistencyIndicator (g : ActionDatum) where
  pt : Bool → Point3 g → Vec2 D.n ℝ
  ρ : Bool → SubFamily g →* D.level2 3
  mem : ∀ j, ∀ v ∈ g.X, pt j v ∈ D.X ∧ ∀ γ, pt j (act5 γ v) = act2 (ρ j γ).1 (pt j v)
  hAnalytic2 : ∀ j, AnalyticOnNhd ℂ (fun v => D.co D.y₀ (pt j v)) g.X
variable {D} {g : ActionDatum}
def IsFiniteUpToGroup {d e : Type} (X : ℝ) (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)) : Prop :=
  ∀ w, ∃ T : Finset (StepFiber g e), (T.card : ℝ) ≤ X ∧ (∀ q ∈ T, (w, q) ∈ S) ∧ ∀ q, (w, q) ∈ S → ∃ γ ∈ Γ, actFiber γ q ∈ T
def IsUpperRayLift {d e : Type} [Fintype e] (S : Set (ParameterFiberPair g (Option d) e)) (r : ℝ) (y : d → ℂ) (β : ℂ → StepFiber g e) : Prop :=
  AnalyticOnNhd ℂ β upperHalf ∧ ∀ u ∈ upperHalf, (upperRay r y u, β u) ∈ S
def HasSubalgebraBound {d e : Type} (R : pairConsistencyIndicator D g) (c₀ : ℕ) (X : ℝ) (S : Set (ParameterFiberPair g d e)) : Prop := ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, IsSmallRationalPoint Z p.1 →
  (∃ N, D.KernelTestBounds (R.pt false p.2.1) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧ ∃ γ ∈ D.level2 3, ‖act2 γ (R.pt false p.2.1)‖ ≤ Real.exp ((X + Z) ^ c₀)
structure ParabolicData {d e : Type} [Fintype e] (R : pairConsistencyIndicator D g) (h : MvPolynomial (Option d) ℂ) (S : Set (ParameterFiberPair g (Option d) e))
    (Γ : Subgroup (SubFamily g)) (X r : ℝ) (y : d → ℂ) (n : ℕ) (β : Fin n → ℂ → StepFiber g e) (remaining_condition : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < r
  ne : ∀ u ∈ upperHalf, eval (upperRay r y u) h ≠ 0
  card : (n : ℝ) ≤ X
  monoElt : ∀ i, IsUpperRayLift S r y (β i)
  all : ∀ β', IsUpperRayLift S r y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ upperHalf, β' u = actFiber γ (β i u)
  existsUnique_lift2 : ∀ u ∈ upperHalf, ∀ q, (upperRay r y u, q) ∈ S → ∃ β', IsUpperRayLift S r y β' ∧ β' u = q
  remaining_condition : ∀ i, 0 < remaining_condition i ∧ (remaining_condition i : ℝ) ≤ X ∧ ∀ u ∈ upperHalf, β i (u + remaining_condition i) = actFiber (T i).1 (β i u)
  wittVariables : ∀ i j, IsNilpotent ((R.ρ j (T i)).1.1 - 1)
  lim : ∀ i j, R.ρ j (T i) = 1 → ∃ b, HasTaggedMatrixLimit D (fun u => R.pt j (β i u).1) b
  nonvanishing_short_word : ∀ i j, SourceCodeIndex D (fun u => R.pt j (β i u).1) → R.ρ j (T i) = 1
def lam (R : pairConsistencyIndicator D g) (l : ℕ) (v v' : SquareMatrix D.n (ZMod l)) (κ : D.level2 3) (T γ : SubFamily g) : Bool → Prop
  | true => gatherAt l (R.ρ true γ * κ * (R.ρ false γ)⁻¹).1.1 * v = v' * gatherAt l (R.ρ true γ * κ * (R.ρ false γ)⁻¹).1.1
  | false => Commute (gatherAt l (R.ρ false (γ * T * γ⁻¹)).1.1) v
def FinitenessStatement2 : Prop := ∀ (D : Datum2) (c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (g : ActionDatum) (R : pairConsistencyIndicator D g) (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (ParameterFiberPair g (Option d) e)) (Γ : Subgroup (SubFamily g)), 2 ≤ X → IsHeightBounded3 X h →
  MvPolynomial.X none ∣ h → IsEquivariantSheetCover (complexify2 h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, sameValueAt 4 (R.ρ j γ).1.1 1) → IsFiniteUpToGroup X S Γ →
  HasSubalgebraBound R c₀ X S → ∃ r y n β remaining_condition T, ParabolicData R (complexify2 h) S Γ X r y n β remaining_condition T ∧
    ∀ s ∈ S, ∀ U (N : ℕ) v (K : ℕ) (κ : Fin n → D.level2 3), IsSubalgebraAdmissible D U (R.pt false s.2.1) → D.IsCellProjection U N v → (N : ℝ) ≤ Real.exp X →
      Small2 D (R.pt false s.2.1) (X ^ c) ∨ ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → ∀ i v',
          ((∃ b, HasTaggedMatrixLimit D (fun u => R.pt false (β i u).1) b ∧ HasTaggedMatrixLimit D (fun u => R.pt true (β i u).1) (act2 (κ i).1 b)) →
            R.pt true s.2.1 ≠ act2 (κ i).1 (R.pt false s.2.1) → IsSpanQuotient K c fun γ : Γ => lam R l (gatherAt l v) v' (κ i) (T i) γ true) ∧
          (R.ρ false (T i) ≠ 1 → IsSpanQuotient K c fun γ : Γ => lam R l (gatherAt l v) v' (κ i) (T i) γ false)

variable (C : D.ThetaFamilyData) {m n : ℕ}
structure BoundedIndexData (m : ℕ) where
  (z ζ : Fin m)
  χ : Bool → Fin m
  u : Bool → Fin (C.r 3) → Fin m
  ρ : Fin (C.r 3) → Fin m
  μ : Finset (Fin (C.r 3)) → Fin m
  c₀ : Fin (C.r 3)
  t : Bool
variable {C} (I : BoundedIndexData C m)
def Is {F : Type} [CommRing F] (X : ℕ) (ξ : Fin m → F) : Prop :=
  (∃ T ∈ C.𝒯 3, ∃ A ≤ X, (I.t → A = 0) ∧ ∀ j, ξ (I.χ j) * ∏ c ∈ T, ξ (I.u j c) = ξ I.z ^ A) ∧
  (I.t → (∃ c, ξ I.z = ξ (I.u false c) - ξ (I.u true c)) ∧ ∀ c, ξ (I.u false c) - ξ (I.u true c) = ξ I.z * ξ (I.ρ c)) ∧
  (¬ I.t → ∀ T ∈ C.𝒯 3, ∏ c ∈ T, ξ (I.u false c) = ξ I.z * ξ (I.μ T))
def FieldInequalityAt (ζ : ℂ) (x : Bool → Vec2 D.n ℝ) (ξ : Fin m → ℂ) : Prop := ξ I.ζ = ζ ∧
  ∀ j, x j ∈ D.X ∧ C.θ 3 (x j) I.c₀ ≠ 0 ∧ ∀ c, ξ (I.u j c) = embed2 (C.θ 3) I.c₀ (x j) c
section
variable {ζ : ℂ} {m₀ l Y : ℕ} (Λ : BoxOutputIndex C ζ m₀ l Y) (v v' : SquareMatrix D.n (ZMod l)) {F : Type} [Field F]
abbrev BoxOutputIndex.A := Fin m₀ × Fin Λ.k
def IsTranslationBound (U : Bool → Λ.A → F) (O : ValuationSubring F) (g : Λ.G) : Prop := ∀ a, O.valuation (U false a - Λ.slotDegree g (U true) a) < 1
def fiberTranslationCentralizer (g : Λ.G) : Prop := ∃ E, ¬ l ∣ E ∧ Commute (Λ.red g ^ E) v
def ValuationallyClose {A : Type} (ξ : Fin m → F) (U U' : A → F) (O : ValuationSubring F) : Prop := ∀ P Q : MvPolynomial (Fin m ⊕ A) ℤ,
  (aeval (Sum.elim ξ U) P = 0 ↔ aeval (Sum.elim ξ U') P = 0) ∧ (aeval (Sum.elim ξ U) P / aeval (Sum.elim ξ U) Q ∈ O →
    O.valuation (aeval (Sum.elim ξ U') P / aeval (Sum.elim ξ U') Q - aeval (Sum.elim ξ U) P / aeval (Sum.elim ξ U) Q) < 1)
def SubmoduleModel (ξ : Fin m → F) (U : Bool → Λ.A → F) (O : ValuationSubring F) : Bool → Prop
  | true => ∃ g, IsTranslationBound Λ U O g ∧ Λ.red g * v = v' * Λ.red g
  | false => ∀ g, ValuationallyClose ξ (U false) (Λ.slotDegree g (U false)) O → fiberTranslationCentralizer Λ v g
structure BoundedRepresentation (L : Type) [Field L] where
  U : Bool → Λ.A → L
  j : L →+* ℂ
  x : Bool → Vec2 D.n ℝ
variable {Λ} {L : Type} [Field L] [CharZero L]
def BoundedRepresentation.IsSpecialization3 (G : BoundedRepresentation Λ L) (φ : L → ℂ) (x : Bool → Vec2 D.n ℝ) : Prop := ∀ j a, φ (G.U j a) = Λ.U I.c₀ (x j) a
def BoundedRepresentation.withinBounds (G : BoundedRepresentation Λ L) (ξ : Fin m → L) : Prop := FieldInequalityAt I ζ G.x (fun i => G.j (ξ i)) ∧ G.IsSpecialization3 I G.j G.x
def BoundedRepresentation.K (G : BoundedRepresentation Λ L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (baseKernel T) L :=
  IntermediateField.adjoin (baseKernel T) (Set.range ξ ∪ Set.range (G.U false) ∪ Set.range (G.U true))
variable (Λ)
def relMatrix (P : ℕ) (x : Bool → Vec2 D.n ℝ) (S : Fin m → ℂ) (w : ValuationSubring ℂ) : Bool → Prop
  | true => ∀ g, IsTranslationBound Λ (fun j => Λ.U I.c₀ (x j)) w g → Λ.red g * v = v' * Λ.red g
  | false => ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (ξ : Fin m → L) (G : BoundedRepresentation Λ L) (ev : IC (Set.range ξ) →+* ℂ),
      G.withinBounds I ξ → G.IsSpecialization3 I (val ev) x → (∀ i, val ev (ξ i) = S i) →
      (∀ f : MvPolynomial (Fin m) ℤ, HasPermutationExpansion f P (2 ^ P) → aeval S f = 0 → aeval ξ f = 0) → ∃ s : Finset (IC (Set.range ξ)),
        ∀ (τ : L ≃+* L) g, (∀ i, τ (ξ i) = ξ i) → (∀ a ∈ s, w.valuation (val ev (τ a - a)) < 1) →
          (∀ a, τ (G.U false a) = Λ.slotDegree g (G.U false) a) → fiberTranslationCentralizer Λ v g
structure GaussianFiltrationData (ζ : ℂ) (x : Bool → Vec2 D.n ℝ) (S : Fin m → ℂ) (X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : integralClosureSubring T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : ImportedModel S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, HasPermutationExpansion Q X (2 ^ X) ∧ T 0 = ξ I.z * aeval ξ Q
  loc : FieldInequalityAt I ζ x S
  ty : Is I X ξ
end
def kernelLevelBound (C : D.ThetaFamilyData) : Prop := ∃ c : ℕ, ∀ y k η, C.Support2 k y → C.HasIntegralHeightBound k y η →
  ∃ N, D.KernelTestBounds y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def CanonicalHeights2 : Prop := ForAllLevels fun D C ζ => ∀ m n, kernelLevelBound C → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : BoundedIndexData C m) x S X Z (T : Fin (n + 1) → L) ξ ev N U N₀ v (K : ℕ), GaussianFiltrationData I ζ x S X Z T ξ ev N → X ^ c ≤ Z →
  IsSubalgebraAdmissible D U (x false) → D.IsCellProjection U N₀ v → N₀ ≤ 2 ^ X →
  Small2 D (x false) (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (levelPowerOperator : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < levelPowerOperator ∧ levelPowerOperator ≤ 2 ^ (X + K) ^ c ∧ ∀ m₀ l Y (Λ : BoxOutputIndex C ζ m₀ l Y), l.Prime → ¬ l ∣ levelPowerOperator → 2 ≤ Y →
    ∃ (G : BoundedRepresentation Λ L) (altEval : integralClosureSubring T →+* ℂ) (O : ValuationSubring L), GaussianFiltrationData I ζ x S X Z T ξ altEval N ∧ G.withinBounds I ξ ∧ G.IsSpecialization3 I (val altEval) x ∧
      SeparatedByPoints T (G.K T ξ) (T 0 * aeval T J) ∧ Siegel2.FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) O ∧
      (I.t → ∀ σ : L ≃ₐ[baseKernel T] L, O.valuation (σ (ξ I.z)) < 1 → ∃ g, IsTranslationBound Λ G.U (Siegel2.uniformHeightOrSubspace.bracket2 O σ) g) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[baseKernel T] L), B.card * K ≤ c * Module.finrank (baseKernel T) (G.K T ξ) ∧ IsSaturated2 O B ∧
        ∀ σ : L ≃ₐ[baseKernel T] L, O.valuation (σ (ξ I.z)) < 1 → SubmoduleModel Λ (gatherAt l v) v' ξ G.U (Siegel2.uniformHeightOrSubspace.bracket2 O σ) I.t → upper_companion (G.K T ξ) σ ∈ B
def isValuationSeparated (ζ : ℂ) (m₀ c₁ P : ℕ) (x : Bool → Vec2 D.n ℝ) {k : ComplexSubfield} (y : Fin m → k) (v : SquareMatrix D.n ℤ) (𝒬 : Finset ℕ)
    (w : ℕ → ValuationSubring k) : Prop :=
  (∀ p ∈ 𝒬, p.Prime ∧ (w p).valuation (p : k) < 1 ∧ (∀ i, y i ∈ w p) ∧ (w p).valuation (y I.z) < 1) ∧
  ∀ l Y (Λ : BoxOutputIndex C ζ m₀ l Y), l.Prime → P < l → 2 ≤ Y → ∃ (N₁ : ℕ) (v' : _), 0 < N₁ ∧ N₁ ≤ 2 ^ (P + Y) ^ c₁ ∧ ∀ p ∈ 𝒬, ¬ p ∣ N₁ →
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w p → relMatrix I Λ (gatherAt l v) v' P x (fun i => y i) O I.t
def SchemeClassFromZeroBound : Prop := ForAllLevels fun D C ζ => ∀ m₀ m c₁, kernelLevelBound C → HasSmallPrimeLevelStructure C ζ m₀ → ∃ c : ℕ, ∀ (I : BoundedIndexData C m) x (k : ComplexSubfield) [NumberField k]
  (y : Fin m → k) U (N P : ℕ) v 𝒬 w, FieldInequalityAt I ζ x (fun i => y i) → Is I P y → y I.z ≠ 0 → IsSubalgebraAdmissible D U (x false) → D.IsCellProjection U N v →
  2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P → isValuationSeparated I ζ m₀ c₁ P x y v 𝒬 w →
  Small2 D (x false) (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
end PureShimura2.H
