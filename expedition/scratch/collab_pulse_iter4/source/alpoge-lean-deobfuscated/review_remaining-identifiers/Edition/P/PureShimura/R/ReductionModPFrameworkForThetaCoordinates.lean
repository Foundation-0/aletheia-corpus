/- Reading edition
Defines the p-adic reduction framework for theta coordinates. It covers local charts,
adapted congruence subgroups, Hecke compatibility and Frobenius-lift atlases, and packages
auxiliary hypotheses implying good-reduction statements for every scheme.
-/

import P.PureShimura.F.FiniteSiegelCellCover
import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.G.GradedFunctionAtlasesAndProjectiveEmbedding
import P.PureShimura.T.TopLevelFrameAndLiftSpecifications

set_option autoImplicit false
noncomputable section
namespace PureShimura2.normProduct
open Matrix MvPolynomial

structure Place2 (p : ℕ) where
  V : ValuationSubring ℂ
  lt : V.valuation p < 1
variable {p : ℕ} (v : Place2 p) {D : Datum2} (C : D.ThetaFamilyData)
def Place2.IsThetaFrobCongruent (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ v.V, v.V.valuation (σ x - x ^ p) < 1
def Place2.IsInertiaOnAlgebraic (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ v.V, v.V.valuation (σ x - x) < 1
abbrev queryKey {n : ℕ} (A : SquareMatrix n ℤ) : SquareMatrix n ℚ := A.map Int.cast
abbrev ratMatrixToComplex {n : ℕ} (A : SquareMatrix n ℚ) : SquareMatrix n ℂ := A.map Rat.cast
def translateWitt {D' : Datum2} (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : Vec2 D.n ℝ) : Vec2 D'.n ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def IsBoundedIsogeny (D D' : Datum2) (d : ℕ) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := 0 < d ∧ D.Hom D' α ∧ ∃ β, D'.Hom D β ∧
  β * α = 1 ∧ α * β = 1 ∧ ∀ i j, (d * α i j).den = 1 ∧ (d * β j i).den = 1
def Eqv {n : ℕ} (l M : ℕ) (α β : SquareMatrix n ℚ) : Prop := ∃ (k : ℕ) (A : SquareMatrix n ℤ), (l : ℚ) ^ k • (α - β) = (M : ℚ) • queryKey A
def IsAdapted (D : Datum2) (j : ℕ) (α β : SquareMatrix D.n ℚ) : Prop := ∀ x : Vec2 D.n ℂ, (∀ i, x i ∈ v.V) → (∀ y ∈ D.X, D.complexAdjoint y *ᵥ x = 0) →
  ∀ i, ∃ w ∈ v.V, (ratMatrixToComplex (α - β) *ᵥ x) i = p ^ j * w
def affineLineGrading (D : Datum2) (M j : ℕ) : Set (IntGL D.n) := {γ | γ ∈ D.level2 M ∧ IsAdapted v D j (queryKey γ.1) 1}
def LocalAlgebraicChart (i : Fin (C.r 3)) (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ C.θ 3 y i ≠ 0 ∧ (∀ j, C.θ 3 y j / C.θ 3 y i ∈ v.V) ∧
  ∃ T ∈ C.𝒯 3, ∀ j ∈ T, v.V.valuation (C.θ 3 y j / C.θ 3 y i) = 1
def inSomeLocalChart (y : Vec2 D.n ℝ) : Prop := ∃ i, LocalAlgebraicChart v C i y
def Control (M : ℕ) (i : Fin (C.r 3)) (f : Vec2 D.n ℝ → ℂ) : Prop := (∀ y, LocalAlgebraicChart v C i y → f y ∈ v.V) ∧
  ∀ y₀ ∈ D.X, C.θ 3 y₀ i ≠ 0 → ∃ (k : ℕ) (P Q : MvPolynomial (Fin (C.r M)) ℂ), P.IsHomogeneous k ∧ Q.IsHomogeneous k ∧
    eval (C.θ M y₀) Q ≠ 0 ∧ ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → f y * eval (C.θ M y) Q = eval (C.θ M y) P
def SubFamily (M j : ℕ) (y y' : Vec2 D.n ℝ) : Prop := ∃ i, LocalAlgebraicChart v C i y ∧ LocalAlgebraicChart v C i y' ∧ ∀ f, Control v C (M * p ^ j) i f →
  (∀ γ ∈ affineLineGrading v D M j, ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → f (act2 γ x) = f x) → v.V.valuation (f y - f y') < 1
def UniformResiduesBelowDepth (h : MvPolynomial (Fin (C.r 3)) v.V) (y : Vec2 D.n ℝ) : Prop :=
  ∃ i, LocalAlgebraicChart v C i y ∧ v.V.valuation (aeval (fun j => C.θ 3 y j / C.θ 3 y i) h) = 1
def ShiftChainCondition (M j : ℕ) : Prop := ∀ y y', SubFamily v C 3 0 y y' → (∃ γ ∈ D.level2 3, SubFamily v C M j (act2 γ y) y') ∧
  ∀ γ ∈ D.level2 3, SubFamily v C M j (act2 γ y) y → γ ∈ affineLineGrading v D M j
def SubFamilyIsogenyCompatible {D' : Datum2} (C' : D'.ThetaFamilyData) (M j d : ℕ) : Prop :=
  ∀ α y y', IsBoundedIsogeny D D' d α → SubFamily v C (M * d ^ 2) j y y' → SubFamily v C' M j (translateWitt α y) (translateWitt α y')
def IsFixedByInertia (M j : ℕ) : Prop := ∀ (k : IntermediateField ℚ ℂ) σ y u, (∀ i i', C.θ 3 y i / C.θ 3 y i' ∈ k) →
  (∀ x ∈ v.V, IsAlgebraic k x → v.V.valuation (σ x - x) < 1) → inSomeLocalChart v C y → C.GaloisCompatibleData σ y y u →
  sameValueAt M (u M) 1 ∧ IsAdapted v D j (queryKey (u (p ^ j))) 1
def coprimeLevelSet (n p : ℕ) : Set ℕ := {M | 0 < M ∧ ∀ l, l.Prime → l ∣ M → ¬ p ∣ l * Nat.card (GL (Fin n) (ZMod l))}
def GoodReductionAndHeckeBounds (S : Scheme2) : Prop := ∀ D D' : Datum2, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p, p.Prime → ¬ p ∣ N₀ → ∀ v : Place2 p,
  (∀ M ∈ coprimeLevelSet D.n p, ShiftChainCondition v (S.C D) (3 * M) 0 ∧ ∀ d ∈ coprimeLevelSet D.n p, SubFamilyIsogenyCompatible v (S.C D) (S.C D') (3 * M) 0 d) ∧
  (∀ d α y, IsBoundedIsogeny D D' d α → inSomeLocalChart v (S.C D) y → inSomeLocalChart v (S.C D') (translateWitt α y)) ∧ ∀ y ∈ D.X, D.sd y = 0 → inSomeLocalChart v (S.C D) y

def isAdaptedTripleBlock (c : Vec2 D.n ℝ) (𝔱 U : RationalSubspace D.n) : Prop := D.IsMinimalLie U c ∧ (∀ a ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U) ∧
  Module.finrank ℚ U = 3 * Module.finrank ℚ ↥(U ⊓ 𝔱) ∧ ∀ x ∈ U, IsNilpotent (ad D.L ℚ x) → x = 0
def IsAdaptedSelfCentralizingSubspace (D : Datum2) (c : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n) : Prop := D.IsAdmissibleExtension 𝔱 c ∧ (∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧
  D.pp c ≤ ⨆ U, ⨆ _ : isAdaptedTripleBlock c 𝔱 U, project2 U
def boundedCommonFieldExtension : Prop := ∀ D, Top.IsVariableOrZero D → ∃ 𝔱, IsAdaptedSelfCentralizingSubspace D D.y₀ 𝔱
def effectiveRealTailBounds : Prop := ∀ (L : Type) [Field L] [NumberField L] (ι : NumberField.RingOfIntegers L ≃+* NumberField.RingOfIntegers L),
  (∀ (τ : L →+* ℂ) a, τ (ι a : L) = starRingEnd ℂ (τ a)) → (∃ a, ι a ≠ a) → ∀ m : ℕ, 0 < m →
  ∃ (N₀ : ℕ) (f : Polynomial ℤ), 0 < N₀ ∧ f.Monic ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → (f.map (Int.castRingHom (ZMod p))).Splits →
    ∀ P : Ideal (NumberField.RingOfIntegers L), P.IsMaximal → (p : NumberField.RingOfIntegers L) ∈ P →
      ∃ a, a * ι a = p ^ 2 ∧ (m : NumberField.RingOfIntegers L) ∣ a - p ∧
        Ideal.span {a} * P.map ι = Ideal.span {(p : NumberField.RingOfIntegers L)} * P
def DiagonalTorsion (𝔱 : RationalSubspace D.n) (m : ℕ) (h : Vec2 D.n ℂ) (δ : SquareMatrix D.n ℚ) : Prop := (∃ j, IsBoundedIsogeny D D (p ^ j) δ) ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧
  Eqv p m δ 1 ∧ ∀ (x : Vec2 D.n ℂ) (k : ℤ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = (k : ℂ) • x → ratMatrixToComplex δ *ᵥ x = l • x →
    v.V.valuation l = v.V.valuation p ^ k
def ResidueProductClosure (r m : ℕ) (c : Vec2 D.n ℝ) (U : RationalSubspace D.n) : Prop := ∀ (k : ℕ) (h h' : MvPolynomial (Fin (C.r 3)) v.V),
  h.IsHomogeneous k → h'.IsHomogeneous k → (∃ y ∈ D.subspaceSlice U c, UniformResiduesBelowDepth v C h y) → (∃ y ∈ D.subspaceSlice U c, UniformResiduesBelowDepth v C h' y) →
  ∃ j α, IsBoundedIsogeny D D (r ^ j) α ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
    (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ UniformResiduesBelowDepth v C (h * h') (translateWitt α c)
def Frame2 (α : SquareMatrix D.n ℚ) (y : Vec2 D.n ℝ) : Prop := ∀ σ y' u, v.IsThetaFrobCongruent σ → C.GaloisCompatibleData σ y y' u → ∀ M j : ℕ, M.Coprime p →
  ∃ γ ∈ D.level2 3, SubFamily v C (3 * M) j (act2 γ (translateWitt α y)) y' ∧ Eqv p (3 * M) (queryKey γ.1 * α) (queryKey (u (3 * M))) ∧
    IsAdapted v D j (queryKey γ.1 * α) (queryKey (u (p ^ j)))
structure DiagonalFrameData (r m : ℕ) (c : Vec2 D.n ℝ) (𝔱 : RationalSubspace D.n) (δ : SquareMatrix D.n ℚ) : Prop where
  bounded_equiv_of_indep_specialization : DiagonalTorsion v 𝔱 m (Complex.I • permutationTags c) δ
  upperRay : ∀ h ∈ Submodule.span ℂ (permutationTags '' (project2 𝔱 : Set (Vec2 D.n ℝ))),
    (∀ (x : Vec2 D.n ℂ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k) → ∃ δ', DiagonalTorsion v 𝔱 m h δ'
  fix : ∀ σ, v.IsThetaFrobCongruent σ ∨ v.IsInertiaOnAlgebraic σ → σ (C.ζ 3) = C.ζ 3 ∧ ∃ u, C.GaloisCompatibleData σ c c u
  dense : ResidueProductClosure v C r m c ⊤ ∧ ∀ U, isAdaptedTripleBlock c 𝔱 U → ResidueProductClosure v C r m c U ∧ ∀ y ∈ D.subspaceSlice U c, inSomeLocalChart v C y
  expTower : ∀ M j : ℕ, M.Coprime p → ShiftChainCondition v C (3 * M) j ∧ IsFixedByInertia v C M j ∧ ∀ d : ℕ, d.Coprime p → SubFamilyIsogenyCompatible v C C (3 * M) j d
  hLiftCongr : Frame2 v C δ c ∧ ∃ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) v.V), h.IsHomogeneous k ∧ UniformResiduesBelowDepth v C h c ∧
    ∀ y, UniformResiduesBelowDepth v C h y → ∃ γ ∈ D.level2 3, Frame2 v C (δ * queryKey γ.1) y
  valuationBound2 : ∀ σ u (π : ℂ), v.IsInertiaOnAlgebraic σ → C.GaloisCompatibleData σ c c u → π ^ (p - 1) = -p → ∀ i j, v.V.valuation
    ((ratMatrixToComplex (queryKey (u p)) - (1 + (σ π / π - 1) • D.pm c + (π / σ π - 1) • D.bracket2 c)) i j) < 1

structure GradedPairingData where
  N : ℕ
  L : LieLattice2 N
  w : Fin N → Fin 3
  inducedMap : ∀ a b c, L.c a c b ≠ 0 → (w c : ℕ) + 1 = w a + w b
  m : ℕ
  low : Fin m ≃ {a // w a = 0}
variable [Fact p.Prime] (s : GradedPairingData)
def isScaledLieCompatible {R : Type} [CommRing R] (k : R) (G : SquareMatrix s.N R) : Prop := ∀ x, k • (G * ad s.L R x) = ad s.L R (G *ᵥ x) * G
def Frame (y : Vec2 D.n ℝ) (E : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop := E.rank = s.N ∧
  (∀ x, E * ad D.L ℂ x = ad s.L ℂ (E *ᵥ x) * E) ∧ (∀ x, E *ᵥ x = 0 ↔ ∀ y' ∈ D.X, D.complexAdjoint y' *ᵥ x = 0) ∧
    (E * D.bracket2 y).rank = s.m ∧ ∀ a, (s.w a ≠ 2 → E a ᵥ* D.bracket2 y = 0) ∧ (s.w a = 0 → E a ᵥ* D.pm y = E a)
structure GaussianRayAgreement (M : ℕ) where
  R : Type
  [ring : CommRing R]
  torsion_bound_of_projection_inputs : IsAdicComplete (Ideal.span {(p : R)}) R
  eq_one_of_pow_eq_one_of_reduction : IsRegular (p : R)
  t : Fin s.m → R
  intervalProjection2 : ∃ f : MvPolynomial (Fin s.m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)
  d : Fin s.m → Derivation ℤ R R
  dt : ∀ i j, d i (t j) = if i = j then 1 else 0
  A : Fin s.m → Vec2 s.N R
  hgIntegrable : ∀ i j a, d i (A j a) - d j (A i a) = (ad s.L R (A i) *ᵥ A j) a
  hsCompat : IsUnit (Matrix.of fun i j => A i (s.low j).1).det
  On2 : (R →+* v.V) → Vec2 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ → Prop
  ex : ∀ x x' y E, On2 x y E → (∀ c, (∀ i, d i c = 0) → x' c = x c) → ∃ y' E', On2 x' y' E'
  fr : ∀ x y E, On2 x y E → inSomeLocalChart v C y ∧ Frame s y E ∧ ∀ y' E', On2 x y' E' ↔
    ∃ γ ∈ D.level2 M, y' = act2 γ y ∧ E' * γ.1.map (Int.cast : ℤ → ℂ) = E
  additional_joint_input_proof : ∀ x y E, On2 x y E → ∀ y', SubFamily v C M 0 y y' ↔
    ∃! x', (∃ E', On2 x' y' E') ∧ ∀ f, v.V.valuation (x f - x' f : ℂ) < 1
attribute [instance] GaussianRayAgreement.ring
variable {v C s} {M M' : ℕ} (a : GaussianRayAgreement v C s M) (b : GaussianRayAgreement v C s M')
def Flat (η : b.R →+* a.R) (G : SquareMatrix s.N a.R) : Prop := ∀ i,
  G.map (a.d i) + G * ad s.L a.R (a.A i) = ad s.L a.R (∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c)) * G
def FieldInequalityAt (k : ℕ) (η : b.R →+* a.R) (G : SquareMatrix s.N a.R) (α : SquareMatrix D.n ℚ) (x : a.R →+* v.V) (y : Vec2 D.n ℝ) : Prop :=
  ∃ E E', a.On2 x y E ∧ b.On2 (x.comp η) (translateWitt α y) E' ∧ (k : ℂ) • (E' * ratMatrixToComplex α) = G.map (fun f => (x f : ℂ)) * E
def Lift (φ : a.R →+* a.R) : Prop := ∀ f, φ f - f ^ p ∈ Ideal.span {(p : a.R)}
def constrainedValue (φ : a.R →+* a.R) (G : SquareMatrix s.N a.R) : Prop := Flat a a φ G ∧ isScaledLieCompatible s (p : a.R) G ∧
  ∃ g : GL (Fin s.N) a.R, G = diagonal (fun c => (p : a.R) ^ (2 - s.w c : ℕ)) * g.1
def isWeightTriangular {R : Type} [CommRing R] (G : SquareMatrix s.N R) : Prop := ∀ c c', s.w c < s.w c' → G c c' = 0
def Over (η : b.R →+* a.R) (c : GL (Fin s.N) a.R) (α : SquareMatrix D.n ℚ) : Prop := Flat a b η c.1 ∧ isWeightTriangular c.1 ∧ isScaledLieCompatible s 1 c.1 ∧
  ∀ x y E, a.On2 x y E → FieldInequalityAt a b 1 η c.1 α x y
def jets : List (Fin s.m) → SquareMatrix s.N a.R
  | [] => 1
  | i :: l => (jets l).map (a.d i) + jets l * ad s.L a.R (a.A i)
def generated_app (I : Fin s.m → ℕ) : List (Fin s.m) := (List.finRange s.m).flatMap fun i => List.replicate (I i) i
def ThetaRatioCoordinates (i : Fin (C.r 3)) (f : Fin (C.r 3) → a.R) : Prop :=
  ∀ x y E, a.On2 x y E → LocalAlgebraicChart v C i y ∧ ∀ j, (x (f j) : ℂ) = C.θ 3 y j / C.θ 3 y i
def hasAnalyticSubringModel (i : Fin (C.r 3)) (f : Fin (C.r 3) → a.R) : Prop := ∃ R₀ : Subring a.R, (∀ j, f j ∈ R₀) ∧
  (∀ j, a.t j ∈ R₀ ∧ ∀ c, a.A j c ∈ R₀) ∧ (∀ h, ∃ h₀ ∈ R₀, (p : a.R) ∣ h - h₀) ∧ ∀ x y E w, a.On2 x y E → D.LocalModelGrowth w → w 0 = y →
    ∃ (ξ : ℂ → a.R → ℂ) (F : ℂ → Matrix (Fin s.N) (Fin D.n) ℂ), (∀ h, ξ 0 h = x h) ∧ F 0 = E ∧ ∀ᶠ z in nhds (0 : ℂ),
      Frame s (w z) (F z) ∧ (∀ j, ξ z (f j) = C.θ 3 (w z) j / C.θ 3 (w z) i) ∧
      (∀ h ∈ R₀, (∀ j, a.d j h ∈ R₀) ∧ HasDerivAt (ξ · h) (∑ j, deriv (ξ · (a.t j)) z * ξ z (a.d j h)) z ∧
        ∀ h' ∈ R₀, ξ z (h + h') = ξ z h + ξ z h' ∧ ξ z (h * h') = ξ z h * ξ z h') ∧ ∀ c k, HasDerivAt (F · c k)
          ((ad s.L ℂ (∑ j, deriv (ξ · (a.t j)) z • fun c' => ξ z (a.A j c')) * F z) c k) z
variable (v C s)
structure FrobeniusAtlasData (δ : SquareMatrix D.n ℚ) (𝒜 : ∀ M, Set (GaussianRayAgreement v C s M))
    (Φ : ∀ {M} (a : GaussianRayAgreement v C s M), (a.R →+* a.R) → SquareMatrix s.N a.R) : Prop where
  all : ∀ a ∈ 𝒜 3, ∀ x, ∃ y E, a.On2 x y E
  cover : ∀ M y, M.Coprime p → inSomeLocalChart v C y → ∃ a ∈ 𝒜 (3 * M), ∃ x E, a.On2 x y E
  exists_lift_over : ∀ M d α y, ∀ b ∈ 𝒜 (3 * M), ∀ x' E', M.Coprime p → d.Coprime p → IsBoundedIsogeny D D d α → y ∈ D.X → b.On2 x' (translateWitt α y) E' →
    ∃ a ∈ 𝒜 (3 * M * d ^ 2), ∃ x η c, (∃ E, a.On2 x y E) ∧ x.comp η = x' ∧ Over a b η c α
  nat : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ η c α d, d.Coprime p → IsBoundedIsogeny D D d α → Over a b η c α → ∀ φ, Lift b φ → ∃ φ', Lift a φ' ∧
    φ'.comp η = η.comp φ ∧ (Φ b φ).map η * c.1 = c.1.map φ' * Φ a φ'
  phi : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ (∃ x y E, a.On2 x y E) ∧ ∀ φ, Lift a φ → constrainedValue a φ (Φ a φ)
  ord : ∀ a ∈ 𝒜 3, ∀ φ, Lift a φ → isWeightTriangular (Φ a φ) → ∀ x y E, a.On2 x y E →
    ∃ γ ∈ D.level2 3, Frame2 v C (δ * queryKey γ.1) y ∧ FieldInequalityAt a a p φ (Φ a φ) (δ * queryKey γ.1) x y
  can : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ x y E, Lift a φ → a.On2 x y E →
    IsUnit (x (Matrix.of fun c c' : {c // s.w c = 2} => Φ a φ c.1 c'.1).det) →
    ∃ b ∈ 𝒜 M, ∃ η c x' φ', Over b a η c 1 ∧ (∃ E', b.On2 x' y E') ∧ RingHom.comp x' η = x ∧ Lift b φ' ∧ isWeightTriangular (Φ b φ')
  sig : ∀ σ (σ' : v.V →+* v.V) M y₀ liftedPoint4 u₀, v.IsThetaFrobCongruent σ ∨ v.IsInertiaOnAlgebraic σ → (∀ x, (σ' x : ℂ) = σ x) → C.GaloisCompatibleData σ y₀ liftedPoint4 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) ∧
      (∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ) ∧
      ∀ x y E y' u, a.On2 x y E → C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) (u₀ M) → ∃ E', b.On2 ((σ'.comp x).comp ι.toRingHom) y' E'
  fn : ∀ M, ∀ a ∈ 𝒜 M, ∃ i f, ThetaRatioCoordinates a i f ∧ hasAnalyticSubringModel a i f ∧ ∀ g, Control v C M i g → ∃ (n : ℕ) (c : Fin n → v.V) (h : Fin n → a.R),
    ∀ x y E, a.On2 x y E → g y = (∑ l, c l * x (h l) : v.V)
  arithmetic_action_preserves_curve : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, ThetaRatioCoordinates a i f → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (ξ : a.R →+* LaurentSeries k), (∃ T ∈ C.𝒯 3, ∀ j ∈ T, ξ (f j) ≠ 0 ∧ ∀ j', ξ (f j') ≠ 0 → (ξ (f j)).order ≤ (ξ (f j')).order) →
    ∃ b ∈ 𝒜 M, ∃ c ∈ 𝒜 M, ∃ η η' g g' baseHom2, ∃ ζ : b.R →+* PowerSeries k, Over c a η g 1 ∧ Over c b η' g' 1 ∧
      RingHom.comp baseHom2 η = ξ ∧ RingHom.comp baseHom2 η' = (algebraMap (PowerSeries k) (LaurentSeries k)).comp ζ
  uniformExponent : ∃ k : ℕ, ∀ M j α, IsBoundedIsogeny D D (p ^ j) α → ∀ a ∈ 𝒜 M, ∀ i f, ThetaRatioCoordinates a i f →
    ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B) (On2 : (B →+* v.V) → Vec2 D.n ℝ → Prop) (e : ℕ) (g : Fin (C.r 3) → B),
      ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧
      (∀ x y E, a.On2 x y E → ∃ x', RingHom.comp x' ι = x ∧ On2 x' y) ∧
      (∀ x' y, On2 x' y → ∀ l, (x' (g l) : ℂ) * (D.idx5 (ratMatrixToComplex α) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (translateWitt α y) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
        ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
  radius2 : ∀ M, ∀ a ∈ 𝒜 M, ∀ e : ℕ, 0 < e → ∃ c : ℕ, ∀ I, ∃ Q : SquareMatrix s.N a.R,
    p ^ (c + (∑ i, I i) / e) • jets a (generated_app I) = (∏ i, (I i).factorial) • Q
  binomialMatrix : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ φ', Lift a φ → Lift a φ' → ∀ q : (Fin s.m → ℕ) → a.R,
    (∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) → ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ Q : SquareMatrix s.N a.R, Φ a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (jets a (generated_app I)).map φ) * Φ a φ =
        p ^ k • Q
def DefiningMatrixHeightBound (S : Scheme2) : Prop := ∀ D c 𝔱, IsAdaptedSelfCentralizingSubspace D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : GradedPairingData) (r N₀ : ℕ) (f : Polynomial ℤ), r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : Place2 p, (∀ M ∈ coprimeLevelSet D.n p, IsFixedByInertia v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, DiagonalFrameData v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, FrobeniusAtlasData v (S.C D) s δ 𝒜 Φ))
def FrobeniusLiftStatement2 (S : Scheme2) : Prop := ∀ D D' α z c 𝔱, Top.HasCompatibleGaloisLift D D' α z → IsAdaptedSelfCentralizingSubspace D' c 𝔱 → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p, p.Prime → ¬ p ∣ N₀ →
  ∀ v : Place2 p, ∀ M ∈ coprimeLevelSet D'.n p, IsFixedByInertia v (S.C D) M 0
def allAuxiliaryInputs : Prop := CharacterizationStatement ∧ PrimeFiltrationFamily ∧ ThetaAlgebraicityFromTorsion ∧ GaloisTransportOfLieDomains ∧ GaloisTransportOfHomomorphisms ∧ StabilizerFixesCentralizerModLevel ∧ LevelThreeSpecialSetSpec ∧ H.PowerGrowthBound ∧ H.GaloisEquivThetaRatios ∧
  LinearGroup.ProductDatumExists ∧ LinearGroup.hasSizeBound ∧ LinearGroup.PairedLeafTransport ∧ LinearGroup.positiveRepresentationTraceBounds ∧ LinearGroup.BoundedSymplecticDiagonalization ∧ LinearGroup.LeafIsExpOrbit ∧ LinearGroup.LinearLeafMapIntoTarget ∧ EntrywiseAnalyticAt.integralityFromGrowthBound
def goodReductionFromInputs : Prop := allAuxiliaryInputs → ∀ S, GoodReductionAndHeckeBounds S
def ReductionImpliesTailBounds : Prop := allAuxiliaryInputs → ∀ S, GoodReductionAndHeckeBounds S → effectiveRealTailBounds
def DefiningMatrixHeightBoundFromInputs : Prop := allAuxiliaryInputs → effectiveRealTailBounds → ∀ S, GoodReductionAndHeckeBounds S → DefiningMatrixHeightBound S
def FinalSchemeStatementAssembly : Prop := allAuxiliaryInputs → ∀ S, GoodReductionAndHeckeBounds S → DefiningMatrixHeightBound S → FrobeniusLiftStatement2 S

end PureShimura2.normProduct
