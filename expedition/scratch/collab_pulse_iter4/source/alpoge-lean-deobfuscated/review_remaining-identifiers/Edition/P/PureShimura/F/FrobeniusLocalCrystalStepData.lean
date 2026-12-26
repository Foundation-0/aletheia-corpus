/- Reading edition
Defines local chart data for weighted Lie automorphisms, p-adic Frobenius lifts and Taylor
transport, special point records over adelic matrices, and the statement that a compatible
Frobenius step family exists for large primes.
-/

import P.PureShimura.F.FrobeniusAndCartanCoreStatements
import P.PureShimura.A.AdicFamilyCoverAxioms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
open Transfer4 (RulePiece WeightedLieData)
open Lie (isAutomorphismMatrix)

section
variable (p : ℕ) {n l m : ℕ} (H : WeightedLieData n l) (μ : Fin l → ℤ) (Λ : FiniteGrowthAlgebra.AuxVar2 l) {A R : Type} [CommRing A] [CommRing R]
def isLatticeAutomorphism (g : SquareMatrix n A) : Prop := isAutomorphismMatrix H.L g ∧ ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ Λ
def isWeightTriangular (g : SquareMatrix n A) : Prop := ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → g i j = 0
def hCofWeight (A : Type) [CommRing A] : SquareMatrix n A := diagonal fun i => (p : A) ^ (1 - H.wt i ⬝ᵥ μ).toNat
def HasIndexFactorization (G : SquareMatrix n A) : Prop := ∃ g, isLatticeAutomorphism H Λ g ∧ G = hCofWeight p H μ A * g
def Intertwining2 (φ : A →+* A) (G G' c : SquareMatrix n A) : Prop := G' * c = c.map φ * G
def weightOneMinor (G : SquareMatrix n A) : A := (G.submatrix (fun i : {i // H.wt i ⬝ᵥ μ = 1} => i.1) fun i => i.1).det
def ActiveKeysBounded (X : Vec2 n A) : Prop := ∀ i, X i ≠ 0 → H.wt i ⬝ᵥ μ = -1 ∧ H.wt i ∈ Λ
def ex (X : Vec2 n A) : SquareMatrix n A := 1 + ad H.L A X + Ring.inverse (2 : A) • ad H.L A X ^ 2
def AsympMonotone (I : Ideal A) (x x' : R →+* A) : Prop := ∀ f, x' f - x f ∈ I
def TorsionApproximation (A : Type) [CommRing A] : Prop := IsRegular (p : A) ∧ IsAdicComplete (Ideal.span {(p : A)}) A
def Lift (φ : A →+* A) : Prop := ∀ f, φ f - f ^ p ∈ Ideal.span {(p : A)}
def isChartPlace (I : Ideal A) (π : A) : Prop := IsRegular (p : A) ∧ IsRegular π ∧ IsAdicComplete I A ∧ (p : A) ∈ I ∧ π ∈ I ∧
  ∃ q : ℕ → A, (∀ j, (j + 1).factorial • q j = π ^ j) ∧ (∀ j, q (j + 1) ∈ I) ∧ ∀ k, ∀ᶠ j in Filter.atTop, q j ∈ I ^ k
structure LocalAlgebraicChart (n m : ℕ) (R : Type) [CommRing R] where
  t : Fin m → R
  d : Fin m → Derivation ℤ R R
  A : Fin m → Vec2 n R
  φ : R →+* R
  G : SquareMatrix n R
variable (a : LocalAlgebraicChart n m R)
structure LocalAlgebraicChart.withinBounds : Prop where
  pad : TorsionApproximation p R ∧ Lift p a.φ
  intervalProjection2 : ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I → ∀ (x : R →+* B) (τ : Fin m → B),
    (∀ i, τ i - x (a.t i) ∈ I) → ∃! x', AsympMonotone I x x' ∧ ∀ i, x' (a.t i) = τ i
  dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0
  sub : ∀ i c, a.A i c ≠ 0 → H.wt c ∈ Λ
  hgIntegrable : ∀ i j c, a.d i (a.A j c) - a.d j (a.A i c) = (ad H.L R (a.A i) *ᵥ a.A j) c
  hsCompat : ∃ e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}, IsUnit (Matrix.of fun i j => a.A i (e j).1).det
  flat : ∀ i, a.G.map (a.d i) + a.G * ad H.L R (a.A i) =
    ad H.L R (∑ j, a.d i (a.φ (a.t j)) • fun c => a.φ (a.A j c)) * a.G
  wn : HasIndexFactorization p H μ Λ a.G
def jets : List (Fin m) → SquareMatrix n R
  | [] => 1
  | i :: s => (jets s).map (a.d i) + jets s * ad H.L R (a.A i)
def IsPrimrecBoundedIndex (I : Ideal A) (x x' : R →+* A) (Y : SquareMatrix n A) : Prop := AsympMonotone I x x' ∧ ∃ q : (Fin m → ℕ) → A,
  (∀ J, (∏ i, (J i).factorial) • q J = ∏ i, (x' (a.t i) - x (a.t i)) ^ J i) ∧ ∀ k, ∀ᶠ N in Filter.atTop,
    FiniteGrowthAlgebra.EntrywiseCongrMod (I ^ k) Y (∑ J ∈ Fintype.piFinset fun _ => Finset.range N,
      q J • (jets H a ((List.finRange m).flatMap fun i => List.replicate (J i) i)).map x)
def IsLiftCompatible (φ : A →+* A) (x : R →+* A) (G : SquareMatrix n A) : Prop :=
  ∃ Y, IsPrimrecBoundedIndex H a (Ideal.span {(p : A)}) (x.comp a.φ) (φ.comp x) Y ∧ G = Y * a.G.map x
end
def ForAllLargePrimes (Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → ℕ → Prop) : Prop :=
  FiniteGrowthAlgebra.everyAtom fun H c Λ => ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → Q p H μ Λ c

instance (q : Nat.Primes) : Fact q.1.Prime := ⟨q.2⟩
abbrev HasBoundedProjectiveCoords (p : ℕ) := ∀ q : {q : Nat.Primes // q.1 ≠ p}, ℚ_[q.1.1]
structure TaggedSlotIndex where
  s : normProduct.GradedPairingData
  l : ℕ
  H : WeightedLieData s.N l
  μ : Fin l → ℤ
  hH : FiniteGrowthAlgebra.Std H ∧ H.L = s.L ∧ ∀ a, H.wt a ⬝ᵥ μ + 1 = (s.w a : ℕ)
structure Loc (p : ℕ) extends TaggedSlotIndex where
  v : RulePiece p
  cp : PadicFrobeniusLift.tailComplementSum v
  w : normProduct.Place2 p
  hMemIff14 : ∀ x, x ∈ w.V ↔ v.ν x ≤ 1
  K : Subfield ℂ
  σ : K ≃+* K
  hK : (∀ x, (σ x : ℂ) = v.σ x) ∧ ∀ x, x ∈ K ↔ ∀ ε : ℝ, 0 < ε →
    ∃ b ∈ Subfield.closure {ζ : ℂ | ∃ j : ℕ, j.Coprime p ∧ ζ ^ j = 1}, v.ν (x - b) < ε
  ϖ : Kˣ
  hϖ : ϖ.1 = p
section
variable {p : ℕ} (e : Loc p)
def Loc.W : ValuationSubring e.K := e.w.V.comap e.K.subtype
def Loc.ι : e.W →+* e.w.V := (e.K.subtype.comp e.W.subtype).codRestrict e.w.V fun a => a.2
def Loc.frobeniusOnValuationRing : e.W →+* e.W := (e.σ.toRingHom.comp e.W.subtype).codRestrict e.W fun a =>
  (e.hMemIff14 _).2 (((congrArg e.v.ν (e.hK.1 a)).trans (e.v.fr _).1).trans_le ((e.hMemIff14 _).1 a.2))
def Loc.modularRelationBound (Λ : FiniteGrowthAlgebra.AuxVar2 e.l) (μ' : Fin e.l → ℤ) (b h : SquareMatrix e.s.N e.K) : Prop := h ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ ∧
  PadicFrobeniusLift.InDoubleCoset e.H Λ e.W.toSubring e.ϖ μ' (h⁻¹ * b * h.map e.σ)
def Loc.iteratedTwist (b : SquareMatrix e.s.N e.K) : ℕ → SquareMatrix e.s.N e.K → SquareMatrix e.s.N e.K
  | 0, h => h
  | N + 1, h => b * (Loc.iteratedTwist b N h).map e.σ
def Loc.SizeAtMost2 (N : ℕ) (g : SquareMatrix e.s.N e.K) : Prop := ∀ i j, (p : e.K) ^ N * g i j ∈ e.W
def Loc.sameIntegralCoset (h h' : SquareMatrix e.s.N e.K) : Prop := ∃ k ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring, h' = h * k
end
structure DominatesLogIterates (D : Datum2) (C : D.ThetaFamilyData) extends TaggedSlotIndex where
  r : ℕ
  N₀ : ℕ
  K₁ : IntermediateField ℚ ℂ
  𝒢 : Set (normProduct.GlobalChartModel C s K₁ N₀)
  𝔱 : RationalSubspace D.n
  hundred_le_lam : normProduct.IsAdaptedSelfCentralizingSubspace D D.y₀ 𝔱
  local_spec_transfer : r.Prime ∧ 0 < N₀ ∧ 3 * r ∣ N₀ ∧ normProduct.FiniteIntegralCover C s 𝒢
  l₀ : ℕ
  H₀ : WeightedLieData D.n l₀
  P₀ : SquareMatrix D.n ℂ
  model_bound_of_growth_and_coordinates : FiniteGrowthAlgebra.Std H₀ ∧ IsUnit P₀ ∧ (∀ i j, IsAlgebraic ℚ (P₀ i j)) ∧ (∀ x, P₀ * ad H₀.L ℂ x = ad D.L ℂ (P₀ *ᵥ x) * P₀) ∧
    ∀ x, FiniteGrowthAlgebra.IsZeroWeightSupported H₀ x → P₀ *ᵥ x ∈ Submodule.span ℂ (permutationTags '' (project2 𝔱 : Set (Vec2 D.n ℝ)))
structure Environment (D : Datum2) (C : D.ThetaFamilyData) (p : ℕ) [Fact p.Prime] extends Loc p, DominatesLogIterates D C where
  δ : SquareMatrix D.n ℚ
  𝒜 : ∀ M, Set (normProduct.GaussianRayAgreement w C s M)
  Φ : ∀ {M} (a : normProduct.GaussianRayAgreement w C s M), (a.R →+* a.R) → SquareMatrix s.N a.R
  fix : ¬ p ∣ N₀ ∧ (∀ a ∈ K₁, v.σ a = a) ∧ ∀ i j, v.σ (P₀ i j) = P₀ i j
  exists_iterated_contraction : normProduct.ReductionSplitData w C r 3 D.y₀ 𝔱 δ
  approxData : normProduct.FullFamilyAxioms w C s H 𝒜 Φ 𝒢 r 3 D.y₀ 𝔱 δ
  rowSchedule : ∀ d α y, normProduct.IsBoundedIsogeny D D d α → normProduct.inSomeLocalChart w C y → normProduct.inSomeLocalChart w C (normProduct.translateWitt α y)
  cm : ∀ y ∈ D.X, D.sd y = 0 → normProduct.inSomeLocalChart w C y
  hPowLe45 : ¬ r ∣ 3
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : Environment D C p)
abbrev EnvironmentMatrix := Matrix (Fin e.s.N) (Fin D.n) ℂ
def Environment.selectCoordinateBlock {M : ℕ} (a : normProduct.GaussianRayAgreement e.w C e.s M) (φ : a.R →+* a.R) : LocalAlgebraicChart e.s.N e.s.m a.R := ⟨a.t, a.d, a.A, φ, e.Φ a φ⟩
def auxWidth {n : ℕ} (p : ℕ) (α : SquareMatrix n ℚ) : SquareMatrix n (HasBoundedProjectiveCoords p) := α.map fun x _ => (x : ℚ_[_])
def congruentModAwayFromP {n : ℕ} (M : ℕ) (a b : SquareMatrix n (HasBoundedProjectiveCoords p)) : Prop := ∀ i j q, ‖(a - b) i j q‖ ≤ ‖(M : ℚ_[q.1.1])‖
def HasTaggedMatrixLimit {n : ℕ} (u : ℕ → SquareMatrix n ℤ) (a : SquareMatrix n (HasBoundedProjectiveCoords p)) : Prop := ∀ M, 0 < M → M.Coprime p → congruentModAwayFromP M (auxWidth p (normProduct.queryKey (u M))) a
variable (D p) in
def LinearGroup : Set (SquareMatrix D.n (HasBoundedProjectiveCoords p)) := {a | ∃ d α k, normProduct.IsBoundedIsogeny D D d α ∧ a = auxWidth p α * k ∧
  ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.level2 3, congruentModAwayFromP M (auxWidth p (castMap2 γ)) k}
variable (D p) in
def levelCongruenceSet (M : ℕ) : Set (SquareMatrix D.n (HasBoundedProjectiveCoords p)) := {k | k ∈ LinearGroup D p ∧ congruentModAwayFromP M k 1 ∧ congruentModAwayFromP 1 k⁻¹ 0}
def Environment.hImageMem4 : Set (SquareMatrix D.n (HasBoundedProjectiveCoords p)) := {a | ∃ d α, ∃ k ∈ levelCongruenceSet D p 3, normProduct.IsBoundedIsogeny D D d α ∧ a = auxWidth p α * k ∧
  ∀ c ∈ e.𝒜 3, ∀ x y E, c.On2 x y E → ∃ g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ), E * normProduct.ratMatrixToComplex α = g * E}
structure CoordinateFamily where
  y : Vec2 D.n ℝ
  a : SquareMatrix D.n (HasBoundedProjectiveCoords p)
  E : EnvironmentMatrix e
variable {e}
def CoordinateFamily.withinBounds (P : CoordinateFamily e) : Prop := normProduct.inSomeLocalChart e.w C P.y ∧ P.a ∈ LinearGroup D p
def CoordinateFamily.rightMulA (P : CoordinateFamily e) (η : SquareMatrix D.n (HasBoundedProjectiveCoords p)) : CoordinateFamily e := ⟨P.y, P.a * η, P.E⟩
def CoordinateFamily.survives (g : SquareMatrix e.s.N e.K) (P : CoordinateFamily e) : CoordinateFamily e := ⟨P.y, P.a, g.map e.K.subtype * P.E⟩
def SingleStepContraction (d : ℕ) (P Q : CoordinateFamily e) : Prop := ∃ α, normProduct.IsBoundedIsogeny D D d α ∧ Q.y = normProduct.translateWitt α P.y ∧ Q.a = auxWidth p α * P.a ∧ Q.E * normProduct.ratMatrixToComplex α = P.E
def Eq (P Q : CoordinateFamily e) : Prop := ∃ d, d.Coprime p ∧ SingleStepContraction d P Q
def FieldInequalityAt (P : CoordinateFamily e) (c : normProduct.GaussianRayAgreement e.w C e.s 3) (x : c.R →+* e.w.V) (h : SquareMatrix e.s.N ℂ) : Prop := c ∈ e.𝒜 3 ∧ P.withinBounds ∧
  ∃ Q, Eq P Q ∧ Q.a ∈ levelCongruenceSet D p 3 ∧ ∃ E₀, c.On2 x Q.y E₀ ∧ Q.E = h * E₀
def IntegralChangeOfBasis (P Q : CoordinateFamily e) : Prop := ∃ P' Q', Eq P P' ∧ Eq Q Q' ∧ P'.a ∈ levelCongruenceSet D p 3 ∧ ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.level2 3,
  normProduct.SubFamily e.w C (3 * M) 0 (act2 γ P'.y) Q'.y ∧ congruentModAwayFromP (3 * M) (auxWidth p (castMap2 γ) * P'.a) Q'.a
def FormAlgebra (P Q : CoordinateFamily e) : Prop := IntegralChangeOfBasis P Q ∧ ∃ c x x' h φ, ∃ (π : e.w.V) (Y : SquareMatrix e.s.N e.w.V), FieldInequalityAt P c x (h * Y.map e.w.V.subtype) ∧
  FieldInequalityAt Q c x' h ∧ e.v.ν π.1 ^ (p - 1) < (p : ℝ)⁻¹ ∧ IsPrimrecBoundedIndex e.H (e.selectCoordinateBlock c φ) (Ideal.span {π}) x x' Y
def CombinedMaskIndex (P : CoordinateFamily e) (h b : SquareMatrix e.s.N e.K) : Prop := h ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ ∧ ∃ (c : normProduct.GaussianRayAgreement e.w C e.s 3) (x : c.R →+* e.W),
  FieldInequalityAt P c (e.ι.comp x) (h.map e.K.subtype) ∧ ∃ φ G, normProduct.Lift c φ ∧ IsLiftCompatible p e.H (e.selectCoordinateBlock c φ) e.frobeniusOnValuationRing x G ∧
    b * h.map e.σ * G.map e.W.subtype = (p : e.K) • h
structure IsUniformizerLike (Λ : FiniteGrowthAlgebra.AuxVar2 e.l) (P : CoordinateFamily e) where
  m : ℕ
  a : LocalAlgebraicChart e.s.N m (MvPowerSeries (Fin m) e.W)
  ok : a.withinBounds p e.H e.μ Λ ∧ (∀ i, a.t i = .X i ∧ a.φ (.X i) = .X i ^ p) ∧ ∀ x, a.φ (.C x) = .C (e.frobeniusOnValuationRing x)
  c : normProduct.GaussianRayAgreement e.w C e.s 3
  F : c.R →+* MvPowerSeries (Fin m) e.W
  k : SquareMatrix e.s.N (MvPowerSeries (Fin m) e.W)
  iso : isAutomorphismMatrix e.H.L k ∧ isWeightTriangular e.H e.μ k ∧ ∃ φ G, normProduct.Lift c φ ∧ IsLiftCompatible p e.H (e.selectCoordinateBlock c φ) a.φ F G ∧ Intertwining2 a.φ G a.G k
  h : SquareMatrix e.s.N e.K
  properties_of_route : h ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ ∧ ∃ P₀, FormAlgebra P P₀ ∧ FieldInequalityAt P₀ c (e.ι.comp (MvPowerSeries.constantCoeff.comp F))
    (h.map e.K.subtype * k.map fun f => ((MvPowerSeries.constantCoeff f : e.W) : e.K).1)
def IsUniformizerLike.On2 {Λ : FiniteGrowthAlgebra.AuxVar2 e.l} {P : CoordinateFamily e} (Δ : IsUniformizerLike Λ P) (ρ : ℝ) (U : CoordinateFamily e) (ev : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V)
    (g : SquareMatrix e.s.N ℂ) : Prop := IntegralChangeOfBasis P U ∧ (∀ x, ev (.C x) = e.ι x) ∧ (∀ i, e.v.ν (ev (.X i)).1 ≤ ρ) ∧ ρ < 1 ∧
  g ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ ∧ FieldInequalityAt U Δ.c (ev.comp Δ.F) (g * Δ.k.map fun f => (ev f).1)
def HasBoundedDuplicationModel (τ : ℂ ≃+* ℂ) (P Q : CoordinateFamily e) : Prop := ∃ c x x' h, FieldInequalityAt P c x h ∧ FieldInequalityAt Q c x' (h.map τ) ∧ (∀ f, (x' f : ℂ) = τ (x f)) ∧
  ∃ y' u u' E, C.GaloisCompatibleData τ P.y y' u ∧ HasTaggedMatrixLimit u u' ∧ Eq ⟨y', u' * P.a, E⟩ Q
variable (e)
structure TransitionSystem (c : ℕ) (Y : ℕ → CoordinateFamily e → SquareMatrix e.s.N e.K → CoordinateFamily e → Prop) : Prop where
  ex : ∀ N P h b h', CombinedMaskIndex P h b → e.modularRelationBound ⊤ e.μ b h' → e.SizeAtMost2 N (h⁻¹ * h') → ∃ Q, Y N P h' Q
  mk' : ∀ N P h b h' Q, CombinedMaskIndex P h b → Y N P h' Q → ∃ h'', CombinedMaskIndex Q h'' b ∧ e.sameIntegralCoset (e.iteratedTwist b N h') h''
  uniq : ∀ N P P' h' h'' Q Q', Y N P h' Q → Y N P' h'' Q' → FormAlgebra P P' → e.sameIntegralCoset h' h'' → FormAlgebra Q Q'
  hk : ∀ N P h' Q, ∀ η ∈ e.hImageMem4, Y N P h' Q → Y N (P.rightMulA η) h' (Q.rightMulA η)
  fr : ∀ N P h' Q, ∀ g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤, Y N P h' Q → Y N (P.survives g) (g * h') (Q.survives g)
  powAct : ∀ N P h' Q P' Q', Y N P h' Q → HasBoundedDuplicationModel e.v.σ P P' → HasBoundedDuplicationModel e.v.σ Q Q' → Y N P' (h'.map e.σ) Q'
  main_of_components5 : ∀ N P h b h' Q Λ (Δ : IsUniformizerLike Λ P) (Δ' : IsUniformizerLike Λ Q), CombinedMaskIndex P h b → Y N P h' Q → e.modularRelationBound Λ e.μ b Δ.h → e.modularRelationBound Λ e.μ b h' →
    ∃ U U' ev altEval g, Δ.On2 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧ Δ'.On2 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' altEval g ∧
      SingleStepContraction (p ^ (2 * N)) U U' ∧ ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
def forAllLargePrimeData (Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → ℕ → Prop) : Prop :=
  ∀ (D : Datum2) (C : D.ThetaFamilyData) (g : DominatesLogIterates D C), Top.IsVariableOrZero D → ∃ c, 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : Environment D C p), e.toDominatesLogIterates = g → c < p → Q e c
def HasModel2 : Prop := forAllLargePrimeData fun e c => ∃ Y, TransitionSystem e c Y

end PureShimura2.LatticeModel
