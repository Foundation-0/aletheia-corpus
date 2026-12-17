/- Reading edition
Defines bounded ideal membership, local Jacobian generation, linear normality, tangent
Plücker-type forms and integral certificates for homogeneous systems, and states criteria
relating them to smoothness, canonicity and good reduction.
-/

import P.Varieties.S.SpecializationHeightAndModelBounds
import P.Varieties.E.EffectiveFiniteIdealClassification
import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates

noncomputable section

open MvPolynomial SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta
open Filter hiding map

namespace ProjectiveVarieties2.E

section Interpolation4
variable {s N p : ℕ} {L J V ι : Type} [Field L] [Fintype J] [Fintype ι]

def HasBoundedDegreeCoeffsIn (Z : Set L) (b : ℕ) (q : MvPolynomial V L) : Prop := q.totalDegree ≤ b ∧ ∀ α, q.coeff α ∈ Z

def HasBoundedIdealRepresentation (Z : Set L) (b : ℕ) (H : J → Poly2 N L) (f : Poly2 N L) : Prop := ∃ q : J → Poly2 N L, (∀ j, HasBoundedDegreeCoeffsIn Z b (q j)) ∧ f = ∑ j, q j * H j

def withJacobianMinors (c : ℕ) (G : J → Poly2 N L) : J ⊕ (Fin c → J) × (Fin c → Fin N) → Poly2 N L := Sum.elim G fun u => jacobianMinor G u.1 u.2

def rangeWithZero (y : ι → L) : Set L := insert 0 (Set.range y)

def specializeForm (F : MultiForm s N L) (z : CoordIndex s N → L) : Poly2 N L := aeval (fun q => if q.1 = 0 then X q.2 else C (z q)) F

def CoordinateFamily (G : J → Poly2 N L) (x : Fin N → L) : Prop := x ≠ 0 ∧ ∀ j, eval x (G j) = 0

def HasTangentPluckerForms (n a b e : ℕ) (G : J → Poly2 N L) : Prop := ∃ γ : ChartPolynomialFamily N n a L,
  (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) ∧ ∀ x, CoordinateFamily G x → (∃ l S, eval x (γ l S) ≠ 0) ∧
    ∀ w : Fin (n + 1) → Fin N → L, (∀ i j, ∑ m, eval x (pderiv m (G j)) * w i m = 0) → ∀ l l' S S',
      x l' ^ e * (∏ t, (Matrix.of fun i j => w i (S' t j)).det) * eval x (γ l S) =
        x l ^ e * (∏ t, (Matrix.of fun i j => w i (S t j)).det) * eval x (γ l' S')

def JacobianMinorLocalGeneration (c d e : ℕ) (G : J → Poly2 N L) : Prop := ∀ x, CoordinateFamily G x → ∃ (ι : Fin c → J) (κ : Fin c → Fin N),
  eval x (jacobianMinor G ι κ) ≠ 0 ∧ ∀ j, HasBoundedIdealRepresentation Set.univ (e + d)
    (Sum.elim (G ∘ ι) fun w : Fin e → Fin N => ∏ i, (X (w i) - C (x (w i)))) (G j)

def LinearlyNormalAndGenerated (d e : ℕ) (G : J → Poly2 N L) : Prop := (∀ l : Fin N → L, (∀ x, CoordinateFamily G x → ∑ i, l i * x i = 0) → l = 0) ∧
  (∀ g : Fin N → Poly2 N L, (∀ l, (g l).IsHomogeneous (e + 1)) →
    (∀ x, CoordinateFamily G x → ∀ l l', x l' ^ e * eval x (g l) = x l ^ e * eval x (g l')) →
      ∃ f : Fin N → L, ∀ x, CoordinateFamily G x → ∀ l, eval x (g l) = x l ^ e * ∑ i, f i * x i) ∧
  ∀ f : Poly2 N L, f.IsHomogeneous d → (∀ x, CoordinateFamily G x → eval x f = 0) → HasBoundedIdealRepresentation Set.univ 0 G f

def GoodHomogeneousSystem (n d a b e : ℕ) (G : Fin (s + 1) → Poly2 N L) : Prop := (0 < d ∧ n + 1 ≤ N) ∧ (∀ j, (G j).IsHomogeneous d) ∧
  (∀ Y, matrixAction2 Y (determinantForm G) = 0 → Y = 0) ∧ JacobianMinorLocalGeneration (N - (n + 1)) d e G ∧ LinearlyNormalAndGenerated d e G ∧
    ((∀ l, HasBoundedIdealRepresentation Set.univ e (withJacobianMinors (N - (n + 1)) G) (X l ^ e)) → HasTangentPluckerForms n a b e G)

def HasIntegralGoodData (Z : Set L) (c e : ℕ) (F : MultiForm s N L) : Prop := (∀ α, F.coeff α ∈ Z) ∧ ∃ (z : Fin e → CoordIndex s N → L)
  (m : Fin N × Fin N → Fin e → L), (∀ t, (∀ q, z t q ∈ Z) ∧ ∀ u, m u t ∈ Z) ∧
    (∀ (Y : Matrix (Fin N) (Fin N) L) u, ∑ t, m u t * eval (z t) (matrixAction2 Y F) = Y u.1 u.2) ∧
      ∀ l, HasBoundedIdealRepresentation Z e (withJacobianMinors c fun t => specializeForm F (z t)) (X l ^ e)

def IsEffectiveCanonicalCertificate (Z : Set L) (n a b e e' : ℕ) (G : J → Poly2 N L) (γ : ChartPolynomialFamily N n a L) : Prop :=
  (∀ l S, (γ l S).IsHomogeneous (e' + a * (n + 1) + b) ∧ HasBoundedDegreeCoeffsIn Z e (γ l S)) ∧ ∀ l,
    (∃ h : (Fin (N - (n + 1)) → J) × (Fin (N - (n + 1)) → Fin N) → Poly2 N L,
      (∀ u, HasBoundedDegreeCoeffsIn Z e (h u) ∧ ∀ j, HasBoundedIdealRepresentation Z e (G ∘ u.1) (h u * G j)) ∧
        ∃ k ≤ e, HasBoundedIdealRepresentation Z e G (X l ^ k - ∑ u, h u * jacobianMinor G u.1 u.2)) ∧
    (∃ k ≤ e, HasBoundedIdealRepresentation Z e (Sum.elim G fun u : Fin N × _ => γ u.1 u.2) (X l ^ k)) ∧
    ∀ (ι : Fin (N - (n + 1)) → J) κ μ l₁ l₂ S S', ∃ k ≤ e, HasBoundedIdealRepresentation Z e G (X l ^ k * rel e' γ (G ∘ ι) κ μ l₁ l₂ S S')

def MonomialExponents (Z : Set L) (e : ℕ) (t : L) : Prop := ∃ a : Fin (e + 1) → L, (∀ k, a k ∈ Z) ∧ t ^ (e + 1) = ∑ k, a k * t ^ (k : ℕ)

def HasIntegralPointFrame (Z : Set L) (e : ℕ) (G : J → Poly2 N L) : Prop := ∃ P P' : Matrix (Fin N) (Fin N) L, P * P' = 1 ∧
  ∀ i, (∀ j, eval (P i) (G j) = 0) ∧ ∀ j, MonomialExponents Z e (P i j) ∧ MonomialExponents Z e (P' i j)

def HasScaledEffectiveCertificates (n a b e : ℕ) (G : J → Poly2 N L) (y : ι → L) : Prop := ∃ u, u ≠ 0 ∧ Vojta.Val e y u ∧
  (∃ e' ≤ e, ∃ γ, IsEffectiveCanonicalCertificate {t | Vojta.Val e y (u * t)} n a b e e' G γ) ∧ HasIntegralPointFrame {t | Vojta.Val e y (u * t)} e G

def HasBoundedCoordinateChange (e : ℕ) (F : MultiForm s N L) (y : ι → L) (τ : Fin p → L) : Prop := ∃ g g' : Matrix (Fin N) (Fin N) L, g * g' = 1 ∧
  (∀ i j, HasBoundedAlgebraicRelation e y (g i j)) ∧ ∀ α, HasBoundedAlgebraicRelation e τ ((linearSubst4 g F).coeff α)

open Classical in
def invOrOne (x : L) : L := if x = 0 then 1 else x⁻¹

open Classical in
def guardByZero (t : Fin p → L) (x : L) : L := if t = 0 then 1 else x

def HasBoundedFrameData (E e : ℕ) (y : ι → L) (τ : Fin p → L) : Prop := ∃ k ≤ e, ∃ q ≤ e, ∃ c ≤ e, ∃ m ≤ e, ∃ (f : Fin p → Fin k)
  (ξ : Fin k → L) (z : Fin q → L) (v : Fin q → Fin k → L) (t : Fin c → Fin q → Fin p → L) (π : (Fin m → Fin p) → L),
    Vojta.GridBoundary E ξ ∧ f.Injective ∧ τ = ξ ∘ f ∧ π ≠ 0 ∧ (∀ I, HasBoundedRationalExpression e y (π I)) ∧ (∀ i, ξ i ≠ 0 ∧ HasBoundedRationalExpression e y (ξ i)) ∧
    (∀ l, z l ≠ 0 ∧ HasBoundedRationalExpression e y (z l) ∧ Vojta.HasBoundedImplicitDerivative e ξ (z l) (v l) ∧ ∀ h a, HasBoundedRationalExpression e y (t h l a)) ∧
    (∀ h a i, ∑ l, t h l a * (v l i / z l) = if i = f a then 1 else 0) ∧
    RestrictsWithDiagonal e (fun _ : Unit => (0 : L)) (fun h (u : Option (Fin p) × (Fin m → Fin q)) =>
      invOrOne (u.1.elim 1 τ * multilinearContract π (t h ∘ u.2))) (fun _ _ => 0) ∧
    RestrictsWithDiagonal e y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => invOrOne (u.1.elim 1 τ * multilinearContract π (t h ∘ u.2)))
      fun l : Fin q ⊕ Fin q => guardByZero (t h (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) fun _ _ => 0

end Interpolation4

def LinearNormalizationExists : Prop := ∀ (N r : ℕ) (k : Type) [Field k] [Infinite k] (I : Ideal (Poly2 N k)),
  (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) →
  (∀ l : Fin (r + 1) → Poly2 N k, (∀ i, (l i).IsHomogeneous 1) → ∃ R : Poly2 (r + 1) k, R ≠ 0 ∧ aeval l R ∈ I) →
    ∃ l : Fin r → Poly2 N k, (∀ i, (l i).IsHomogeneous 1) ∧
      ∀ (K : Type) [Field K] (φ : k →+* K) x, On2 I φ x → ∃ i, eval₂ φ x (l i) ≠ 0

def JacobianConductorCriterion : Prop := ∀ (N c : ℕ) (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (ξ : Fin N → L)
  (κ : Fin c → Fin N) (G : Fin c → Poly2 N k) (σ : L), IntermediateField.adjoin k (Set.range ξ) = ⊤ →
  (∀ j, aeval ξ (G j) = 0) → (AlgebraicIndependent k fun i : {i // i ∉ Set.range κ} => ξ i) →
  (∀ i, IsIntegral (Algebra.adjoin k (ξ '' (Set.range κ)ᶜ)) (ξ i)) → IsIntegral (Algebra.adjoin k (Set.range ξ)) σ →
    aeval ξ (jacobianMinor G id κ) * σ ∈ Algebra.adjoin k (Set.range ξ)

def ForAllHomogeneousModels (Q : ∀ (N _n _a _b : ℕ) (k J : Type) [Field k] (_ : J → Poly2 N k), Prop) : Prop :=
  ∀ (N n d a b : ℕ) (k J : Type) [Field k] [CharZero k] [Fintype J] (G : J → Poly2 N k), (∀ j, (G j).IsHomogeneous d) →
    importedIsModel n d a b (hom_isSaturated (gen G)) → Q N n a b k J G

def JacobianConductorProperty : Prop := ForAllHomogeneousModels fun N n _ _ k J _ G => ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (σ : L),
  IntermediateField.adjoin k (Set.range ξ) = ⊤ → (∀ f, aeval ξ f = 0 ↔ IsSaturated2 (gen G) f) →
  IsIntegral (Algebra.adjoin k (Set.range ξ)) σ → ∀ (ι : Fin (N - (n + 1)) → J) κ,
    aeval ξ (jacobianMinor G ι κ) * σ ∈ Algebra.adjoin k (Set.range ξ)

def CanonicalFormExistence : Prop := ForAllHomogeneousModels fun N n a b _ _ _ G => ∀ e, (∀ l, X l ^ e ∈ gen (withJacobianMinors (N - (n + 1)) G)) →
  ∃ γ, DeterminantChartData n a b e (gen G) γ

def ForAllClosedHomogeneous (Q : ∀ (N _d : ℕ) (k J : Type) [Field k] [Fintype J] (_ : J → Poly2 N k), Prop) : Prop :=
  ∀ (N d : ℕ) (k J : Type) [Field k] [CharZero k] [IsAlgClosed k] [Fintype J] (G : J → Poly2 N k),
    (∀ j, (G j).IsHomogeneous d) → Q N d k J G

def SmoothnessJacobianCriterion : Prop := ForAllClosedHomogeneous fun _ d _ _ _ _ G => ∀ c, IsLocalCompleteIntersection c G ↔ ∀ e, JacobianMinorLocalGeneration c d e G

def LinearNormalityCriterion : Prop := ForAllClosedHomogeneous fun _ d k _ _ _ G => ∀ c, IsLocalCompleteIntersection c G → ((∀ e, LinearlyNormalAndGenerated d e G) ↔ IsNondegenerate3 (gen G) ∧
  IsLinearlyNormal (hom_isSaturated (gen G)) ∧ ∀ f ∈ hom_isSaturated (gen G), f.IsHomogeneous d → f ∈ Submodule.span k (Set.range G))

def CanonicalFormCriterion : Prop := ForAllClosedHomogeneous fun N _ _ _ _ _ G => ∀ n a b e, n + 1 ≤ N → IsLocalCompleteIntersection (N - (n + 1)) G →
  (HasTangentPluckerForms n a b e G ↔ ∃ γ, DeterminantChartData n a b e (gen G) γ)

def EffectiveDataCriterion : Prop := ∀ (s N n d a b : ℕ) (G : Fin (s + 1) → Poly2 N ℂ), (∀ j, (G j).IsHomogeneous d) →
  (IsNiceForm n d a b (determinantForm G) ↔ ∀ e, GoodHomogeneousSystem n d a b e G)

def EffectiveProjectiveNullstellensatz : Prop := HasComputableWitness fun σ c => ∀ N ≤ σ, ∀ (k J : Type) [Field k] [Fintype J] (G : J → Poly2 N k) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j) ∧ d j ≤ σ) → (∀ (K : Type) [Field K] (φ : k →+* K) x, ¬ On2 (gen G) φ x) →
    ∀ e ≥ c, ∀ f : Poly2 N k, f.IsHomogeneous e → f ∈ gen G

def GoodDataTransferAndReduction : Prop := ∀ (s N c d e : ℕ) (K L : Type) [Field K] [Field L] (φ : K →+* L) (F : MultiForm s N K), IsMultihomogeneous d F →
  (∀ Z, HasIntegralGoodData Z c e F → HasIntegralGoodData (φ '' Z) c e (map φ F)) ∧ ∀ (O : ValuationSubring K) (Z : Set L), Z ⊆ φ '' O →
    HasIntegralGoodData Z c e (map φ F) → GoodReduction3 c d O F

def CertificateDescentToModel : Prop := ∀ (N n d a b e e' : ℕ) (A L J : Type) [CommRing A] [Field L] [Fintype J] (ι : A →+* L) (Z : Set L)
  (G : J → Poly2 N A), Function.Injective ι → Z ⊆ Set.range ι → (∀ j, (G j).IsHomogeneous d) →
  (HasIntegralPointFrame Z e (quarterMin ι G) → IsNondegenerate3 (gen G)) ∧ ∀ γ, n + 1 ≤ N → IsEffectiveCanonicalCertificate Z n a b e e' (quarterMin ι G) γ →
    IsLocalCompleteIntersection (N - (n + 1)) G ∧ ∃ γ₀, (∀ l S, map ι (γ₀ l S) = γ l S) ∧ DeterminantChartData n a b e' (gen G) γ₀

def EventualCertificatesExist : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [Fintype J] (G : J → Poly2 N K), n + 1 ≤ N →
  IsSmoothCanonical n d a b G → ∃ (T : Set K) (e' : ℕ) (γ : ChartPolynomialFamily N n a K), T.Finite ∧ ∀ᶠ e in atTop, ∀ (L : Type) [Field L]
    (φ : K →+* L) (Z : Set L), φ '' T ⊆ Z → IsEffectiveCanonicalCertificate Z n a b e e' (quarterMin φ G) fun l S => map φ (γ l S)

end ProjectiveVarieties2.E
