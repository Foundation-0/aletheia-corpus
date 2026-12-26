/- Reading edition
Defines rectangle data, chart patches with height and local vectors, log chart conditions,
holomorphic affine pair covers, and bounds on iterated multilinear maps valued in ℓ² over
such covers.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces2 MeasureTheory
open Filter hiding map
open scoped InnerProductSpace

namespace ProjectiveVarieties2

structure ChartIndexData where
  (N n d N' d' r q e : ℕ)
  l : Fin q → Fin r → Fin N
  S : Fin q → Fin r → Fin n → Fin N

structure PatchPolynomials (σ : ChartIndexData) (A : Type) [CommRing A] where
  h : Fin σ.q → Poly2 σ.N' A
  u : Fin σ.q → Poly2 σ.N' A
  ψ : Fin σ.q → Fin σ.r → Fin σ.N → Poly2 σ.N' A

variable {σ : ChartIndexData} {A J J' : Type} [CommRing A] {p : ℕ}

def PatchPolynomials.quarterMin {B : Type} [CommRing B] (φ : A →+* B) (P : PatchPolynomials σ A) : PatchPolynomials σ B :=
  ⟨fun β => map φ (P.h β), fun β => map φ (P.u β), fun β i j => map φ (P.ψ β i j)⟩

def PatchPolynomials.point2 (P : PatchPolynomials σ A) {k : Type} [Field k] (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k) (i : Fin σ.r) :
    Fin σ.N → k := fun j => eval₂ φ x (P.ψ β i j) / eval₂ φ x (P.h β)

def PatchPolynomials.liftValue (P : PatchPolynomials σ A) {k : Type} [Field k] (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k)
    (w : Fin σ.r × Fin σ.n → Fin σ.N' → k) : k := eval₂ φ x (P.u β) / eval₂ φ x (P.h β) *
  (Matrix.of fun a b : Fin σ.r × Fin σ.n => ∑ m, eval₂ φ x (P.h β * pderiv m (P.ψ β b.1 (σ.S β b.1 b.2)) -
    P.ψ β b.1 (σ.S β b.1 b.2) * pderiv m (P.h β)) / eval₂ φ x (P.h β) ^ 2 * w a m).det

structure IsCompatiblePatch (G : J → Poly2 σ.N A) (G' : J' → Poly2 σ.N' A) (P : PatchPolynomials σ A) : Prop where
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  periodPoints2 : ∀ (k : Type) [Field k] (φ : A →+* k) x, On2 (gen G') φ x → (∃ β, eval₂ φ x (P.h β) ≠ 0) ∧
    ∀ β, eval₂ φ x (P.h β) ≠ 0 → (∀ i, On2 (gen G) φ (P.point2 φ β x i)) ∧ ∀ β', eval₂ φ x (P.h β') ≠ 0 →
      (∀ i, ∃ t : k, P.point2 φ β' x i = t • P.point2 φ β x i) ∧
        ∀ w, (∀ a, w a ∈ tangent2 (gen G') φ x) → P.liftValue φ β' x w = P.liftValue φ β x w

structure HolomorphicPatchFamily (U : Set (Fin p → ℂ)) (G : (Fin p → ℂ) → J → ComplexPolynomial σ.N) (G' : (Fin p → ℂ) → J' → ComplexPolynomial σ.N')
    (P : (Fin p → ℂ) → PatchPolynomials σ ℂ) : Prop where
  base : HolomorphicSmoothFamily σ.n σ.d 0 0 U G
  top : HolomorphicSmoothFamily (σ.r * σ.n) σ.d' 0 0 U G'
  holo : ∀ β, IsHolomorphicFamily U (fun y => (P y).h β) ∧ IsHolomorphicFamily U (fun y => (P y).u β) ∧ ∀ i j, IsHolomorphicFamily U fun y => (P y).ψ β i j
  patch : ∀ y ∈ U, IsCompatiblePatch (G y) (G' y) (P y)

abbrev IteratedDerivativeFamily (σ : ChartIndexData) (J' : Type) : Type :=
  (J' → ComplexPolynomial σ.N') → PatchPolynomials σ ℂ → ∀ j : ℕ, MultilinearMap ℂ (fun _ : Fin j => J' → ComplexPolynomial σ.N') EllTwo

def iteratedFamilyDerivative (ϑ : IteratedDerivativeFamily σ J') (G' : (Fin p → ℂ) → J' → ComplexPolynomial σ.N') (P : (Fin p → ℂ) → PatchPolynomials σ ℂ) (y : Fin p → ℂ) {j : ℕ}
    (v : Fin j → Fin p → ℂ) : EllTwo := ϑ (G' y) (P y) j fun i => isVector_sum_elim σ.d' G' y (v i)

def forAllCovers (J J' : Type) (Q : ∀ (p : ℕ) (_ : Set (Fin p → ℂ)) (_ : (Fin p → ℂ) → J → ComplexPolynomial σ.N)
    (_ : (Fin p → ℂ) → J' → ComplexPolynomial σ.N') (_ : (Fin p → ℂ) → PatchPolynomials σ ℂ), Prop) : Prop :=
  ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G G' P, HolomorphicPatchFamily U G G' P → Q p U G G' P

structure IteratedMapBounds (J : Type) (u u' : ℕ) (θ : MultiplicationOperatorModel σ.N' J') (ϑ : IteratedDerivativeFamily σ J') (ν : (J' → ComplexPolynomial σ.N') → PatchPolynomials σ ℂ → ℝ) : Prop where
  nil : forAllCovers J J' fun _ U _ G' P => ∀ y ∈ U, ∀ v : Fin (σ.r * σ.n + 1) → _, iteratedFamilyDerivative ϑ G' P y v = 0
  const : forAllCovers J J' fun _ U _ G' P => ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, ν (G' y') (P y') = ν (G' y) (P y)
  step : forAllCovers J J' fun _ U _ G' P => ∀ y ∈ U, ∀ (j : ℕ) (v₀) (v : Fin j → _),
    ‖iteratedFamilyDerivative ϑ G' P y (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤ ν (G' y) (P y) * ‖directionalPairing σ.d' θ G' y v₀‖ * ‖iteratedFamilyDerivative ϑ G' P y v‖
  holomorphic : forAllCovers J J' fun p U _ G' P => ∀ y ∈ U, ∃ (m : ℕ) (T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] EllTwo),
    (∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) ∧ Function.Injective (T y) ∧ ∀ (j : ℕ) (v : Fin j → _),
      ∃ η : (Fin p → ℂ) → Fin m → ℂ, AnalyticAt ℂ η y ∧ ∀ᶠ y' in 𝓝 y, iteratedFamilyDerivative ϑ G' P y' v = T y' (η y')
  last : forAllCovers J J' fun p U _ G' P => ∀ y ∈ U, ∀ (j m : ℕ) (v : Fin m → Fin j → Fin p → ℂ),
    (∀ a v₀, iteratedFamilyDerivative ϑ G' P y (Fin.cons v₀ (v a) : Fin (j + 1) → _) = 0) → 0 < gramDet (fun a => iteratedFamilyDerivative ϑ G' P y (v a)) → ∀ w,
      HasLogSupport (fun t => gramDet fun a => iteratedFamilyDerivative ϑ G' P (y + t • w) (v a)) 0 0
  first : forAllCovers J J' fun _ U _ G' P => ∀ y ∈ U, iteratedFamilyDerivative ϑ G' P y ![] ≠ 0 → ∀ w,
    HasLogSupport (fun t => ‖iteratedFamilyDerivative ϑ G' P (y + t • w) ![]‖ ^ 2) 0 (-(‖iteratedFamilyDerivative ϑ G' P y ![w]‖ ^ 2 / ‖iteratedFamilyDerivative ϑ G' P y ![]‖ ^ 2))
  ne : forAllCovers J J' fun _ U _ G' P => ∀ y ∈ U, iteratedFamilyDerivative ϑ G' P y ![] = 0 → ∀ x ∈ vanishingLocus2 (G' y), ∀ β w,
    (∀ a, w a ∈ tangent2 (gen (G' y)) (RingHom.id ℂ) x) → (P y).liftValue (RingHom.id ℂ) β x w = 0
  link : ∃ B : ℝ, forAllCovers J J' fun p U G G' P => ∀ (G₁ : (Fin p → ℂ) → J → ComplexPolynomial σ.N)
    (g : (Fin p → ℂ) → Matrix (Fin σ.N) (Fin σ.N) ℂ), HolomorphicSmoothFamily σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ vanishingLocus2 (G₁ y) ↔ (g y).mulVec x ∈ vanishingLocus2 (G y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 ≤ ρ →
      (∀ m α, ‖(G₁ y m).coeff α‖ ≤ R ∧ ∀ i, ‖(isVector_sum_elim σ.d G₁ y (v i) m).coeff α‖ ≤ 1) →
      (∀ x ∈ vanishingLocus2 (G₁ y), ‖x‖ = 1 → ∃ (ι : Fin (σ.N - (σ.n + 1)) → J) (κ : Fin (σ.N - (σ.n + 1)) → Fin σ.N),
        ρ ≤ ‖eval x (jacobianMinor (G₁ y) ι κ)‖) →
      ‖iteratedFamilyDerivative ϑ G' P y v‖ * ρ ^ (u' * j) ≤ (B * R ^ u) ^ j * ‖iteratedFamilyDerivative ϑ G' P y ![]‖
  sup : forAllCovers J J' fun _ U G G' P => ∀ y ∈ U, ∀ s : ℝ, (∀ x ∈ vanishingLocus2 (G' y), ∀ β, eval x ((P y).h β) ≠ 0 →
      ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
        (∀ i, (∀ a, w i a ∈ tangent2 (gen (G y)) (RingHom.id ℂ) ((P y).point2 (RingHom.id ℂ) β x i)) ∧
          ∀ S : Fin (σ.n + 1) → Fin σ.N,
            ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖(P y).point2 (RingHom.id ℂ) β x i‖ ^ (σ.n + 1)) →
        ‖eval x ((P y).u β) / eval x ((P y).h β) *
          ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ s) →
    ‖iteratedFamilyDerivative ϑ G' P y ![]‖ ^ 2 ≤ ν (G' y) (P y) * s ^ 2
  mass : forAllCovers J J' fun p U _ G' P => Nonempty (Fin σ.q) →
    ∃ (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
      (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q),
      (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval (x i z) ((P z.1).h (β i)) ≠ 0 ∧
        (∀ᶠ z' in 𝓝 z, x i z' ∈ vanishingLocus2 (G' z'.1)) ∧
        ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) ∧
      ∀ y ∈ U, ENNReal.ofReal (‖iteratedFamilyDerivative ϑ G' P y ![]‖ ^ 2) ≤ ∑' i, ∫⁻ z in {z | (y, z) ∈ D i},
        ‖(P y).liftValue (RingHom.id ℂ) (β i) (x i (y, z)) fun a => fderiv ℂ (x i) (y, z) (0, Pi.single a 1)‖ₑ ^ 2

def ExistsIteratedDerivativeModel : Prop := ∀ N n d : ℕ, ∃ u u' : ℕ, ∀ (σ : ChartIndexData) (J J' : Type) [Fintype J] [Fintype J'], σ.N = N → σ.n = n →
  σ.d = d → ∃ (c : ℝ) (θ : MultiplicationOperatorModel σ.N' J') (ϑ : IteratedDerivativeFamily σ J') (ν : (J' → ComplexPolynomial σ.N') → PatchPolynomials σ ℂ → ℝ),
    CurvedFormMetric (σ.r * σ.n) σ.d' 0 0 c θ ∧ IteratedMapBounds J u u' θ ϑ ν

end ProjectiveVarieties2
