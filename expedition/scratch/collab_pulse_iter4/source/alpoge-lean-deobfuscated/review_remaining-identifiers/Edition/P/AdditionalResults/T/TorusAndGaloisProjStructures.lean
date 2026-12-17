/- Reading edition
Defines Galois-equivariant irreducible projective coordinate sets over algebraic numbers,
projective analytic complex torus embeddings with algebraic torsion, compatibility of
field automorphisms with torus endomorphisms, and complex uniformizations of abelian
varieties.
-/

import P.AdditionalResults.P.ProjectiveCoversAndDensityDefs
import P.AdditionalResults.N.NormalizedComplexExponentialMap

namespace Torsion5

open CategoryTheory AlgebraicGeometry MvPolynomial AbelianVarietyArithmetic Hypotheses Topology
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

end

variable {K : Type} [Field K]

structure GaloisProjVariety (k : ComplexSubfield) {G ι : Type} [MulAction (absoluteGaloisGroup k) G] (x : G → ι → AlgNumbers) : Prop where
  nonempty : Nonempty G
  ne : ∀ a, x a ≠ 0
  inj : ∀ a b (c : AlgNumbers), x a = c • x b → a = b
  smul : ∀ (g : absoluteGaloisGroup k) a, ∃ c : AlgNumbers, (fun i => g.1 (x a i)) = c • x (g • a)
  closed : ∀ y : ι → AlgNumbers, y ≠ 0 → (∀ p : MvPolynomial ι AlgNumbers,
    (∀ a (c : AlgNumbers), eval (c • x a) p = 0) → eval y p = 0) → ∃ (a : G) (c : AlgNumbers), y = c • x a
  exists_torsion_mul_eval_ne_zero : ∀ p q : MvPolynomial ι AlgNumbers, (∀ a (c : AlgNumbers), eval (c • x a) (p * q) = 0) →
    (∀ a (c : AlgNumbers), eval (c • x a) p = 0) ∨ ∀ a (c : AlgNumbers), eval (c • x a) q = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure ThetaCoordinateProperties (e : AlgNumbers →+* ℂ) (Λ : AddSubgroup E) {ι : Type} [Fintype ι] (f : E → ι → ℂ) :
    Prop where
  diff : Differentiable ℂ f
  ne : ∀ z, f z ≠ 0
  inj : ∀ z w, (∃ c : ℂ, f z = c • f w) ↔ z - w ∈ Λ
  hFderivInj : ∀ z t (c : ℂ), fderiv ℂ f z t = c • f z → t = 0
  hCompact2 : ∃ C : Set E, IsCompact C ∧ ∀ z, ∃ w ∈ C, z - w ∈ Λ
  alg : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (y : ι → AlgNumbers), f z = c • fun i => e (y i)

def RealizesAutAction {Λ : AddSubgroup E} {ι : Type} (f : E → ι → ℂ) (σ : RingAut ℂ)
    (φ : E ⧸ Λ →+ E ⧸ Λ) : Prop :=
  ∀ z w : E, φ z = w → ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

structure ProjectiveUniformization (e : AlgNumbers →+* ℂ) {k : ComplexSubfield} (A : AbelianVariety3 k) {ι : Type} (c : ProjectiveCoordCover A.X ι)
    (Λ : AddSubgroup E) (f : E → ι → ℂ) (u : E →+ CoordinateFamily A (e.comp (algebraMap k AlgNumbers))) : Prop where
  surj : Function.Surjective u
  ker : u.ker = Λ
  co : ∀ z, c.FieldInequalityAt (u z).schemeHom (f z)

end Torsion5
