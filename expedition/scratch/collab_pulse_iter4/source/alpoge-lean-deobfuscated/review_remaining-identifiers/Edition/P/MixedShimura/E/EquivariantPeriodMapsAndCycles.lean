/- Reading edition
Defines equivariant analytic period maps, periodic lift data along lines, and a statement
producing periodic lifts whose images are equivalent to a bounded comparison point.
-/

import P.Siegel.S.SiegelPeriodComparisonStatements
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)

section
variable {G G' : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure EquivariantPeriodMap (S : Set (ParameterFiberPair G d e)) (Γ : Subgroup (SubFamily G)) (f : Point3 G → Point3 G') (π : Γ →* SubFamily G') (R : ℝ) : Prop where
  hAnalytic2 : AnalyticOnNhd ℂ f Set.univ
  mem : ∀ p ∈ S, ‖p.1‖ ≤ R → f p.2.1 ∈ heightSubmodule G'
  stab : ∀ γ : Γ, ∀ p ∈ S, f (act5 γ.1 p.2.1) = act5 (π γ) (f p.2.1)
structure PeriodicLiftData (h : MvPolynomial (Option d) ℂ) (S : Set (ParameterFiberPair G (Option d) e)) (Γ : Subgroup (SubFamily G)) (X s : ℝ)
    (y : d → ℂ) (n : ℕ) (β : Fin n → ℂ → StepFiber G e) (remaining_condition : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < s
  ne : ∀ u ∈ upperHalf, eval (upperRay s y u) h ≠ 0
  card : (n : ℝ) ≤ X
  monoElt : ∀ i, IsUpperRayLift S s y (β i)
  all : ∀ β', IsUpperRayLift S s y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ upperHalf, β' u = actFiber γ (β i u)
  existsUnique_lift2 : ∀ u ∈ upperHalf, ∀ q, (upperRay s y u, q) ∈ S → ∃ β', IsUpperRayLift S s y β' ∧ β' u = q
  remaining_condition : ∀ i, 0 < remaining_condition i ∧ (remaining_condition i : ℝ) ≤ X ∧ ∀ u ∈ upperHalf, β i (u + remaining_condition i) = actFiber (T i).1 (β i u)
end
def LinePeriodStatement : Prop := ∃ c : ℕ, ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (X : ℝ) (h : MvPolynomial (Option d) ℤ)
  (S : Set (ParameterFiberPair G (Option d) e)) (Γ : Subgroup (SubFamily G)) (f : Point3 G → Point3 G') (π : Γ →* SubFamily G'), 2 ≤ X → IsHeightBounded3 X h →
  MvPolynomial.X none ∣ h → IsEquivariantSheetCover (complexify2 h) S Γ → IsConnected S → IsFiniteUpToGroup X S Γ → EquivariantPeriodMap S Γ f π (Real.exp (X ^ c)) →
  ∃ s y n β remaining_condition T, ∃ (A : Set Γ) (b o : Option d → ℂ) (σ : ℂ → StepFiber G e) (a : SubmoduleReindexing G') (k : ℕ),
    PeriodicLiftData (complexify2 h) S Γ X s y n β remaining_condition T ∧ (∀ u ∈ upperHalf, ‖upperRay s y u‖ ≤ Real.exp (X ^ c)) ∧ X ≤ X ^ c ∧
    a.IsAnalyticDisc ∧ a.c = 0 ∧ Real.exp (-X ^ c) ≤ a.R ∧ (∀ t, a.β t = f (σ t).1) ∧
    (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ Real.exp (X ^ c)) ∧
    (∀ m Q : ℕ, 0 < Q → m ≤ Q → IsSmallRationalPoint (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)) ∧
    Submonoid.closure A = ⊤ ∧ (k : ℝ) ≤ X ^ c ∧ (∀ γ ∈ A, RelChain IntegralAdjoints k a (a.map (act5 (π γ)))) ∧
    ∀ i (G'' : ℕ) (F : Point3 G' → Point3 G''), AnalyticOnNhd ℂ F (heightSubmodule G') → Set.MapsTo F (heightSubmodule G') (heightSubmodule G'') →
      Eqv (Real.exp (X ^ c)) (sym (F (a.β 0))) (sym (F (f (β i I).1)))
end MixedShimura2.Special2
