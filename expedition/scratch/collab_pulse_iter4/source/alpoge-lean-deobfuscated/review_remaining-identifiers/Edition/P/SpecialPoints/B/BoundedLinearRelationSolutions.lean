/- Reading edition
Shows that solutions of polynomial linear relations over a bounded definable set can be
replaced by solutions with polynomials whose coefficients have bounded complexity, using a
definable bounded point.
-/

import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.heightSubmodule.isChartPlace
open MvPolynomial Setup6 PureShimuraBounds2.K
variable {ι 𝓕 : Type} [Fintype ι] [DecidableEq ι] {R N j : ℕ}
theorem output {β : Type} [FiniteCoords ℂ β] (B : ScaleAtLeast65536 R) (c : lexKey ℂ β ≤ R) {S : β → Prop} (h : coeffBound2 R fun x : Unit × β => S x.2) {x} (hx : S x) :
    ∃ x, S x ∧ hasBoundedCoords ℂ (A 1 (A 2 R)) x :=
  have c0 : ∀ x, lexKey ℂ Unit ≤ x := fun x => Fintype.card_empty.trans_le x.zero_le
  (everyAtom.complex_fiber_witnesses _ _ _ B (c0 _) c _ h () () x hx).1.imp fun _ k => ⟨k.1, everyAtom.coordinate_height_transfer.1 _ _ _ (hundred_le_lam B) (c0 _) (standardProductBasis c) _ _ nofun k.2⟩
def depth4 (Z : (ι → ℂ) → Prop) (p₀ : ι → ℂ) (φ : 𝓕 → ι → MvPolynomial ι ℂ) (b : Fin (N + 1) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (N + 1) → MvPolynomial ι ℂ) : Prop := eval p₀ P = 1 ∧ ∀ p, Z p → (∀ f r, ∑ t, eval p (φ f t) * eval p (Q t r) = 0) ∧
  ∀ s r, eval p (Q (b s) r) = if s = r then eval p P else 0
theorem hyPolar {Z : (ι → ℂ) → Prop} {p₀ : ι → ℂ} {φ : 𝓕 → ι → MvPolynomial ι ℂ} {b : Fin (N + 1) → ι} {P : MvPolynomial ι ℂ}
    {Q : ι → Fin (N + 1) → MvPolynomial ι ℂ} (B : ScaleAtLeast65536 R) (n : Fintype.card ι ≤ R) (n' : N ≤ R) (l : j ≤ R) (h : coeffBound2 R Z) (a : ∀ t, flagWeightsSatisfy R (p₀ t))
    (u : ∀ f t, productCoeff R (φ f t)) (d : P.totalDegree ≤ j ∧ ∀ t r, totalDegree (Q t r) ≤ j) (s : depth4 Z p₀ φ b P Q) :
    ∃ P Q, (productCoeff (A 4 R) P ∧ ∀ t r, productCoeff (A 4 R) (Q t r)) ∧ depth4 Z p₀ φ b P Q := by
  have : levelPowerOperator (hFrame7 B) (Fintype.card ι) 0 := ⟨n⟩
  have : levelPowerOperator (hFrame7 B) N 0 := ⟨n'⟩
  have : levelPowerOperator (hFrame7 B) j 0 := ⟨l⟩
  obtain ⟨x, x1, hXSpec⟩ := output (β := Option (ι × Fin (N + 1)) → polynomialGrowthLiftSubring ι j → ℂ) (hundred_le_lam B) (le_ack_six_of_scale_bound B _)
    (S := fun x => depth4 Z p₀ φ b (normalize_permutation_endpoints (x none)) fun t r => normalize_permutation_endpoints (x (some (t, r)))) (by
      have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) h).comp
      have : smallCols ℂ (hFrame7 B) p₀ 0 := ⟨fun t => a t.1⟩
      have := fun f t => Place2.eval_poly (s := hFrame7 B) (u f t)
      unfold depth4
      exact predicate_bound_ack_six B) (x := fun o m => (o.elim P fun q => Q q.1 q.2).coeff (normExponent m)) (by
        simpa only [Option.elim, polynomial_of_coeffs_eq_self2 d.1, fun t r => polynomial_of_coeffs_eq_self2 (d.2 t r)] using s)
  rw [A_comp_eq_add, A_comp_eq_add] at hXSpec
  have hXBound : ∀ o, productCoeff (A 4 R) (normalize_permutation_endpoints (x o)) := fun o => polynomial_bound_of_coeff_bounds (fun m => hXSpec (o, m, ())) (segmentProfile B (standardProductBasis n) (standardProductBasis l))
  exact ⟨_, _, ⟨hXBound none, fun _ _ => hXBound _⟩, x1⟩
end PureShimuraBounds2.heightSubmodule.isChartPlace
