/- Reading edition
Defines functions represented by evaluating a coefficient-bounded polynomial, proves
closure under multiplication, evaluation and coefficient assembly with iterated bounds,
and a low-degree inverse lemma for ideals.
-/

import P.SpecialPoints.A.AckermannIterateAndEquivalence
import P.SpecialPoints.C.CoefficientPolynomialsAndInverses

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Z.IndexBound
open MvPolynomial Finset PureShimuraBounds2.AlgebraicHeight Matrix
open scoped Classical
variable {α β σ : Type} [FiniteCoords ℂ α] [FiniteCoords ℂ β] [Fintype σ] {R R' N : ℕ} {f g : α → ℂ} {a a' : α} {w w' : complexEquality.W}

def ValuationLowerBound2 (R : ℕ) (f : α → ℂ) : Prop := ∃ P, productCoeff R P ∧ ∀ a, f a = ev a P
theorem ValuationLowerBound2.mono (h : ValuationLowerBound2 R f) (l : R ≤ R') : ValuationLowerBound2 R' f := h.imp fun _ h => ⟨permutation_expansion_mono h.1 l, h.2⟩
theorem ValuationLowerBound2.co (l : 1 ≤ R) (j : FiniteCoords.ι ℂ α) : ValuationLowerBound2 R fun a : α => FiniteCoords.e a j := ⟨X j, poly_bound_X l j, fun _ => (eval_X j).symm⟩
theorem ValuationLowerBound2.topPath (l : 1 ≤ R) : ValuationLowerBound2 R fun _ : α => 0 := ⟨C 0, boundedPoly_C (bounded_zero3 l), fun _ => (eval_C 0).symm⟩
theorem ValuationLowerBound2.eq (h : ValuationLowerBound2 R f) (h' : ValuationLowerBound2 R g) (q : Eqv complexEquality R w a w' a') : f a = g a ↔ f a' = g a' := by
  obtain ⟨P, p, e⟩ := h
  obtain ⟨Q, p', e'⟩ := h'
  rw [e a, e a', e' a, e' a']
  exact q P Q p p'
theorem complex_invariant_exists (hComplexExt : K.complexEquivalenceExtension) (b : ScaleAtLeast65536 R) (n : lexKey ℂ α ≤ R) (n' : lexKey ℂ β ≤ R) {S : α × β → Prop} (h : coeffBound2 R S) :
    coeffBound2 (A 1 R) fun a => ∃ y, S (a, y) := fun w a w' a' q ⟨y, k⟩ => (hComplexExt α β R b n n' w a w' a' q y).imp fun _ e => h _ _ _ _ e k
variable (n : lexKey ℂ α ≤ R) (l : 2 ≤ R)
include n l
theorem ValuationLowerBound2.mul (h : ValuationLowerBound2 R f) (h' : ValuationLowerBound2 R g) : ValuationLowerBound2 (scale2^[8] R) fun a => f a * g a :=
  let ⟨P, p, e⟩ := h; let ⟨Q, p', e'⟩ := h'; ⟨P * Q, boundedPoly_mul n p p' l, fun a => (congrArg₂ (· * ·) (e a) (e' a)).trans (map_mul (eval _) P Q).symm⟩
variable (n' : Fintype.card σ ≤ R) {v : α → σ → ℂ} (hWitness : ∀ j, ValuationLowerBound2 R (v · j))
include n' hWitness
theorem ValuationLowerBound2.ev {T : MvPolynomial σ ℂ} (t : productCoeff R T) : ValuationLowerBound2 (scale2^[28] R) fun a => eval (v a) T := by
  choose P p e using hWitness
  exact ⟨bind₁ P T, boundedPoly_bind n n' l p t, fun a => ((eval₂Hom_bind₁ (RingHom.id ℂ) _ P T).trans
    (congrArg (eval₂Hom (RingHom.id ℂ) · T) (funext fun j => (e j a).symm))).symm⟩
theorem ValuationLowerBound2.right_base_of_compatible_forms (k : N ≤ R) {c : α → (σ → Fin (N + 1)) → ℂ} (hc : ∀ m, ValuationLowerBound2 R (c · m)) :
    ValuationLowerBound2 (scale2^[28] R) fun a => eval (v a) (polyOfCoeffs N (c a)) := by
  choose P p e using hWitness
  choose Q p' e' using hc
  refine ⟨∑ m, Q m * ∏ j, P j ^ (m j).1, poly_bound_sum_monomials (R := scale2^[24] R) (le_trans ?_ (iterated_scale_mono (k := 1) (by omega) R)) fun m _ =>
    boundedPoly_mul (R := scale2^[16] R) (n.trans (ground_le_iterated_scale _ _)) (permutation_expansion_mono (p' m) (ground_le_iterated_scale _ _)) (boundedPoly_prod (R := scale2^[8] R) (n.trans (ground_le_iterated_scale _ _))
      (n'.trans (ground_le_iterated_scale _ _)) fun j _ => ?_) (l.trans (ground_le_iterated_scale _ _)), fun a => ?_⟩
  · rw [card_univ, Fintype.card_fun, Fintype.card_fin]; exact twice_pow_le (x := R) (by omega) (by omega)
  · simpa only [prod_const, card_range] using boundedPoly_prod n (s := range (m j)) ((card_range _).trans_le (by omega)) fun _ _ => p j
  · simp only [poly_eq_sum, PureShimuraBounds2.ev, map_sum, map_mul, map_prod, map_pow, eval_C, eval_X] at e e' ⊢
    simp only [e, e']
omit n l hWitness in
theorem scaleParameter (he : K.polynomialMatrixDegreeBounds) (b : ScaleAtLeast65536 R) {I : Ideal (MvPolynomial σ ℂ)} (h : I = Ideal.span {f ∈ I | f.totalDegree ≤ R}) (i : σ)
    {B : MvPolynomial σ ℂ} (m : 1 - X i * B ∈ I) : ∃ B, B.totalDegree ≤ A 2 R ∧ 1 - X i * B ∈ I := by
  obtain ⟨k, hkBound, f, f1, f2⟩ := exists_bounded_generators_of_degree_le {f ∈ I | f.totalDegree ≤ R} fun f m => m.2
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 (f2 (h.le m))
  have r := le_ack_iterate2 1 R
  have e : ∀ y : Option (Fin k) → MvPolynomial σ ℂ, ((of fun (_ : Unit) (o : Option (Fin k)) => o.elim (X i) f) *ᵥ y) () =
      X i * y none + ∑ j, y (some j) * f j := fun y => by simp [mulVec, dotProduct, mul_comm]
  have e1 : ((of fun (_ : Unit) (o : Option (Fin k)) => o.elim (X i) f) *ᵥ fun o => o.elim B g) () = 1 :=
    (e _).trans ((congrArg _ hg).trans (add_sub_cancel _ _))
  obtain ⟨y, hYMem, y2⟩ := (he ℂ σ Unit (Option (Fin k)) (A 1 R) (of fun _ o => o.elim (X i) f) (le_trans b r) (n'.trans r) (by
    have := hkBound.trans (twice_pow_le (x := R) (by omega) (by omega))
    have := square_le_bound (scale2 R)
    rw [Fintype.card_option, Fintype.card_fin]
    exact le_trans (show _ ≤ scale2 (scale2 R) by nlinarith) (iterate_le_A_one_of_large (k := 2) b)) (by
      rintro _ (_ | j)
      exacts [(totalDegree_X i).trans_le (le_trans (le_trans (by omega) (show 65536 ≤ R from b)) r), (f1 j).2.trans r])).2
    (fun o => o.elim B g) 0 fun _ => (congrArg totalDegree e1).trans_le totalDegree_one.le
  refine ⟨y none, (y2 none).trans_eq ((mul_one _).trans (A_comp_eq_add 1 1 R)), ?_⟩
  rw [← e1, ← hYMem, e, add_sub_cancel_left]
  exact sum_mem fun j _ => I.mul_mem_left _ (f1 j).1

end PureShimuraBounds2.Z.IndexBound
