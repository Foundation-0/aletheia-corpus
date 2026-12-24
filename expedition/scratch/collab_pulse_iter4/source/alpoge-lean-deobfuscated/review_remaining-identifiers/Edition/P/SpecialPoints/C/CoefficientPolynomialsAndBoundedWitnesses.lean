/- Reading edition
Encodes homogeneous polynomials by finite coefficient tables, proves every bounded-degree
homogeneous polynomial is so encoded, and finds bounded-height coefficient witnesses for
algebraic integrality relations.
-/

import P.SpecialPoints.M.MonotonicityOfTorsionValueBounds
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.HomogeneousCoordinateAlgebra
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
open PureShimuraBounds2.K MvPolynomial
variable {κ T T' : Type} [Fintype κ] [DecidableEq κ] {N d δ h r R : ℕ}
def smooth_hypersurfaces_result (d : ℕ) (c : (κ → Fin N) → ℂ) : MvPolynomial κ ℂ :=
  ∑ μ, if ∑ i, (μ i : ℕ) = d then monomial (Finsupp.equivFunOnFinite.symm fun i => μ i) (c μ) else 0
theorem aeval_homogenize_eq_zero_iff (c : (κ → Fin N) → ℂ) (x : κ → ℂ) : eval x (smooth_hypersurfaces_result d c) = ∑ μ, if ∑ i, (μ i : ℕ) = d then c μ * ∏ i, x i ^ (μ i : ℕ) else 0 := by
  simp [smooth_hypersurfaces_result, apply_ite (eval x), eval_monomial, Finsupp.prod_pow]
theorem homogenize_isHomogeneous9 (d : ℕ) (c : (κ → Fin N) → ℂ) : (smooth_hypersurfaces_result d c).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun μ _ => ?_
  split_ifs with e
  exacts [isHomogeneous_monomial _ (by simpa [Finsupp.degree_eq_sum] using e), isHomogeneous_zero _ _ _]
theorem exists_coeffs_of_isHomogeneous {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous d) (l : d < N) : ∃ c : (κ → Fin N) → ℂ, smooth_hypersurfaces_result d c = P := by
  refine ⟨fun μ => P.coeff (Finsupp.equivFunOnFinite.symm fun i => μ i), MvPolynomial.ext _ _ fun ν => ?_⟩
  by_cases e : ν.degree = d
  · rw [smooth_hypersurfaces_result, coeff_sum, Finset.sum_eq_single (fun i => ⟨ν i, ((Finsupp.le_degree i ν).trans e.le).trans_lt l⟩) (fun μ _ n => ?_) (by simp)]
    · simp [← e, Finsupp.degree_eq_sum]
    · split_ifs
      exacts [(coeff_monomial _ _ _).trans (ite_eq_right fun a => n (funext fun i => Fin.ext (DFunLike.congr_fun a i))), rfl]
  · rw [hP.coeff_eq_zero e, (homogenize_isHomogeneous9 d _).coeff_eq_zero e]
theorem rankDistance_eval_poly {s : Sc} {α : Type} [FiniteCoords ℂ α] {i j k l : ℕ} {f : α → (κ → Fin N) → ℂ} {x : κ → ℂ} [u : Place2 ℂ s f i] [smallCols ℂ s x j]
    [levelPowerOperator s (Fintype.card κ) k] [levelPowerOperator s N l] : Place2 ℂ s (fun a => eval x (smooth_hypersurfaces_result d (f a))) (max (max i j) (max k l) + 5) := by
  have : levelPowerOperator s (lexKey ℂ α) i := ⟨u.c⟩
  exact (inferInstance : Place2 ℂ s (fun a => ∑ μ, if ∑ i, (μ i : ℕ) = d then f a μ * ∏ i, x i ^ (μ i : ℕ) else 0) _).up.isFormula_congr fun a => aeval_homogenize_eq_zero_iff _ _
attribute [local instance] rankDistance_eval_poly
theorem exists_bounded_and_bounded_of_countable {β : Type} [FiniteCoords ℂ β] (b : ScaleAtLeast65536 R) (c : lexKey ℂ β ≤ R) {S : β → Prop} (h : coeffBound2 R fun p : Unit × β => S p.2) {x : β} (m : S x) :
    (∃ x', S x' ∧ hasBoundedCoords ℂ (A 3 R) x') ∧ ({x | S x}.Countable → hasBoundedCoords ℂ (A 3 R) x) := by
  have u : ∀ R, lexKey ℂ Unit ≤ R := fun R => Fintype.card_empty.trans_le R.zero_le
  have k : ∀ x : β, firstRadius ℂ (A 2 R) () x → hasBoundedCoords ℂ (A 3 R) x := fun x a =>
    ack_iterate_comp 1 2 R ▸ EqualityExpansion.coordinate_height_transfer.1 Unit β _ (le_trans b (le_ack_iterate2 2 R)) (u _) (c.trans (le_ack_iterate2 2 R)) () x (·.elim) a
  exact (FieldClosureComparison.complex_fiber_witnesses Unit β R b (u R) c _ h () () x m).imp (·.imp fun x a => ⟨a.1, k x a.2⟩) fun a n => k x (a n).1
variable (δ h) {n : Fin r → ℕ} (l : ∀ t, n t ≤ N) (x : T → κ → ℂ)
def gammaLower (p : ((κ → Fin N) → ℂ) × (Fin r → (κ → Fin N) → ℂ) × (Fin r → Fin N → (κ → Fin N) → ℂ)) : Prop :=
  (¬∀ y, eval (x y) (smooth_hypersurfaces_result δ p.1) = 0) ∧ (∀ a : Fin r → ℂ, (∀ y, ∑ t, a t * eval (x y) (smooth_hypersurfaces_result (δ + h) (p.2.1 t)) = 0) → a = 0) ∧
    ∀ t y, eval (x y) (smooth_hypersurfaces_result (δ + h) (p.2.1 t)) ^ n t + ∑ i : Fin (n t), eval (x y) (smooth_hypersurfaces_result ((n t - i) * h) (p.2.2 t (i.castLE (l t)))) *
      eval (x y) (smooth_hypersurfaces_result (δ + h) (p.2.1 t)) ^ (i : ℕ) * eval (x y) (smooth_hypersurfaces_result δ p.1) ^ (n t - i) = 0
variable {δ h l x}
theorem gammaLower.translateWitt {p} (s : gammaLower δ h l x p) {x' : T' → κ → ℂ} (a : ∀ t, (δ + h) * n t ≤ N) (b : δ + h ≤ N)
    (e : ∀ j ≤ N, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous j → ((∀ y, eval (x y) P = 0) ↔ ∀ y, eval (x' y) P = 0)) : gammaLower δ h l x' p := by
  refine ⟨mt (e _ (by omega) _ (homogenize_isHomogeneous9 _ _)).2 s.1, fun c k => s.2.1 c ?_, fun t => ?_⟩
  · simpa using (e _ b _ (IsHomogeneous.sum Finset.univ _ _ fun t _ => (homogenize_isHomogeneous9 (δ + h) (p.2.1 t)).C_mul (c t))).2 (by simpa using k)
  · simpa using (e _ (a t) _ (((homogenize_isHomogeneous9 (δ + h) (p.2.1 t)).pow (n t)).add (IsHomogeneous.sum Finset.univ (fun i : Fin (n t) =>
      smooth_hypersurfaces_result ((n t - i) * h) (p.2.2 t (i.castLE (l t))) * smooth_hypersurfaces_result (δ + h) (p.2.1 t) ^ (i : ℕ) * smooth_hypersurfaces_result δ p.1 ^ (n t - i)) _ fun i _ => by
        convert ((homogenize_isHomogeneous9 _ _).mul ((homogenize_isHomogeneous9 _ _).pow _)).mul ((homogenize_isHomogeneous9 _ _).pow _) using 1
        obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le i.2.le
        rw [Nat.sub_eq_of_eq_add' e]
        conv_lhs => rw [e]
        ring))).1 (by simpa using s.2.2 t)
theorem gammaLower.output {p} (s : gammaLower δ h l x p) (b : ScaleAtLeast65536 R) (l1 : Fintype.card κ ≤ R) (routing_lower_bound : N ≤ R) (exists_singleton_norm_lower_bound : r ≤ R) (a : ∀ y, hasBoundedCoords ℂ R (x y)) :
    ∃ p, gammaLower δ h l x p ∧ hasBoundedCoords ℂ (A 63 R) p := by
  have := FieldClosureComparison.complex_equivalence_extension.hcLe3 b
  have : levelPowerOperator (hcLe3 b) (Fintype.card κ) 0 := ⟨l1⟩
  have : levelPowerOperator (hcLe3 b) N 0 := ⟨routing_lower_bound⟩
  have : levelPowerOperator (hcLe3 b) r 0 := ⟨exists_singleton_norm_lower_bound⟩
  have : ∀ t, levelPowerOperator (hcLe3 b) (n t) 0 := fun t => ⟨(l t).trans routing_lower_bound⟩
  have : ∀ y, smallCols ℂ (hcLe3 b) (x y) 0 := fun y => ⟨a y⟩
  exact ack_iterate_comp 3 60 R ▸ (exists_bounded_and_bounded_of_countable ((hcLe3 b).exists_model_with_given_periods 60) (le_affineLineGrading_of_le (hcLe3 b) _ 60) (by unfold gammaLower; exact predicate_bound_at_level (hcLe3 b) 60) s).1
theorem exists_root_of_pow_eq {n : ℕ} {c : Fin n → (κ → Fin N) → ℂ} {x : κ → ℂ} {e : Fin n → ℕ} {τ : ℂ} (b : ScaleAtLeast65536 R) (l1 : Fintype.card κ ≤ R) (routing_lower_bound : N ≤ R)
    (exists_singleton_norm_lower_bound : n ≤ R) (a : hasBoundedCoords ℂ R c) (a' : hasBoundedCoords ℂ R x) (z : τ ^ n + ∑ i, eval x (smooth_hypersurfaces_result (e i) (c i)) * τ ^ (i : ℕ) = 0) : flagWeightsSatisfy (A 27 R) τ := by
  have : levelPowerOperator (hcLe3 b) (Fintype.card κ) 0 := ⟨l1⟩
  have : levelPowerOperator (hcLe3 b) N 0 := ⟨routing_lower_bound⟩
  have : levelPowerOperator (hcLe3 b) n 0 := ⟨exists_singleton_norm_lower_bound⟩
  have : smallCols ℂ (hcLe3 b) c 0 := ⟨a⟩
  have : smallCols ℂ (hcLe3 b) x 0 := ⟨a'⟩
  refine ack_iterate_comp 3 24 R ▸ (exists_bounded_and_bounded_of_countable (S := fun τ : ℂ => τ ^ n + ∑ i, eval x (smooth_hypersurfaces_result (e i) (c i)) * τ ^ (i : ℕ) = 0) ((hcLe3 b).exists_model_with_given_periods 24) (le_affineLineGrading_of_le (hcLe3 b) _ 24)
    (predicate_bound_at_level (hcLe3 b) 24) z).2 (((Polynomial.finite_setOfPred_isRoot (Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt
      fun i => eval x (smooth_hypersurfaces_result (e i) (c i)))).ne_zero).subset fun τ m => ?_).countable) ()
  simpa [Polynomial.eval_finset_sum] using m

end PureShimuraBounds2.ThetaCoordinateBounds.HomogeneousCoordinateAlgebra
