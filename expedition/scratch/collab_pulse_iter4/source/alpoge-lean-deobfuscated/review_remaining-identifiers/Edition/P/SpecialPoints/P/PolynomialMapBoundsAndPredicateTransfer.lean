/- Reading edition
Proves quantitative closure rules for polynomial maps and transfers complex predicates to
real and valued settings using coordinate representations and polynomial substitution.
-/

import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.B.BoundedAlgebraicInterface

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.K.P
open MvPolynomial Finset AlgebraicHeight Complex
attribute [local irreducible] scale2

section
variable {K α β γ ι : Type} [Field K] [FiniteCoords K α] [FiniteCoords K β] [FiniteCoords K γ] {R R' : ℕ} {f : α → β} {T : thetaChar K} {t : Finset ι}
theorem mono (h : ArithmeticCompatibleForms K R f) (l : R ≤ R') : ArithmeticCompatibleForms K R' f := fun j => (h j).imp fun _ k => ⟨permutation_expansion_mono k.1 l, k.2⟩
theorem eqv_of_le {w w'} {a a' : α} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' :=
  fun P Q p q => h P Q (permutation_expansion_mono p l) (permutation_expansion_mono q l)
theorem eqv_symm2 {w w'} {a a' : α} (h : Eqv T R w a w' a') : Eqv T R w' a' w a := fun P Q p q => (h P Q p q).symm
theorem predicate_bound_mono {S : T.W → α → Prop} (h : isTypeInvariant T R S) (l : R ≤ R') : isTypeInvariant T R' S := fun _ _ _ _ e => h _ _ _ _ (eqv_of_le e l)
theorem co (h : ArithmeticCompatibleForms K R f) (j) : ArithmeticCompatibleForms K R fun a => FiniteCoords.e (K := K) (f a) j := fun _ => h j
theorem of_coordinate_bounds (h : ∀ j, ArithmeticCompatibleForms K R fun a => FiniteCoords.e (K := K) (f a) j) : ArithmeticCompatibleForms K R f := fun j => h j ()
theorem identity_bound (l : 1 ≤ R) : ArithmeticCompatibleForms K R fun a : α => a := fun j => ⟨X j, poly_bound_X l j, fun _ => (eval_X _).symm⟩
theorem constantLift {b : β} (h : hasBoundedCoords K R b) : ArithmeticCompatibleForms K R fun _ : α => b := fun j => ⟨C _, boundedPoly_C (h j), fun _ => (eval_C _).symm⟩
theorem rel {f g : α → K} (h : ArithmeticCompatibleForms K R f) (k : ArithmeticCompatibleForms K R g) : isTypeInvariant T R fun w a => T.r w (f a) (g a) := fun w a w' a' e r => by
  obtain ⟨⟨P, p, h⟩, Q, q, k⟩ := h (), k ()
  exact (congrArg₂ _ (h a') (k a')).mpr ((e P Q p q).1 ((congrArg₂ _ (h a) (k a)).mp r))
theorem sum2 {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, ArithmeticCompatibleForms K R (f i)) : ArithmeticCompatibleForms K (scale2^[4] R) fun a => ∑ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, poly_bound_sum_monomials c p, fun a => (sum_congr rfl fun i m => e i m a).trans (map_sum (eval _) _ _).symm⟩
variable (n : lexKey K α ≤ R)
include n
theorem abelianProd {f : ι → α → K} (c : t.card ≤ R) (h : ∀ i ∈ t, ArithmeticCompatibleForms K R (f i)) : ArithmeticCompatibleForms K (scale2^[8] R) fun a => ∏ i ∈ t, f i a := fun _ => by
  choose! P p e using fun i m => h i m ()
  exact ⟨_, boundedPoly_prod n c p, fun a => (prod_congr rfl fun i m => e i m a).trans (map_prod (eval _) _ _).symm⟩
variable (n' : lexKey K β ≤ R) (l : 2 ≤ R) (h : ArithmeticCompatibleForms K R f)
include n' l h
theorem exists_poly_pullback : ∃ φ : MvPolynomial (FiniteCoords.ι K β) K → MvPolynomial (FiniteCoords.ι K α) K, ∀ P, (productCoeff R P → productCoeff (scale2^[28] R) (φ P)) ∧
    ∀ a, ev (f a) P = ev a (φ P) := by
  choose P p e using h
  exact ⟨bind₁ P, fun Q => ⟨boundedPoly_bind n n' l p, fun a => (congrArg (eval · Q) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm⟩⟩
theorem comp {g : β → γ} (k : ArithmeticCompatibleForms K R g) : ArithmeticCompatibleForms K (scale2^[28] R) fun a => g (f a) := fun j =>
  let ⟨_, u⟩ := exists_poly_pullback n n' l h; let ⟨P, p, e⟩ := k j; ⟨_, (u P).1 p, fun a => (e _).trans ((u P).2 a)⟩
theorem predicate_comp {S : T.W → β → Prop} (k : isTypeInvariant T R S) : isTypeInvariant T (scale2^[28] R) fun w a => S w (f a) := fun w a w' a' e =>
  let ⟨_, u⟩ := exists_poly_pullback n n' l h
  k _ _ _ _ fun P Q p q => by simpa only [(u _).2] using e _ _ ((u P).1 p) ((u Q).1 q)
end
theorem eq_zero_of_zsmul_eq_zero {R : ℕ} (b : ScaleAtLeast65536 R) {k : ℕ} (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem right_base_of_compatible_forms (K : Type) [Field K] : polynomialClosureProperties K := fun α β _ _ _ b n n' => ⟨identity_bound (eq_zero_of_zsmul_eq_zero b), fun j => identity_bound (K := K) (α := α × β) (eq_zero_of_zsmul_eq_zero b) (Sum.inl j),
  fun j => identity_bound (K := K) (α := α × β) (eq_zero_of_zsmul_eq_zero b) (Sum.inr j),
  fun _ => constantLift, fun _ _ _ _ h k => mono (comp n n' (eq_zero_of_zsmul_eq_zero b) h k) (iterate_le_A_one_of_large b), fun _ _ _ c h => ⟨mono (sum2 c h) (iterate_le_A_one_of_large b),
    mono (abelianProd n c h) (iterate_le_A_one_of_large b)⟩, fun _ _ _ h k => predicate_bound_mono (predicate_comp n n' (eq_zero_of_zsmul_eq_zero b) h k) (iterate_le_A_one_of_large b)⟩

theorem height_bound_map {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) {R : ℕ} {z : K} (h : flagWeightsSatisfy R z) : flagWeightsSatisfy R (φ z) :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).trans (by rw [k.2.2.2, map_zero])⟩
theorem bound_of_injective_map {K L : Type} [Field K] [CommRing L] [Nontrivial L] (φ : K →+* L) {R : ℕ} {z : K} (h : flagWeightsSatisfy R (φ z)) : flagWeightsSatisfy R z :=
  h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (map_eq_zero φ).1 ((Polynomial.aeval_algHom_apply φ.toIntAlgHom z P).symm.trans k.2.2.2)⟩
theorem height_bound_of_mul_fourth_pow_eq_one {K : Type} [CommRing K] {R : ℕ} {z : K} (b : ScaleAtLeast65536 R) (c : ℕ) (l : c ≤ 16) (h : c * z ^ 4 = 1) : flagWeightsSatisfy R z := by
  have k : ∀ i, (Polynomial.monomial 4 (c : ℤ) - 1).coeff i = (if 4 = i then (c : ℤ) else 0) - if i = 0 then 1 else 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_monomial, Polynomial.coeff_one]
  have := eq_zero_of_zsmul_eq_zero b (k := 20)
  refine ⟨Polynomial.monomial 4 (c : ℤ) - 1, fun e => by simpa [e] using k 0, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i u => by
    rw [k, if_neg (by omega), if_neg (by omega), sub_zero], fun i => ?_, by simp [Polynomial.aeval_monomial, h]⟩
  rw [k, abs_le]
  split_ifs <;> omega
section
variable {α ι : Type} [FiniteCoords ℝ α] {R : ℕ} (b : ScaleAtLeast65536 R)
include b
theorem real_coordinates_of_complex_bound {z : ℂ} (h : flagWeightsSatisfy R z) : hasBoundedCoords ℝ (scale2^[8] R) z := fun j => by
  have k : ∀ c : ℂ, 16 * c ^ 4 = 1 → flagWeightsSatisfy (scale2^[8] R) (z * c + starRingEnd ℂ (z * c)) := fun c u =>
    have := bounded_mul6 h (height_bound_of_mul_fourth_pow_eq_one b 16 le_rfl u) (eq_zero_of_zsmul_eq_zero b)
    bounded_add4 this (height_bound_map _ this) ((eq_zero_of_zsmul_eq_zero b).trans (ground_le_iterated_scale 4 R))
  refine bound_of_injective_map ofRealHom ?_
  fin_cases j
  · convert k (1 / 2) (by norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.re = _ by simp; ring)
  · convert k (-I / 2) (by rw [div_pow, neg_pow, I_pow_four]; norm_num) using 1
    rw [add_conj]; exact congrArg ofReal (show z.im = _ by simp; ring)
theorem complex_eval_on_real_coords {P : MvPolynomial (FiniteCoords.ι ℝ α) ℂ} (h : productCoeff R P) : ArithmeticCompatibleForms ℝ (scale2^[8] R) fun a : α => eval (fun i => (FiniteCoords.e (K := ℝ) a i : ℂ)) P := fun j => by
  classical
  refine ⟨∑ m ∈ P.support, monomial m (FiniteCoords.e (K := ℝ) (P.coeff m) j), ⟨(totalDegree_finsetSum_le fun m u => (totalDegree_monomial_le _ _).trans
    ((le_totalDegree u).trans h.1)).trans (ground_le_iterated_scale _ _), fun m => ?_⟩, fun a => ?_⟩
  · simp only [coeff_sum, coeff_monomial, sum_ite_eq']
    split_ifs
    exacts [real_coordinates_of_complex_bound b (h.2 m) j, bounded_zero3 ((eq_zero_of_zsmul_eq_zero b).trans (ground_le_iterated_scale _ _))]
  · simp only [ev, map_sum, eval_monomial]
    rw [eval_eq]
    simp only [← ofReal_pow, ← ofReal_prod]
    fin_cases j
    exacts [(re_sum _ _).trans (sum_congr rfl fun _ _ => re_mul_ofReal _ _), (im_sum _ _).trans (sum_congr rfl fun _ _ => im_mul_ofReal _ _)]
variable (n : lexKey ℝ α ≤ R)
include n
theorem toC {f : α → ℂ} (h : ArithmeticCompatibleForms ℝ R f) : ∃ P, productCoeff (scale2^[12] R) P ∧ ∀ a, f a = eval (fun i => (FiniteCoords.e (K := ℝ) a i : ℂ)) P := by
  choose P p e using h
  have k : ∀ j, productCoeff R (map ofRealHom (P j)) := fun j => ⟨(Finset.sup_mono (support_map_subset _ _)).trans (p j).1, fun m =>
    (coeff_map ofRealHom _ m).symm ▸ height_bound_map _ ((p j).2 m)⟩
  refine ⟨∑ j : Fin 2, map ofRealHom (P j) * C (I ^ j.1), poly_bound_sum_monomials (R := scale2^[8] R) ((eq_zero_of_zsmul_eq_zero b (k := 2)).trans (ground_le_iterated_scale 8 R)) fun j _ => boundedPoly_mul n (k j)
    (boundedPoly_C (height_bound_of_mul_fourth_pow_eq_one b 1 (by omega) (by rw [← pow_mul, mul_comm j.1, pow_mul]; simp))) (eq_zero_of_zsmul_eq_zero b), fun a => ?_⟩
  have u : ∀ j, eval (fun i => (FiniteCoords.e (K := ℝ) a i : ℂ)) (map ofRealHom (P j)) = (FiniteCoords.e (K := ℝ) (f a) j : ℂ) := fun j => by
    rw [e, eval_map]; exact (eval₂_comp ofRealHom _ _).symm
  rw [Fin.sum_univ_two, map_add, map_mul, map_mul, u, u, eval_C, eval_C]
  exact (re_add_im (f a)).symm.trans (congrArg₂ _ (mul_one _).symm (congrArg _ (pow_one _).symm))
theorem complex_prod_over_real {t : Finset ι} {f : ι → α → ℂ} (c : t.card ≤ R) (h : ∀ i ∈ t, ArithmeticCompatibleForms ℝ R (f i)) :
    ArithmeticCompatibleForms ℝ (scale2^[28] R) fun a => ∏ i ∈ t, f i a := by
  choose! P p e using fun i m => toC b n (h i m)
  simpa only [map_prod, ← Function.iterate_add_apply, fun a => prod_congr rfl fun i m => e i m a] using
    complex_eval_on_real_coords (b.trans ((ground_le_iterated_scale 12 R).trans (ground_le_iterated_scale 8 _))) (boundedPoly_prod (n.trans (ground_le_iterated_scale 12 R)) (c.trans (ground_le_iterated_scale 12 R)) p)
end
class ComplexRealCoordsCompat (α : Type) [FiniteCoords ℂ α] [FiniteCoords ℝ α] : Prop where
  a : ∀ j b, ∃ j', ∀ x : α, FiniteCoords.e (K := ℝ) (FiniteCoords.e (K := ℂ) x j) b = FiniteCoords.e (K := ℝ) x j'
  b : ∀ j', ∃ j b, ∀ x : α, FiniteCoords.e (K := ℝ) (FiniteCoords.e (K := ℂ) x j) b = FiniteCoords.e (K := ℝ) x j'
section
variable {α β σ τ : Type} [FiniteCoords ℂ α] [FiniteCoords ℝ α] [u : ComplexRealCoordsCompat α] [Fintype σ] [Fintype τ] {R : ℕ}
instance : ComplexRealCoordsCompat ℂ := ⟨fun _ b => ⟨b, fun _ => rfl⟩, fun b => ⟨(), b, fun _ => rfl⟩⟩
instance : ComplexRealCoordsCompat Unit := ⟨(·.elim), (·.elim)⟩
instance [FiniteCoords ℂ β] [FiniteCoords ℝ β] [v : ComplexRealCoordsCompat β] : ComplexRealCoordsCompat (α × β) := ⟨Sum.rec (fun j b => (u.a j b).elim fun k e => ⟨.inl k, (e ·.1)⟩) fun j b => (v.a j b).elim fun k e => ⟨.inr k, (e ·.2)⟩,
  Sum.rec (fun k => let ⟨j, b, e⟩ := u.b k; ⟨.inl j, b, (e ·.1)⟩) fun k => let ⟨j, b, e⟩ := v.b k; ⟨.inr j, b, (e ·.2)⟩⟩
instance : ComplexRealCoordsCompat (σ → α) := ⟨fun j b => (u.a j.2 b).elim fun k e => ⟨(j.1, k), fun x => e (x j.1)⟩,
  fun k => let ⟨j, b, e⟩ := u.b k.2; ⟨(k.1, j), b, fun x => e (x k.1)⟩⟩
instance : ComplexRealCoordsCompat (Matrix σ τ α) := inferInstanceAs (ComplexRealCoordsCompat (σ → τ → α))
variable (b : ScaleAtLeast65536 R) (n' : lexKey ℂ α ≤ R) (n : lexKey ℝ α ≤ R)
include b n n'
theorem complex_eval_as_real_map {P : MvPolynomial (FiniteCoords.ι ℂ α) ℂ} (h : productCoeff R P) : ArithmeticCompatibleForms ℝ (scale2^[48] R) fun a : α => ev a P := by
  choose Q q e using fun j => toC b n (f := fun a : α => FiniteCoords.e (K := ℂ) a j) fun c => (u.a j c).elim fun k e =>
    ⟨X k, poly_bound_X (eq_zero_of_zsmul_eq_zero b) k, fun a => (e a).trans (eval_X _).symm⟩
  have l := ground_le_iterated_scale 12 R
  exact (congrArg _ (_root_.funext fun a => (congrArg (eval · P) (_root_.funext (e · a))).trans (eval₂Hom_bind₁ _ _ _ _).symm)).mpr
    (complex_eval_on_real_coords (b.trans (l.trans (ground_le_iterated_scale 28 _))) (boundedPoly_bind (n.trans l) (n'.trans l) ((eq_zero_of_zsmul_eq_zero b).trans l) q (permutation_expansion_mono h l)))
theorem realPeriodCoords [FiniteCoords ℂ β] [FiniteCoords ℝ β] [v : ComplexRealCoordsCompat β] {f : α → β} (h : ArithmeticCompatibleForms ℂ R f) : ArithmeticCompatibleForms ℝ (scale2^[48] R) f := fun k =>
  let ⟨j, c, e⟩ := v.b k; let ⟨_, p, q⟩ := h j
  (complex_eval_as_real_map b n' n p c).imp fun _ r => ⟨r.1, fun a => ((e _).symm.trans (congrArg (FiniteCoords.e (K := ℝ) · c) (q a))).trans (r.2 a)⟩
theorem real_predicate_of_complex {S : α → Prop} (h : coeffBound2 R S) : PointedDifferentialAlgebra (scale2^[48] R) S := fun _ a _ a' e => h () a () a' fun P Q p q => by
  have k : ∀ {a a' : α}, Eqv realOrder (scale2^[48] R) () a () a' → ev a P = ev a Q → ev a' P = ev a' Q := fun e r => (FiniteCoords.e (K := ℝ)).injective
    (_root_.funext fun c => le_antisymm (rel (T := realOrder) (co (complex_eval_as_real_map b n' n p) c) (co (complex_eval_as_real_map b n' n q) c) _ _ _ _ e (congrArg (FiniteCoords.e · c) r).le)
      (rel (T := realOrder) (co (complex_eval_as_real_map b n' n q) c) (co (complex_eval_as_real_map b n' n p) c) _ _ _ _ e (congrArg (FiniteCoords.e · c) r).ge))
  exact ⟨k e, k (eqv_symm2 e)⟩
end
theorem valuation_predicate_of_complex {α : Type} [FiniteCoords ℂ α] {R : ℕ} (b : ScaleAtLeast65536 R) (n' : lexKey ℂ α ≤ R) {S : α → Prop} (h : coeffBound2 R S) : valuedInvariant (scale2^[12] R) fun _ => S := fun O a O' a' e => h () a () a' fun P Q p q => by
  have l := ground_le_iterated_scale 8 R
  have k : productCoeff (scale2^[4] (scale2^[8] R)) (∑ i, cond i P (C ((-1 : ℤ) : ℂ) * Q)) := poly_bound_sum_monomials ((eq_zero_of_zsmul_eq_zero b (k := 2)).trans l)
    fun | true, _ => permutation_expansion_mono p l | false, _ => boundedPoly_mul n' (boundedPoly_C (of_int_cast_abs_le (by simpa using eq_zero_of_zsmul_eq_zero b (k := 1)) (eq_zero_of_zsmul_eq_zero b))) q (eq_zero_of_zsmul_eq_zero b)
  have := e _ _ k (boundedPoly_C (bounded_zero3 ((eq_zero_of_zsmul_eq_zero b).trans (ground_le_iterated_scale 12 R))))
  simpa [valuationOrder, complexEquality, ev, add_neg_eq_zero] using this
theorem exists_int_lift_of_reduction : BoundedResidueBasisDegree := fun σ _ R S b n h => by
  have n' : lexKey ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  refine ⟨predicate_bound_mono (real_predicate_of_complex (b.trans (scale_le_level_bound R)) (n'.trans (scale_le_level_bound R)) ((Fintype.card_prod σ (Fin 2)).trans_le (val_prod_le_add n (eq_zero_of_zsmul_eq_zero b (k := 2))))
    (predicate_bound_mono h (scale_le_level_bound R))) (iterate_le_A_one_of_large (k := 49) b), predicate_bound_mono (valuation_predicate_of_complex b n' h) (iterate_le_A_one_of_large b), fun τ f x => h () x () _ fun P Q p q => ?_⟩
  have k : ∀ P, productCoeff R P → ev (τ ∘ x) P = τ (ev x P) := fun P p => by
    simp only [ev, eval_eq, map_sum, map_mul, map_prod, map_pow, f _ (p.2 _)]; rfl
  rw [k P p, k Q q]
  exact τ.injective.eq_iff.symm
theorem le_ack_iterate2 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem exists_normalized_annihilator_matrix (output : complexFiberWitnesses) (mem_roots_map_of_eval_eq_zero : coordinateHeightTransfer) : boundedSubspaceSpanning := fun σ _ R U b n h => by
  classical
  have n' : lexKey ℂ (σ → ℂ) ≤ R := (Fintype.card_prod σ Unit).trans_le (by simpa using n)
  have hSnd : ArithmeticCompatibleForms ℂ R (Prod.snd : Unit × (σ → ℂ) → _) := fun j => identity_bound (K := ℂ) (α := Unit × (σ → ℂ)) (eq_zero_of_zsmul_eq_zero b) (Sum.inr j)
  have hCoordRel : ∀ i (c : ℤ), |c| ≤ 1 → coeffBound2 (A 1 R) fun p : Unit × (σ → ℂ) => p.2 i = c := fun i c u => predicate_bound_mono (rel (T := complexEquality) (co hSnd (i, ()))
    (constantLift fun _ => of_int_cast_abs_le (u.trans (by exact_mod_cast eq_zero_of_zsmul_eq_zero b (k := 1))) (eq_zero_of_zsmul_eq_zero b))) (le_ack_iterate2 1 R)
  refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun _ k => k.1)
  induction hs : (univ.filter (x · ≠ 0)) using Finset.strongInduction generalizing x with | _ s ih
  obtain rfl | z := em (x = 0)
  · exact zero_mem _
  obtain ⟨i, z⟩ := Function.ne_iff.1 z
  obtain ⟨y, ⟨u, v, w⟩, r⟩ := (output Unit (σ → ℂ) _ (b.trans (le_ack_iterate2 1 R)) (Nat.zero_le _) (n'.trans (le_ack_iterate2 1 R))
    (fun _ p => p.2 ∈ U ∧ p.2 i = (1 : ℤ) ∧ ∀ j, x j = 0 → p.2 j = (0 : ℤ)) (fun _ _ _ _ e k => ⟨predicate_bound_mono (predicate_comp
      ((Fintype.card_sum (α := Empty)).trans_le ((zero_add _).trans_le n')) n' (eq_zero_of_zsmul_eq_zero b) hSnd h) (iterate_le_A_one_of_large b) _ _ _ _ e k.1,
      hCoordRel i 1 le_rfl _ _ _ _ e k.2.1, fun j o => hCoordRel j 0 zero_le_one _ _ _ _ e (k.2.2 j o)⟩) () () ((x i)⁻¹ • x)
        ⟨U.smul_mem _ m, by simpa using inv_mul_cancel₀ z, fun j o => by simp [o]⟩).1
  have l := (le_ack_iterate2 1 R).trans (le_ack_iterate2 2 _)
  rw [← sub_add_cancel x (x i • y)]
  refine add_mem (ih _ (hs ▸ (ssubset_iff_of_subset fun j o => ?_).2 ⟨i, by simpa using z, by simp [show y i = _ from v]⟩) _
    (sub_mem m (U.smul_mem _ u)) rfl) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, fun j => alg_bound_mono
      (mem_roots_map_of_eval_eq_zero.1 Unit _ _ (b.trans l) (Nat.zero_le _) (n'.trans l) () y (·.elim) r j) (le_ack_iterate2 1 _)⟩))
  exact mem_filter.2 ⟨mem_univ j, fun k => (mem_filter.1 o).2 (by simp [k, show y j = _ from w j k])⟩

end PureShimuraBounds2.K.P
