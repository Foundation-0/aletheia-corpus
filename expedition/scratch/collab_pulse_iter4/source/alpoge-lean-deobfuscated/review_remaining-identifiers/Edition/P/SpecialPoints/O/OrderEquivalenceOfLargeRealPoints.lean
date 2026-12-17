/- Reading edition
Counts bounded algebraic numbers and bounded-coefficient polynomials, defines order
equivalence of points under all bounded polynomials, and shows points with sufficiently
large coordinates are equivalent.
-/

import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly
import P.SpecialPoints.L.LeveledFieldOperationClosure
import P.SpecialPoints.S.SignConditionTransferForRealPolynomials

set_option autoImplicit false
set_option pp.maxSteps 200
noncomputable section
namespace PureShimuraBounds2.K.SameCoset
open MvPolynomial Filter Topology SignType Set AlgebraicHeight

theorem sign_eq_of_nonpos_iff_of_nonneg_iff {a b : ℝ} (h : a ≤ 0 ↔ b ≤ 0) (k : 0 ≤ a ↔ 0 ≤ b) : sign a = sign b := by
  rcases lt_trichotomy a 0 with c | c | c
  · rw [sign_neg c, sign_neg (lt_of_not_ge fun e => c.not_ge (k.2 e))]
  · rw [c, le_antisymm (h.1 c.le) (k.1 c.ge)]
  · rw [sign_pos c, sign_pos (lt_of_not_ge fun e => c.not_ge (h.2 e))]
theorem le_iff_le_of_sign_sub_eq {a b c d : ℝ} (h : sign (a - b) = sign (c - d)) : a ≤ b ↔ c ≤ d := by
  rw [← sub_nonpos, ← sign_nonpos_iff, h, sign_nonpos_iff, sub_nonpos]
theorem fieldClosureComparison_core_real_le : FieldClosureComparison.Core (K := ℝ) (K' := ℝ) (· ≤ ·) (· ≤ ·) := fun d S f ok b => by
  have l : d + 2 + 3 * (d * (d + 1)) ≤ ack 4 (ack 4 d) := by
    refine le_trans ?_ ((tensorPow_le_ack_three_twice d).trans (ack_le_ack (by omega) (ack_le_ack (by omega) le_rfl)))
    rcases d with _ | d
    · decide
    · exact le_trans (by nlinarith [Nat.zero_le (d ^ 3), Nat.zero_le (d ^ 2)]) (twice_pow_le (a := d + 1 + 2) (b := 3) le_rfl (by omega))
  obtain ⟨b', h⟩ := adjugateTracePairing d (fun m => FieldClosureComparison.valClosure (d + 2 + 3 * m) S) (fun _ => FieldClosureComparison.closure_finite_of_finite f) (fun _ _ l _ a => FieldClosureComparison.up a (by omega))
    (fun k l => FieldClosureComparison.up (FieldClosureComparison.exists_aux_bound_of_ack_estimates k) (by omega)) (fun m x a y b z c w e => FieldClosureComparison.up (FieldClosureComparison.sub2 (FieldClosureComparison.mul a b) (FieldClosureComparison.mul c e)) (by omega))
    (fun x a => sign_eq_of_nonpos_iff_of_nonneg_iff (ok x (FieldClosureComparison.up a l) 0 FieldClosureComparison.coe_coeff_ne_zero) (ok 0 FieldClosureComparison.coe_coeff_ne_zero x (FieldClosureComparison.up a l))) b
  refine ⟨b', forall_mem_image.2 fun P p => forall_mem_image.2 fun Q q => le_iff_le_of_sign_sub_eq ?_⟩
  simpa using h (P - Q) (FieldClosureComparison.Poly2.sub2 p q).1 fun k => FieldClosureComparison.up ((FieldClosureComparison.Poly2.sub2 p q).2 k) (by omega)

theorem encard_biUnion_le_mul {α β : Type} {A : Set α} {f : α → Set β} {m n : ℕ} (h : A.encard ≤ m) (k : ∀ a ∈ A, (f a).encard ≤ n) :
    (⋃ a ∈ A, f a).encard ≤ (m * n : ℕ) := by
  refine le_trans ?_ ((mul_le_mul_left h (n : ℕ∞)).trans_eq (Nat.cast_mul m n).symm)
  have := finite_of_encard_le_coe h
  clear h
  induction A, this using Finite.induction_on with
  | empty => simp
  | insert i _ ih =>
    rw [biUnion_insert, encard_insert_of_notMem i, add_mul, one_mul, add_comm]
    exact (encard_union_le _ _).trans (add_le_add (k _ (.inl rfl)) (ih fun a m => k a (.inr m)))
theorem encard_le_pow_of_injOn {α β ι : Type} [Fintype ι] {A : Set α} {B : Set β} {m : ℕ} (f : β → ι → α) (h : A.encard ≤ m) (k : ∀ b ∈ B, ∀ i, f b i ∈ A)
    (i : InjOn f B) : B.encard ≤ (m ^ Fintype.card ι : ℕ) := by
  refine (encard_le_encard_of_injOn (t := univ.pi fun _ => A) (fun b m i _ => k b m i) i).trans ?_
  rw [encard_pi_eq_prod_encard, Finset.prod_const, Nat.cast_pow]
  exact pow_le_pow_left' h _
theorem crtEquiv {p : Polynomial ℝ} {n : ℕ} (z : p ≠ 0) (d : p.natDegree ≤ n) : {t | p.eval t = 0}.encard ≤ n :=
  (encard_le_encard (t := p.roots.toFinset) fun t m => by simpa [z] using m).trans (by
    rw [encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.2 ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans d)))
theorem encard_bounded_algebraic_le (s : ℕ) : {z : ℝ | flagWeightsSatisfy s z}.encard ≤ scale2^[3] s := by
  have a := encard_le_pow_of_injOn (A := Icc (-s : ℤ) s) (B := {P : Polynomial ℤ | P ≠ 0 ∧ P.natDegree ≤ s ∧ ∀ i, |P.coeff i| ≤ s}) (m := scale2 s)
    (fun P (i : Fin (s + 1)) => P.coeff i) (by
      rw [← Finset.coe_Icc, encard_coe_eq_coe_finsetCard, Int.card_Icc]
      exact Nat.cast_le.2 (le_trans (show _ ≤ 2 * (s + 2) by omega) ((Nat.mul_le_mul_right _ (by omega)).trans (square_le_bound s))))
    (fun P m i => abs_le.1 (m.2.2 i)) fun _ a _ b e =>
      (Polynomial.ext_iff_natDegree_le a.2.1 b.2.1).2 fun i l => congrFun e ⟨i, Nat.lt_succ_of_le l⟩
  refine le_trans (encard_le_encard fun z (⟨P, h⟩ : flagWeightsSatisfy s z) => mem_biUnion (x := P) (by exact ⟨h.1, h.2.1, h.2.2.1⟩)
    (by exact (Polynomial.eval_map_algebraMap P z).trans h.2.2.2)) ((encard_biUnion_le_mul a fun P m => crtEquiv ((Polynomial.map_ne_zero_iff
      (algebraMap ℤ ℝ).injective_int).2 m.1) (Polynomial.natDegree_map_le.trans m.2.1)).trans (Nat.cast_le.2 ?_))
  have := scale_le_level_bound s
  exact val_prod_le_add (x := scale2 (scale2 s)) (twice_pow_le (by omega) (by simp; omega)) (ground_le_iterated_scale 2 s)
variable {σ τ : Type} {R R' : ℕ} {x y z : σ → ℝ} {P Q : MvPolynomial σ ℝ} {c t : ℝ}
theorem exponent_le_of_totalDegree_le3 (h : P.totalDegree ≤ R) {m : σ →₀ ℕ} (k : m ∈ P.support) (i : σ) : m i ≤ R :=
  (monomial_le_degreeOf i k).trans ((degreeOf_le_totalDegree P i).trans h)
theorem encard_productCoeff_le [Fintype σ] (n : Fintype.card σ ≤ R) : {P : MvPolynomial σ ℝ | productCoeff R P}.encard ≤ scale2^[4] R := by
  classical
  refine (encard_le_pow_of_injOn (fun P (m : σ → Fin (R + 1)) => P.coeff (Finsupp.equivFunOnFinite.symm fun i => m i)) (encard_bounded_algebraic_le R) (fun P h _ => h.2 _)
    fun P a Q b e => MvPolynomial.ext _ _ fun m => ?_).trans (Nat.cast_le.2 ?_)
  · by_cases l : ∀ i, m i ≤ R
    · simpa using congrFun e fun i => ⟨m i, Nat.lt_succ_of_le (l i)⟩
    · rw [notMem_support_iff.1 fun k => l (exponent_le_of_totalDegree_le3 a.1 k), notMem_support_iff.1 fun k => l (exponent_le_of_totalDegree_le3 b.1 k)]
  · have := (card_exponent_fun_le n).trans (ground_le_iterated_scale 2 (scale2 R))
    exact twice_pow_le (x := scale2^[3] R) (by omega) (this.trans (Nat.le_add_right _ _))

def E (R : ℕ) (x y : σ → ℝ) : Prop := ∀ P Q, productCoeff R P → productCoeff R Q → (eval x P ≤ eval x Q ↔ eval y P ≤ eval y Q)
theorem E.mono (h : E R' x y) (l : R ≤ R') : E R x y := fun P Q p q => h P Q (permutation_expansion_mono p l) (permutation_expansion_mono q l)
theorem E.symm (h : E R x y) : E R y x := fun P Q p q => (h P Q p q).symm
theorem E.trans (h : E R x y) (k : E R y z) : E R x z := fun P Q p q => (h P Q p q).trans (k P Q p q)
theorem E.eq (h : E R x y) (p : productCoeff R P) (q : productCoeff R Q) (e : eval x P = eval x Q) : eval y P = eval y Q :=
  le_antisymm ((h P Q p q).1 e.le) ((h Q P q p).1 e.ge)
theorem bounded_polynomial_zero (p : productCoeff R P) : productCoeff R (0 : MvPolynomial τ ℝ) := ⟨R.zero_le, fun _ => bounded_zero3 (one_le_of_bounded (p.2 0))⟩
theorem E.comp (h : E R x y) {f : τ → σ} (i : Function.Injective f) {x' y' : τ → ℝ} (a : ∀ j, x (f j) = x' j) (b : ∀ j, y (f j) = y' j) :
    E R x' y' := fun P Q p q => by
  have k : ∀ P : MvPolynomial τ ℝ, productCoeff R P → productCoeff R (rename f P) := fun P p => ⟨(totalDegree_rename_le _ _).trans p.1, fun m => by
    by_cases z : (rename f P).coeff m = 0
    · exact z ▸ bounded_zero3 (one_le_of_bounded (p.2 0))
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ z
      exact coeff_rename_mapDomain f i P u ▸ p.2 u⟩
  simpa only [eval_rename, show x ∘ f = x' from funext a, show y ∘ f = y' from funext b] using h _ _ (k P p) (k Q q)
theorem productCoeff_sub (p : productCoeff R P) (q : productCoeff R Q) (l : 2 ≤ R) : productCoeff (scale2^[8] R) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le p.1 q.1).trans (ground_le_iterated_scale 8 R)), fun m => by
    simpa [sub_eq_add_neg] using bounded_add4 (alg_bound_mono (p.2 m) (ground_le_iterated_scale 4 R)) (bounded_mul6 (of_int_cast_abs_le (c := -1) (by simp; omega) (by omega)) (q.2 m) l)
      (l.trans (ground_le_iterated_scale 4 R))⟩
theorem target_matches (l : 2 ≤ R) (h : ∀ D, productCoeff (scale2^[8] R) D → sign (eval x D) = sign (eval y D)) : E R x y := fun P Q p q =>
  le_iff_le_of_sign_sub_eq (by simpa using h _ (productCoeff_sub p q l))
theorem eq_zero_of_zsmul_eq_zero (b : ScaleAtLeast65536 R) : 2 ≤ R := le_trans (by omega) b

theorem equiv_of_large_second_coords (l : 2 ≤ R) {u u' : ℝ} (h : (scale2^[10] R : ℕ) ≤ t) (a : t ^ scale2^[10] R ≤ u) (b : t ^ scale2^[10] R ≤ u') :
    E R (Sum.elim (fun _ : Unit => t) fun _ : Unit => u) (Sum.elim (fun _ => t) fun _ => u') := target_matches l fun D d => by
  rw [show scale2^[10] R = scale2 (scale2 (scale2^[8] R)) from rfl] at h a b
  have s2 := l.trans (ground_le_iterated_scale 8 R)
  generalize scale2^[8] R = s at *
  rcases eq_or_ne D 0 with rfl | z
  · simp
  obtain ⟨i, m, M⟩ := D.support.exists_max_image (fun m => toLex (m (.inr ()), m (.inl ()))) (support_nonempty.2 z)
  have hSucc := square_le_bound s
  have hSuccPow := square_le_bound (scale2 s)
  have t1 : 1 ≤ t := le_trans (by exact_mod_cast by nlinarith) h
  have A := fun m => EqualityExpansion.algebraic_height_properties s _ (EqualityExpansion.height_bound_map Complex.ofRealHom (d.2 m))
  have k : ∀ u, t ^ scale2 (scale2 s) ≤ u → sign (eval (Sum.elim (fun _ : Unit => t) fun _ : Unit => u) D) = sign (D.coeff i) := fun u a => by
    have u1 : 1 ≤ u := (one_le_pow₀ t1).trans a
    rw [eval_eq']
    refine hermitianDomain2 (M := s + 1) (B := t) m (fun j => Finset.prod_pos fun o _ => pow_pos (by rcases o with _ | _ <;> simp <;> linarith) _)
      (fun j n e => ?_) (fun j => by simpa using (A j).1) (by simpa using (A i).2.1 (by simpa using m)) (lt_of_lt_of_le ?_ h)
    · simp only [Fintype.prod_sum_type, Finset.univ_unique, Finset.prod_singleton, Sum.elim_inl, Sum.elim_inr, PUnit.default_eq_unit]
      rw [← mul_assoc, ← pow_succ']
      rcases Prod.Lex.toLex_le_toLex.1 (M j n) with o | o
      · have := exponent_le_of_totalDegree_le3 d.1 n (.inl ())
        exact (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ t1 (by nlinarith)).trans a) (by positivity)).trans ((pow_succ' _ _).ge.trans
          ((pow_le_pow_right₀ u1 o).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ t1))))
      · rw [show j (.inr ()) = i (.inr ()) from o.1]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t1 (lt_of_le_of_ne o.2 fun w => e (Finsupp.ext fun
          | .inl _ => w
          | .inr _ => o.1))) (by positivity)
    · have := support_card_and_exponent_bounds (σ := Unit ⊕ Unit) (by simpa using s2) d.1
      exact_mod_cast (Nat.mul_le_mul this (show (s + 1) * (s + 1) ≤ scale2 s by nlinarith)).trans_lt (by nlinarith)
  rw [k u a, k u' b]
theorem upperRay : effectiveRealTailBounds := fun R b => ⟨fun S d f u l => by
    obtain ⟨u', s, a⟩ := (f.and_eventually (eventually_ge_atTop _)).exists
    refine d () u' () u ((equiv_of_large_second_coords (eq_zero_of_zsmul_eq_zero b) le_rfl a (le_trans ?_ l)).comp Sum.inr_injective (fun _ => rfl) fun _ => rfl) s
    exact_mod_cast (twice_pow_le (x := scale2^[10] R) (by omega) (by omega)).trans (iterate_le_A_one_of_large (k := 11) b), fun S d t l f u m => by
    obtain ⟨u', s, a⟩ := (f.and_eventually (eventually_ge_atTop _)).exists
    have k := iterate_le_A_one_of_large (k := 10) b
    have h := (Nat.cast_le.2 k).trans l
    exact d () (t, u') () (t, u) (equiv_of_large_second_coords (eq_zero_of_zsmul_eq_zero b) h a ((pow_le_pow_right₀ (le_trans (by
      exact_mod_cast one_le_two.trans ((eq_zero_of_zsmul_eq_zero b).trans (ground_le_iterated_scale 10 R))) h) k).trans m)) s⟩
end PureShimuraBounds2.K.SameCoset
