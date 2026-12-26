/- Reading edition
Defines when an element is a root of a monic polynomial with height-bounded multivariate
integer coefficients over given generators, and shows this persists under sums, products,
differences and finite families via Ackermann-type bounds.
-/

import P.SpecialPoints.E.EffectiveResidueSeparationStatements
import P.PureShimura.S.SpecializationSeparationBounds
import P.AdditionalResults.T.TowerAndAckermannComparisons

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds2.EffectiveResidueSeparation
open MvPolynomial Siegel2.FrobeniusProjectiveFiltration.Height3 PureShimura2.H PureShimura2.H.HeightBoundedAlgebraics
open GrowthBounds hiding permutation_expansion_mono
open Siegel2.FrobeniusProjectiveFiltration hiding encodedChartWitness polyEval2 rat_poly_eval_eq_aeval polyEval_mem_of_gens_mem

theorem le_bound_step_five {j X a : ℕ} (h : Le j X a) : Le (j + 5) X (scaledRootBound a) :=
  (Le.pow (j := j + 3) ((h.add (Le.of_nat2 (a := 2) (by decide))).mono (by omega)) (Le.of_nat2 (a := 3) (by decide))).of_le2 (by
    unfold scaledRootBound; nlinarith [Nat.zero_le a, Nat.zero_le (a * a)])
theorem tower_bound_of_le {X a : ℕ} (hX : GrowthBounds.ScaleAtLeast65536 X) (h : Le 99 X a := by
    repeat' first
      | exact GrowthBounds.Le.pairSub le_rfl | exact GrowthBounds.Le.pairSub (by assumption) | exact GrowthBounds.Le.of_nat2 (by decide)
      | with_reducible apply PureShimuraBounds2.EffectiveResidueSeparation.le_bound_step_five | with_reducible apply GrowthBounds.Le.pow | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.add | with_reducible apply GrowthBounds.Le.factorial3 | exact GrowthBounds.Le.pairSub (by omega)) : a ≤ E 1 X :=
  le_E_one_of_Le hX h
theorem iterate_le_ack_bound : iteratedExponentialAckBound := fun j R _ h => (iterate_le_ack_five (lt_ack_right 5 R).le j).trans (ack_le_ack (Nat.le_succ 5) (h.trans
  ((iterate_le_ack_five (lt_ack_right 5 R).le 1).trans ((ack_succ_right_le_ack_succ_left 5 (R + 1)).trans (ack_mono_right 6 (lt_ack_right 6 R))))))
theorem le_ack_iterate2 (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) k R
theorem A_comp_eq_add (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem nine_le_of_large {X : ℕ} (h : GrowthBounds.ScaleAtLeast65536 X) : 9 ≤ X := le_trans (by norm_num) h

def Place2 (j X : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, Le j X c ∧ PolyBoundedBy c f
namespace Place2
variable {j j' X a : ℕ} {f f' : ℕ → ℕ}
theorem const (a : ℕ) (h : a ≤ X := by omega) : Place2 0 X fun _ => a := ⟨a, .pairSub h, .const a⟩
theorem id2 : Place2 0 X fun P => P := ⟨1, .discriminant_estimates_le_bound, .id2⟩
theorem mul (h : Place2 j X f) (h' : Place2 j' X f') : Place2 (max j j' + 1) X fun P => f P * f' P :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, (a.mono (le_max_left _ _)).add (c.mono (le_max_right _ _)), b.mul d⟩
theorem add (h : Place2 j X f) (h' : Place2 j' X f') : Place2 (max j j' + 1) X fun P => f P + f' P :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, ((a.mono (le_max_left _ _)).max (c.mono (le_max_right _ _))).add .discriminant_estimates_le_bound, b.add d⟩
theorem pow (h : Place2 j X f) (n : ℕ) (l : n ≤ X := by omega) : Place2 (j + 1) X fun P => f P ^ n :=
  let ⟨_, a, b⟩ := h; ⟨_, a.mul (.pairSub l), b.pow n⟩
theorem mem_roots_map_of_eval_eq_zero (h : Place2 j X f) : Place2 (j + 2) X fun P => Height3.scaledRootBound (f P) :=
  let ⟨_, a, b⟩ := h
  ⟨_, ((a.max (.of_nat2 (a := 2) (by decide))).add .discriminant_estimates_le_bound).mul (.of_nat2 (a := 3) (by decide)), fun P l => le_trans
    (by unfold Height3.scaledRootBound; nlinarith [Nat.zero_le (f P), Nat.zero_le (f P * f P)]) (((b.add (.const 2)).pow 3) P l)⟩
theorem ex (h : Place2 j X f) (hX : GrowthBounds.ScaleAtLeast65536 X) (l : j ≤ 99 := by decide) : ∀ P, 2 ≤ P → f P ≤ P ^ E 1 X := fun P p =>
  let ⟨_, a, b⟩ := h; (b P p).trans (Nat.pow_le_pow_right (by omega) (le_E_one_of_Le hX (a.mono l)))
end Place2

variable {σ τ K L : Type} [Field K] [Field L] {T : σ → L} {a b : L} {X Y : ℕ} {f : MvPolynomial σ ℤ}
theorem zero_polynomial_bound : Height3.productCoeff (0 : MvPolynomial σ ℤ) Y := by simpa using natConst_polyBounded (τ := σ) (Nat.zero_le _)
theorem one_polynomial_bound : Height3.productCoeff (1 : MvPolynomial σ ℤ) Y := by simpa using natConst_polyBounded (τ := σ) (n := 1) Nat.one_le_two_pow
theorem polynomial_bound_of_small_coeffs {c : ℤ} (h : c.natAbs ≤ Y) : Height3.productCoeff (C c : MvPolynomial σ ℤ) Y := (HasPermutationExpansion.C c).mono (Nat.zero_le _) (by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h.trans Nat.lt_two_pow_self.le)
theorem poly_bound_sum_monomials {ι : Type} {s : Finset ι} {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, Height3.productCoeff (f i) Y) (c : s.card ≤ 2 ^ X) :
    Height3.productCoeff (∑ i ∈ s, f i) (X + Y) := fun t ρ u v => by
  rw [map_sum]
  refine (norm_sum_le_of_le _ fun i m => h i m t ρ u v).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_add 2, mul_assoc]
  exact mul_le_mul (natCast_le_two_pow_real c) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u (Nat.le_add_left _ _)) (by positivity))
    (by positivity) (by positivity)
theorem boundedPoly_prod {ι : Type} {f : ι → MvPolynomial σ ℤ} (s : Finset ι) (h : ∀ i ∈ s, Height3.productCoeff (f i) Y) :
    Height3.productCoeff (∏ i ∈ s, f i) (s.card * Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_polynomial_bound (σ := σ) (Y := 0)
  | insert i s m ih =>
    rw [Finset.prod_insert m, Finset.card_insert_of_notMem m, Nat.succ_mul, add_comm]
    exact boundedPoly_mul (h i (Finset.mem_insert_self _ _)) (ih fun j n => h j (Finset.mem_insert_of_mem n))
theorem rename_bound (e : σ → τ) (h : Height3.productCoeff f Y) : Height3.productCoeff (rename e f) Y := fun t ρ u v => aeval_rename e t f ▸ h _ ρ u fun _ => v _
theorem polynomial_mul_bound {p q : Polynomial (MvPolynomial σ ℤ)} (h : IsBoundedMonic p X) (h' : IsBoundedMonic q Y) : IsBoundedMonic (p * q) (2 * (X + Y)) := by
  have d := Polynomial.natDegree_mul_le.trans (add_le_add h.2.1 h'.2.1)
  refine ⟨h.1.mul h'.1, by omega, fun k => ?_⟩
  obtain l | l := lt_or_ge (X + Y) k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt l)]; exact zero_polynomial_bound
  · rw [Polynomial.coeff_mul, two_mul]
    exact poly_bound_sum_monomials (fun i _ => boundedPoly_mul (h.2.2 _) (h'.2.2 _)) (by
      rw [Finset.Nat.card_antidiagonal]; exact (Nat.succ_le_succ l).trans Nat.lt_two_pow_self)
theorem Condition.mono (h : Condition T a X) (l : X ≤ Y) : Condition T a Y := h.imp fun _ h => ⟨small_mono31 h.1 l, h.2⟩
theorem Condition.up (h : Condition T a X) (k : ℕ) : Condition T a (E k X) := h.mono (le_E k X)
theorem Condition.mem_of_mem_polyImage (h : Condition T a X) : a ∈ integralHull T := let ⟨p, u, e⟩ := h; mem_integral_hull_iff_integral.2 ⟨p, u.1, e⟩
theorem integral_of_bounded_poly (hX : GrowthBounds.ScaleAtLeast65536 X) (h : Height3.productCoeff f X) : Condition T (aeval T f) X := ⟨Polynomial.X - Polynomial.C f, ⟨Polynomial.monic_X_sub_C f,
  (Polynomial.natDegree_X_sub_C f).le.trans (by have := nine_le_of_large hX; omega), fun k => by
    rcases k with _ | _ | k
    · intro t ρ u v; simpa using h t ρ u v
    · simpa using one_polynomial_bound (σ := σ) (Y := X)
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using zero_polynomial_bound (σ := σ) (Y := X)⟩, by simp [intPolyEval]⟩
theorem integral_generator (hX : GrowthBounds.ScaleAtLeast65536 X) (i : σ) : Condition T (T i) X := by
  simpa using integral_of_bounded_poly (T := T) hX (permutation_expansion_mono (poly_bound_X i) (by have := nine_le_of_large hX; omega))
theorem integral_zero2 (hX : GrowthBounds.ScaleAtLeast65536 X) : Condition T 0 X := by simpa using integral_of_bounded_poly (T := T) hX zero_polynomial_bound
theorem nat_cast_bound2 (hX : GrowthBounds.ScaleAtLeast65536 X) {n : ℕ} (h : n ≤ X) : Condition T n X := by simpa using integral_of_bounded_poly (T := T) hX (polynomial_bound_of_small_coeffs (c := n) h)
theorem Condition.reindex2 {T' : τ → L} (h : Condition T a X) (e : σ → τ) (r : ∀ i, T' (e i) = T i) : Condition T' a X := by
  obtain ⟨p, u, z⟩ := h
  refine ⟨p.map (rename e).toRingHom, ⟨u.1.map _, Polynomial.natDegree_map_le.trans u.2.1, fun k => ?_⟩, ?_⟩
  · rw [Polynomial.coeff_map]; exact rename_bound e (u.2.2 k)
  · rw [Polynomial.eval₂_map, ← z]; congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [intPolyEval, r]
theorem lead (hX : GrowthBounds.ScaleAtLeast65536 X) {q : Polynomial (MvPolynomial σ ℤ)} (d : q.natDegree ≤ X) (h : ∀ k, Height3.productCoeff (q.coeff k) X)
    (e : q.eval₂ (intPolyEval T) a = 0) : Condition T (intPolyEval T q.leadingCoeff * a) (E 1 X) := by
  obtain z | z := Nat.eq_zero_or_pos q.natDegree
  · rw [Polynomial.eq_C_of_natDegree_eq_zero z, Polynomial.eval₂_C] at e
    rw [Polynomial.leadingCoeff, z, e, zero_mul]; exact integral_zero2 (hX.E 1)
  refine ⟨q.integralNormalization, ⟨Polynomial.monic_integralNormalization (Polynomial.ne_zero_of_natDegree_gt z),
    (Polynomial.natDegree_eq_of_degree_eq Polynomial.degree_integralNormalization).le.trans (d.trans (le_E 1 X)), fun k => ?_⟩,
    by rw [Polynomial.integralNormalization_eval₂_leadingCoeff_mul z, e, mul_zero]⟩
  rw [Polynomial.integralNormalization_coeff]
  split_ifs
  exacts [one_polynomial_bound, permutation_expansion_mono (boundedPoly_mul (h k) (coeffBound_pow (h _) _)) (tower_bound_of_le hX)]
theorem exists_finite_root_set {p : Polynomial (MvPolynomial σ ℤ)} (h : IsBoundedMonic p X) (T : σ → L) :
    ∃ R : Finset L, R.card ≤ X ∧ ∀ b, b ∈ R ↔ p.eval₂ (intPolyEval T) b = 0 := by
  classical
  exact ⟨(p.map (intPolyEval T)).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    (Polynomial.natDegree_map_le.trans h.2.1)), fun b => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (h.1.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]⟩
theorem exists_common_annihilator (s : Finset L) (h : ∀ a ∈ s, Condition T a X) : ∃ p, IsBoundedMonic p (4 ^ s.card * X) ∧ ∀ a ∈ s, p.eval₂ (intPolyEval T) a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, ⟨Polynomial.monic_one, by simp, fun k => by rw [Polynomial.coeff_one]; split_ifs; exacts [one_polynomial_bound, zero_polynomial_bound]⟩, by simp⟩
  | insert a s m ih =>
    obtain ⟨p, u, e⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨q, v, z⟩ := ih fun b n => h b (Finset.mem_insert_of_mem n)
    refine ⟨p * q, small_mono31 (polynomial_mul_bound u v) ?_, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [Polynomial.eval₂_mul, e, zero_mul],
      fun b n => by rw [Polynomial.eval₂_mul, z b n, mul_zero]⟩⟩
    rw [Finset.card_insert_of_notMem m, pow_succ]
    nlinarith [Nat.le_mul_of_pos_left X (pow_pos four_pos s.card)]

variable [Fintype σ] [CharZero K] [IsAlgClosed K] [CharZero L] [IsAlgClosed L]
theorem exists_lift_of_monic_root {x : σ → K} (hx : IsTranscendenceBasis ℚ x) (φ : integralClosureSubring x →+* L) {w : τ → K} (hw : ∀ i, w i ∈ integralClosureSubring x)
    {p : Polynomial (MvPolynomial τ ℤ)} (hMonic33 : p.Monic) (e : p.eval₂ (intPolyEval fun i => val φ (w i)) a = 0) :
    ∃ b ∈ integralClosureSubring x, p.eval₂ (intPolyEval w) b = 0 ∧ val φ b = a := by
  obtain ⟨b, h1, h2, h3⟩ := (BoxAuxIndex.projective_height_properties σ K x hx L).2 φ (p.map (intPolyEval w)) a (hMonic33.map _) (coeff_map_mem_of_forall_mem _ hw p) (Eq.trans (by
    rw [hMonic33.natDegree_map, Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]; exact congrArg (· * _) (val_aeval6 φ hw _)) e)
  exact ⟨b, h1, (Polynomial.eval_map _ _).symm.trans h2, h3⟩
theorem block_statements_of_torsion_inputs (hT : IsTranscendenceBasis ℚ T) (h : IsBoundedAlgebraic T a Y) (d : indexWeight T a ≤ Y) : Condition T a ((Y + 1) * Y) := by
  obtain ⟨p, hMonic33, n, e, c⟩ := everyAtom.monic_relation_bound σ L T hT a h.1
  exact ⟨p, ⟨hMonic33, n.le.trans (d.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), fun k => (c Y _ (one_le_two_pow_real _) h k).mono
    (Nat.mul_le_mul_right _ (by omega)) (by rw [← pow_succ', ← pow_mul]; exact twice_last_radius_le_twice_total (Nat.mul_le_mul_left _ d))⟩,
    by rw [← Polynomial.eval_map, e, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
theorem bounded_algebraic_relation : scaledIntegralityTransitivity := by
  intro σ τ L _ _ _ _ _ T w a X ν hX c hCoeffMem hν hw ⟨q, hq, e⟩
  replace hX : GrowthBounds.ScaleAtLeast65536 X := hX
  classical
  obtain ⟨K, _, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (x : σ → K),
      IsTranscendenceBasis ℚ x := by
    obtain ⟨K, _, a, _, x, hx⟩ := exists_isAlgClosed_transcendenceBasis ℚ (Fintype.card σ)
    have := algebraRat.charZero K
    exact ⟨K, _, this, ‹_›, _, by
      convert (isTranscendenceBasis_equiv (Fintype.equivFin σ)).2 hx using 1; exact Subsingleton.elim _ _⟩
  obtain ⟨φ, hφ⟩ := (BoxAuxIndex.projective_height_properties σ K x hx L).1 T
  choose p hp hRootEval using hw
  choose u u1 hLeMul3 hProdLe23 using fun i => exists_lift_of_monic_root hx φ (var_mem_rational_hull x) (hp i).1 (a := ν * w i) (by rw [_root_.funext hφ]; exact hRootEval i)
  have nu : ∀ i, (ν : K) * (u i / ν) = u i := fun i => mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hCoeffMem.ne')
  have hQuotMem : ∀ i, u i / ν ∈ integralClosureSubring x := fun i => mem_of_natCast_mul_mem2 hCoeffMem (by rw [nu]; exact u1 i)
  obtain ⟨b, hTagBound, hCapacityBound, hCardBound⟩ := exists_lift_of_monic_root hx φ hQuotMem hq.1 (a := a) (by
    rwa [show (fun i => val φ (u i / ν)) = w from _root_.funext fun i => mul_left_cancel₀ (Nat.cast_ne_zero.2 hCoeffMem.ne') (by
      rw [← hProdLe23 i, ← val_natCast2 φ, ← val_mul52 φ (natCast_mem _ _) (hQuotMem i), nu])])
  have z := isBoundedAlgebraic_scaled_root hx (small_mono31 hq (le_boundStep X)) hCoeffMem ((hν.trans (le_boundStep X)).trans Nat.lt_two_pow_self.le) (fun i => by
    rw [nu]
    simpa using isBoundedAlgebraic_scaled_root hx (hp i) one_pos Nat.one_le_two_pow (fun i => by
      simpa using (Siegel2.FrobeniusProjectiveFiltration.diagonalEqualizer.coord3 i).mono (show 1 ≤ X by omega) (one_le_two_pow_real X)) (hLeMul3 i)) hCapacityBound
  choose S s1 s2 using fun i => exists_finite_root_set (hp i) x
  obtain ⟨R, r1, r2⟩ := relfinrank_bounds_of_orbit_card (T := x) (w := fun i => u i / ν) (W := (Finset.univ.biUnion S).image (· / ν)) (fun g i =>
    Finset.mem_image.2 ⟨g (u i), Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, (s2 i _).2 (by
      have := U.eval2_intPolyEval_map (g : K →+* K) (p := p i) (u := x) (a := u i)
      rwa [hLeMul3, map_zero, show (fun i => (g : K →+* K) (x i)) = x from _root_.funext fun i => g.commutes ⟨_, var_mem_adjoin x i⟩] at this)⟩,
      by simp⟩) hq
  have d := (indexWeight_le_orbit_card hx (a := ν ^ scaledRootBound X * b) (R := R.image (ν ^ scaledRootBound X * ·)) fun g => Finset.mem_image.2 ⟨_, r2 g b hCapacityBound, by simp⟩).trans
    (Finset.card_image_le.trans (r1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_image_le.trans
      (Finset.card_biUnion_le_card_mul _ _ X fun i _ => s1 i)) _))))
  rw [Finset.card_univ] at d
  obtain ⟨P, p1, p2⟩ := (block_statements_of_torsion_inputs hx (boundedAlgebraic_mono z (Nat.le_add_right _ _)) (d.trans (Nat.le_add_left _ _))).mono (tower_bound_of_le hX)
  have := SpecializationSeparation.val_eval2_eq_zero φ (var_mem_rational_hull x) (rational_hull_of_integral z.1) p2
  rw [_root_.funext hφ, val_mul52 φ (pow_mem (natCast_mem _ _) _) hTagBound, valuation_pow2 φ (natCast_mem _ _), val_natCast2, hCardBound] at this
  exact ⟨P, p1, this⟩
section
variable (hX : GrowthBounds.ScaleAtLeast65536 X)
include hX
theorem Condition.translateWitt [Fintype τ] {w : τ → L} (h : Condition w a X) (c : Fintype.card τ ≤ X) (hw : ∀ i, Condition T (w i) X) : Condition T a (E 1 X) := by
  simpa using bounded_algebraic_relation σ τ L T w a X 1 hX c one_pos (by have := nine_le_of_large hX; omega) (by simpa using hw) h
theorem eq_zero_of_zsmul_eq_zero (h : Condition T a X) (h' : Condition T b X) {f : MvPolynomial Bool ℤ} (p : Height3.productCoeff f X) : Condition T (aeval (cond · a b) f) (E 1 X) :=
  (integral_of_bounded_poly hX p).translateWitt hX (by have := nine_le_of_large hX; rw [Fintype.card_bool]; omega) (Bool.forall_bool.2 ⟨h', h⟩)
theorem Condition.mul (h : Condition T a X) (h' : Condition T b X) : Condition T (a * b) (E 1 X) := by
  simpa using eq_zero_of_zsmul_eq_zero hX h h' (permutation_expansion_mono (boundedPoly_mul (poly_bound_X true) (poly_bound_X false)) (by have := nine_le_of_large hX; omega))
theorem Condition.sub2 (h : Condition T a X) (h' : Condition T b X) : Condition T (a - b) (E 1 X) := by
  simpa using eq_zero_of_zsmul_eq_zero hX h h' (permutation_expansion_mono (coeffBound_sub (poly_bound_X true) (poly_bound_X false)) (by have := nine_le_of_large hX; omega))
theorem Condition.ratio_scalar_descends (h : Condition T a X) (h' : Condition T b X) (c d : ℤ) (u : c.natAbs ≤ X) (v : d.natAbs ≤ X) : Condition T (c * a - d * b) (E 1 (E 1 X)) := by
  simpa using eq_zero_of_zsmul_eq_zero (hX.E 1) (h.up 1) (h'.up 1) (permutation_expansion_mono (coeffBound_sub (boundedPoly_mul (polynomial_bound_of_small_coeffs u) (poly_bound_X true)) (boundedPoly_mul (polynomial_bound_of_small_coeffs v) (poly_bound_X false))) (tower_bound_of_le hX))
theorem exists_common_denominator8 (s : Finset L) (c : s.card ≤ X) (h : ∀ a ∈ s, Condition T a X) :
    ∃ F, F ≠ 0 ∧ Height3.productCoeff F (E 1 X) ∧ ∀ a ∈ s, Condition T (intPolyEval T F / a) (E 1 (E 1 X)) := by
  classical
  choose! F hFirstFamily pairedRowProduct BinaryField using fun a (m : a ∈ s) => show ∃ F, F ≠ 0 ∧ Height3.productCoeff F X ∧ Condition T (intPolyEval T F / a) (E 1 X) by
    obtain rfl | a0 := eq_or_ne a 0
    · exact ⟨1, one_ne_zero, one_polynomial_bound, by rw [div_zero]; exact integral_zero2 (hX.E 1)⟩
    obtain ⟨p, u, e⟩ := h a m
    have := invertibleOfNonzero a0
    have v : ∀ k, Height3.productCoeff (p.reverse.coeff k) X := fun k => by rw [Polynomial.coeff_reverse]; exact u.2.2 _
    exact ⟨_, Polynomial.leadingCoeff_ne_zero.2 (Polynomial.reverse_eq_zero.not.2 u.1.ne_zero), v _, by
      rw [div_eq_mul_inv, ← invOf_eq_inv]
      exact lead hX ((Polynomial.reverse_natDegree_le p).trans u.2.1) v ((Polynomial.eval₂_reverse_eq_zero_iff _ a p).2 e)⟩
  refine ⟨∏ a ∈ s, F a, Finset.prod_ne_zero_iff.2 hFirstFamily, permutation_expansion_mono (boundedPoly_prod s pairedRowProduct) (tower_bound_of_le hX), fun a m => ?_⟩
  have := (Finset.card_erase_le (a := a)).trans c
  rw [← Finset.mul_prod_erase s F m, map_mul, mul_div_right_comm]
  exact (BinaryField a m).mul (hX.E 1) (integral_of_bounded_poly (hX.E 1) (permutation_expansion_mono (boundedPoly_prod _ fun b n => pairedRowProduct b (Finset.mem_of_mem_erase n)) (tower_bound_of_le hX)))
theorem exists_common_annihilator_family {ι : Type} [Fintype ι] {a : ι → L} (c : Fintype.card ι ≤ X) (h : ∀ i, Condition T (a i) X) :
    ∃ p, IsBoundedMonic p (E 1 X) ∧ ∀ i, p.eval₂ (intPolyEval T) (a i) = 0 := by
  classical
  obtain ⟨p, u, e⟩ := exists_common_annihilator (Finset.univ.image a) (Finset.forall_mem_image.2 fun i _ => h i)
  have := (Finset.card_image_le (s := Finset.univ) (f := a)).trans c
  exact ⟨p, small_mono31 u (tower_bound_of_le hX), fun i => e _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩
end
theorem norm2 : GaloisEquivThetaRatios := fun _ _ _ _ _ _ _ _ hX => ⟨fun _ _ => lead hX, fun s c h =>
  ⟨(exists_common_annihilator s h).imp fun _ u => ⟨small_mono31 u.1 (tower_bound_of_le hX), u.2⟩, exists_common_denominator8 hX s c h⟩⟩

end PureShimuraBounds2.EffectiveResidueSeparation
