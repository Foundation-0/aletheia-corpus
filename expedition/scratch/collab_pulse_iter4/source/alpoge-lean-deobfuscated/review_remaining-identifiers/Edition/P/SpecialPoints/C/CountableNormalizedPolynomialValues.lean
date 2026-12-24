/- Reading edition
Encodes normalized polynomial families by coefficient arrays and proves countability of
their possible values at a fixed point under algebraic ratio constraints.
-/

import P.SpecialPoints.B.BoundedInvariantAndVanishingStatements
import P.SpecialPoints.A.AlgebraicDescentThroughValuations
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules
import P.SpecialPoints.A.AckermannIterateAndEquivalence
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.M.PolynomialValueDescent
open MvPolynomial Finset PureShimuraBounds2.K PureShimura2 PureShimura2.MatrixGroup

variable {κ ι μ : Type} [Fintype κ] [Fintype ι] [Fintype μ] {R : ℕ}
def E (e : μ → κ →₀ ℕ) (v : μ → ℂ) (w : κ → ℂ) : ℂ := ∑ m, v m * ∏ i, w i ^ e m i
theorem eval_sum_monomials_eq (e : μ → κ →₀ ℕ) (v : μ → ℂ) (w : κ → ℂ) : eval w (∑ m, monomial (e m) (v m)) = E e v w := by
  simp only [E, map_sum, eval_monomial, Finsupp.prod_pow]
variable {Y : (κ → ℂ) → Prop} {P : ι → ι → MvPolynomial (FiniteCoords.ι ℂ ((κ → ℂ) × ℂ)) ℂ}
variable (Y P) in
def UniformResiduesBelowDepth (e : μ → κ →₀ ℕ) (y : κ → ℂ) (l : ι) (v : ι → μ → ℂ) : Prop := (∀ w, Y w → (∃ i, ¬E e (v i) w = 0) ∧
  ∀ i (s : ℂ), s * E e (v l) w = E e (v i) w → E e (v l) w = 0 ∨ ev (w, s) (P i l) = 0) ∧ E e (v l) y = 1
section
variable (adjugateTracePairing : complexEquivalenceExtension) (b : ScaleAtLeast65536 R) (n : Fintype.card κ ≤ R) (d : coeffBound2 R Y) (p : ∀ i l, productCoeff R (P i l))
include adjugateTracePairing b n d p
theorem dist2 : coeffBound2 (A 9 R) fun a : Unit × (κ → ℂ) => Y a.2 ∧ ∀ i l, ∃ t : ℂ, ¬ev (a.2, t) (P i l) = 0 := by
  have := equivalenceExtension.hcLe3 adjugateTracePairing b
  have : levelPowerOperator (hcLe3 b) (Fintype.card κ) 0 := ⟨n⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) d).comp
  have := fun i l => (Place2.of_dist_le2 (K := ℂ) (s := hcLe3 b) (f := fun a : (κ → ℂ) × ℂ => ev a (P i l)) fun _ => ⟨_, p i l, fun _ => rfl⟩).comp
  exact predicate_bound_at_level (hcLe3 b) 9
theorem two_pow_d_le_D (n' : Fintype.card ι ≤ R) (n'' : Fintype.card μ ≤ A 1 R) {e : μ → κ →₀ ℕ} (he : ∀ m i, e m i ≤ R) {y : κ → ℂ} (hy : hasBoundedCoords ℂ (A 12 R) y)
    (l i : ι) : coeffBound2 (A 40 R) fun a : (κ → ℂ) × ℂ => ∃ v, UniformResiduesBelowDepth Y P e y l v ∧ a.2 = E e (v i) a.1 := by
  have := equivalenceExtension.hcLe3 adjugateTracePairing b
  have : levelPowerOperator (hcLe3 b) (Fintype.card κ) 0 := ⟨n⟩
  have : levelPowerOperator (hcLe3 b) (Fintype.card ι) 0 := ⟨n'⟩
  have : levelPowerOperator (hcLe3 b) (Fintype.card μ) 1 := ⟨n''⟩
  have : ∀ m i, levelPowerOperator (hcLe3 b) (e m i) 0 := fun m i => ⟨he m i⟩
  have : smallCols ℂ (hcLe3 b) y 12 := ⟨hy⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) d).comp
  have := fun i l => (Place2.of_dist_le2 (K := ℂ) (s := hcLe3 b) (f := fun a : (κ → ℂ) × ℂ => ev a (P i l)) fun _ => ⟨_, p i l, fun _ => rfl⟩).comp
  have := Place2.comp₂ (g := E e) (inferInstance : Place2 ℂ (hcLe3 b) (fun a : (μ → ℂ) × (κ → ℂ) => ∑ m, a.1 m * ∏ i, a.2 i ^ e m i) _)
  unfold UniformResiduesBelowDepth
  exact predicate_bound_at_level (hcLe3 b) 40
end
theorem mem_algebraic_closure_of_bound {z : ℂ} (h : flagWeightsSatisfy R z) : z ∈ Q := mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective
  (h.imp fun _ h => ⟨h.1, h.2.2.2⟩))
theorem lift {P : MvPolynomial (FiniteCoords.ι ℂ ((κ → ℂ) × ℂ)) ℂ} (h : productCoeff R P) :
    ∃ P₀ : MvPolynomial ((κ × Unit) ⊕ Unit) Q, ∀ w t, ev (w, t) P = aeval (point2 w t) P₀ :=
  (ignoreExtra (κ := (κ × Unit) ⊕ Unit) (P := P) fun m => mem_algebraic_closure_of_bound (h.2 m)).imp fun _ e w t => .trans (congrArg (eval · P) (funext fun i => by
    cases i <;> rfl)) (e (point2 w t))
theorem eval2 {ξ y w : κ → ℂ} {χ : Finset (κ →₀ ℕ)} {e : μ → κ →₀ ℕ} {l : ι} (p : ∀ i l, productCoeff R (P i l))
    (hRangeIff2 : ∀ w, Y w ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧ ∀ P : MvPolynomial κ Q, aeval ξ P = 0 → aeval w P = 0)
    (a : Y y) (ay : ∀ i, y i ∈ Q) (h : ∀ i, ∃ t : ℂ, ¬ev (y, t) (P i l) = 0) (c : Y w) (i : ι) :
    {t | ∃ v, UniformResiduesBelowDepth Y P e y l v ∧ t = E e (v i) w}.Countable := by
  obtain ⟨k, hKSpec, hKAddTwo, hLowerBound⟩ := exists_intermediateField_countable_valuation_inter w
  choose P₀ hP using fun i => lift (p i l)
  choose t ht using h
  have D : ∀ x i, eval x (aeval (Sum.elim (X ·.1) fun _ => C (t i)) (map (algebraMap Q ℂ) (P₀ i))) = aeval (point2 x (t i)) (P₀ i) := fun x i =>
    (comp_aeval_apply _ (aeval x) _).trans ((aeval_map_algebraMap ℂ _ _).trans (congrArg (aeval · _) (funext fun i => by cases i <;> simp [point2])))
  refine hLowerBound.mono ?_
  rintro s ⟨v, ⟨u, u1⟩, hs⟩ V hVSpec
  rw [hs, ← eval_sum_monomials_eq]
  refine eval_mem_valuation_of_ratio_descent hRangeIff2 (v := fun i => ∑ m, monomial (e m) (v i m)) (P := ∏ i, aeval (Sum.elim (X ·.1) fun _ => C (t i)) (map (algebraMap Q ℂ) (P₀ i)))
    (l := l) (fun w a => by simpa only [eval_sum_monomials_eq] using (u w a).1) (fun x a b z i => ?_) a ay ((eval_sum_monomials_eq ..).trans u1) (by
      rw [map_prod]; exact prod_ne_zero_iff.2 fun i _ => by rw [D, ← hP]; exact ht i) c hKSpec hKAddTwo V hVSpec i
  rw [map_mul, map_prod, eval_sum_monomials_eq] at z
  rw [eval_sum_monomials_eq, eval_sum_monomials_eq]
  exact mem_of_aeval_zero_ne_zero b ((hP i _ _).symm.trans (((u x a).2 i _ (div_mul_cancel₀ _ (right_ne_zero_of_mul z))).resolve_left (right_ne_zero_of_mul z)))
    (D x i ▸ prod_ne_zero_iff.1 (left_ne_zero_of_mul z) i (mem_univ i))

theorem assemble_polynomial_value_bounds (adjugateTracePairing : complexEquivalenceExtension) (hComplexFibers : complexFiberWitnesses) (mem_roots_map_of_eval_eq_zero : coordinateHeightTransfer) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (en : BoundedIntegralProps F) : BoundedCommonDenominator (hxPolar F) := fun T m R m0 ι _ u ξ j hJSpec n' hXiMem4 hu nz => by
  classical
  have up : ∀ {R'}, R ≤ R' → FrobeniusNorm m R' := fun l => ⟨m0.1.trans l, m0.2.1.trans l, m0.2.2.1.trans l, m0.2.2.2.1.trans l, m0.2.2.2.2.1.trans l,
    P.predicate_bound_mono m0.2.2.2.2.2 l⟩
  obtain ⟨b, n, -, -, -, d⟩ := m0
  have hUniformBound := fun k => b.trans (AlgebraicHeight.le_ack_iterate2 k R)
  have c1 : ∀ k, lexKey ℂ (m.κ → ℂ) ≤ A k R := fun k => (Fintype.card_congr (Equiv.prodPUnit _)).trans_le (n.trans (AlgebraicHeight.le_ack_iterate2 k R))
  have hEvalAeval : ∀ x (P : MvPolynomial m.κ AlgNumbers), T.ev x (aeval m.z P) = aeval (hCrossIntegral m x) P := fun x => comp_aeval_apply _ _
  have hRangeIff2 : ∀ w, w ∈ Set.range (hCrossIntegral m) ↔ (∃ c ∈ m.χ, ∀ i ∈ c.support, w i ≠ 0) ∧
      ∀ P : MvPolynomial m.κ Q, aeval (hCrossIntegral m ξ) P = 0 → aeval w P = 0 := fun w =>
    ((exists_congr fun _ => eq_comm).trans (m.periodPoints2 w)).trans (and_congr_right' (forall_congr' fun P => by rw [← hEvalAeval, map_eq_zero_iff _ hXiMem4]))
  choose P p1 p2 hStep16 using fun i l => (hu i).2.2 l ()
  choose U hU using fun i => (Algebra.adjoin_range_eq_range_aeval AlgNumbers m.z).le ((m.full _).1 (hu i).1)
  replace hU : ∀ x i, T.ev x (u i) = aeval (hCrossIntegral m x) (U i) := fun x i => (congrArg _ (hU i).symm).trans (hEvalAeval x _)
  obtain ⟨_, ⟨⟨x₀, rfl⟩, y2⟩, hWitnessSpec⟩ := (hComplexFibers Unit (m.κ → ℂ) _ (hUniformBound 9) (Nat.zero_le _) (c1 9) _ (dist2 adjugateTracePairing b n d p1) () () _ ⟨⟨ξ, rfl⟩, hStep16⟩).1
  rw [AlgebraicHeight.A_comp_eq_add] at hWitnessSpec
  have hCoordResult := mem_roots_map_of_eval_eq_zero.1 Unit (m.κ → ℂ) _ (hUniformBound _) (Nat.zero_le _) (c1 _) () _ (fun i => Empty.elim i) hWitnessSpec
  rw [AlgebraicHeight.A_comp_eq_add] at hCoordResult
  have hCoordsMemQ : ∀ i, hCrossIntegral m x₀ i ∈ Q := fun i => mem_algebraic_closure_of_bound (hCoordResult (i, ()))
  obtain ⟨l, hEvalNeZero⟩ := nz x₀
  obtain ⟨c, hc⟩ : ∃ c : AlgNumbers, (c : ℂ) * T.ev x₀ (u l) = 1 := ⟨⟨_, inv_mem (by
    rw [hU]; exact (aeval_algebraMap_apply ℂ (fun i => (⟨_, hCoordsMemQ i⟩ : Q)) (U l)).symm ▸ Subtype.property _)⟩, inv_mul_cancel₀ hEvalNeZero⟩
  have c0 := left_ne_zero_of_mul_eq_one hc
  have hScaledEval : ∀ x i, E Subtype.val (fun a : finsuppAntidiag univ j => c * (map (algebraMap AlgNumbers ℂ) (U i)).coeff a) (hCrossIntegral m x) = c * T.ev x (u i) := fun x i => by
    rw [hom (P := map (algebraMap AlgNumbers ℂ) (U i)) (w := hCrossIntegral m x) (c := T.ev x (u i)) (j := j) fun s s0 => by
      rw [eval_map, ← aeval_def, show (fun i => s * hCrossIntegral m x i) = hCrossIntegral m (Units.mk0 s s0 • x) from
        funext fun i => ((m.hOneLeZ2 i _ x).trans (congrArg (· * _) (pow_one s))).symm, ← hU]
      exact (hu i).2.1 _ x, mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have un : UniformResiduesBelowDepth (· ∈ Set.range (hCrossIntegral m)) P Subtype.val (hCrossIntegral m x₀) l
      fun i (a : finsuppAntidiag univ j) => c * (map (algebraMap AlgNumbers ℂ) (U i)).coeff a := by
    refine ⟨?_, (hScaledEval _ _).trans hc⟩
    rintro _ ⟨x, rfl⟩
    simp only [hScaledEval]
    refine ⟨(nz x).imp fun _ => mul_ne_zero c0, fun i s e => or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨P₀, hP⟩ := lift (p1 i l)
    obtain ⟨N, H, h⟩ := spec m.z (u i) (u l) P₀
    have z' := right_ne_zero_of_mul z
    have := h _ z'
    rw [(map_eq_zero_iff _ hXiMem4).1 ((h _ ((map_ne_zero_iff _ hXiMem4).2 fun e => z' (by rw [e, map_zero]))).trans
      (mul_eq_zero_of_right _ ((hP _ _).symm.trans (p2 i l)))), map_zero] at this
    rw [hP, eq_div_of_mul_eq z e, mul_div_mul_left _ _ c0]
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ z')
  refine ⟨c, fun e => c0 (congrArg Subtype.val e), fun i => ?_⟩
  have r := ((hComplexFibers (m.κ → ℂ) ℂ _ (hUniformBound 40) (c1 40) (K.P.eq_zero_of_zsmul_eq_zero (hUniformBound 40) (k := 1)) _ (two_pow_d_le_D adjugateTracePairing b n d p1 n' ((box j).2.trans ((AlgebraicHeight.twice_pow_le (by omega) (by omega)).trans
    (AlgebraicHeight.iterate_le_A_one_of_large (k := 1) b))) (fun a i => ((box j).1 a i).trans hJSpec) hCoordResult l i) () _ _ ⟨_, un, (hScaledEval ξ i).symm⟩).2
      (eval2 p1 hRangeIff2 ⟨x₀, rfl⟩ hCoordsMemQ (y2 · l) ⟨ξ, rfl⟩ i)).1
  rw [AlgebraicHeight.A_comp_eq_add] at r
  have f : ∀ x, x ≤ F x := fun x => (AlgebraicHeight.le_ack_iterate2 9 x).trans (g.le x)
  have l1 := (AlgebraicHeight.le_ack_iterate2 (2 + 40) R).trans (f _)
  obtain ⟨S, s1, s2⟩ := ((en T m _ (up l1) (c • u i)).2 ((en T m _ (up (AlgebraicHeight.le_ack_iterate2 _ R)) _).1 ξ hXiMem4 (by rw [map_smul]; exact r))).2.2.1 j (hJSpec.trans l1)
    (fun s x => by
      show T.ev _ _ = _ * T.ev _ _
      rw [map_smul, map_smul, mul_smul_comm]; exact congrArg _ ((hu i).2.1 s x)) fun γ a => by rw [map_smul, (hu i).1 γ a]
  refine ⟨S, AlgebraicHeight.permutation_expansion_mono s1 (((g.mono.iterate 2 (aLeM g (n := 5) (by omega) R)).trans_eq (Function.iterate_add_apply F 2 5 R).symm).trans
    (Function.monotone_iterate_of_id_le f (by omega : 2 + 5 ≤ 99) R)), s2⟩
end PureShimuraBounds2.M.PolynomialValueDescent
