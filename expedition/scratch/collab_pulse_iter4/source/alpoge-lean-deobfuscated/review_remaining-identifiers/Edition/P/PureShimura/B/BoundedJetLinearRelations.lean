/- Reading edition
Defines bounded integral automorphic functions, proves their closure under products,
powers, and determinants, and finds bounded linear relations among jets of coordinate
functions using nonvanishing Wronskians.
-/

import P.PureShimura.B.BoundedDerivativeRelations
import P.PureShimura.A.AutomorphicFormsAndChartDerivations
import P.PureShimura.H.HomogeneousVanishingOnRationalGrid

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.RationalPeriodMap
open Matrix MvPolynomial PureShimura2.ModelValuationsAndHeights.K
open W (IsBoundedAlgebraic CoordinateRankEmbedding HolomorphicGrowth domainComplexDimension directionalDeriv directionalJetDet)
open PureShimura2.GeometricPointStabilizers.bigN (eval_smul_homogeneous7)
variable {D : Datum2} {M w d d' : ℕ} {S : Set (Vec2 D.n ℝ)} {t f g : Vec2 D.n ℝ → ℂ} {B B' V : ℝ}

variable (M w d S t f B) in
def BoundedWeightedSection : Prop := D.IsAutomorphicForm M (w * d) f ∧ ∀ y ∈ S, IsBoundedAlgebraic B (t y ^ d * f y)
theorem BoundedWeightedSection.mono (h : BoundedWeightedSection M w d S t f B) (l : B ≤ B') : BoundedWeightedSection M w d S t f B' := ⟨h.1, fun y m => W.CramerKernelSpan.mono (h.2 y m) l⟩
theorem BoundedWeightedSection.neg2 (h : BoundedWeightedSection M w d S t f B) : BoundedWeightedSection M w d S t (fun y => (-1) ^ 1 * f y) B :=
  ⟨homogeneous_const_mul _ h.1, fun y m => by rw [mul_left_comm]; exact W.CramerKernelSpan.signOf (h.2 y m) 1⟩
theorem BoundedWeightedSection.abelianProd {ι : Type} [Fintype ι] {F : ι → Vec2 D.n ℝ → ℂ} {a : ι → ℕ} (h : ∀ i, BoundedWeightedSection M w (a i) S t (F i) B) :
    BoundedWeightedSection M w (∑ i, a i) S t (fun y => ∏ i, F i y) (Fintype.card ι * B) :=
  ⟨by rw [Finset.mul_sum]; exact homogeneous_prod2 _ fun i _ => (h i).1, fun y m => by
    have := W.CramerKernelSpan.abelianProd Finset.univ _ (fun _ => B) fun i _ => (h i).2 y m
    rwa [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this⟩
theorem BoundedWeightedSection.pow (h : BoundedWeightedSection M w d S t f B) (n : ℕ) : BoundedWeightedSection M w (n * d) S t (fun y => f y ^ n) (n * B) :=
  ⟨by rw [mul_left_comm]; exact homogeneous_pow3 h.1 n, fun y m => by rw [pow_mul', ← mul_pow]; exact W.CramerKernelSpan.pow (h.2 y m) n⟩
theorem BoundedWeightedSection.det {n : ℕ} {F : Fin n → Fin n → Vec2 D.n ℝ → ℂ} (h : ∀ i j, BoundedWeightedSection M w d S t (F i j) B) :
    BoundedWeightedSection M w (n * d) S t (fun y => (of fun i j => F i j y).det) (n * (B + n)) := by
  refine ⟨?_, fun y m => ?_⟩
  · simp only [det_apply', of_apply]
    refine homogeneous_sum2 _ fun σ _ => homogeneous_const_mul _ ?_
    have := homogeneous_prod2 Finset.univ fun i _ => (h (σ i) i).1
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_left_comm] at this
  · have := W.CramerKernelSpan.det (t y ^ d • of fun i j => F i j y) fun i j => (h i j).2 y m
    rwa [det_smul, Fintype.card_fin, ← pow_mul'] at this
variable {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ} {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ}
variable (β f) in
def jets (y : Vec2 D.n ℝ) : Fin (domainComplexDimension D + 1) → ℂ := Fin.cons (f y) fun i => directionalDeriv D (β i) f y
variable (c : complementDigitSum D β cd) {r Δ Q Z n : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} (E : CoordinateRankEmbedding D M w z Δ) (isFormula_set_eq : HolomorphicGrowth D M Q S)
  (ht : ∀ y ∈ S, t y ≠ 0 ∧ ∀ i, IsBoundedAlgebraic V (t y * z y i)) {Δ' : ℕ} (hΔ : Δ * M ^ D.n ^ 2 * w ^ domainComplexDimension D ≤ Δ')
  (hDataZ : (domainComplexDimension D + 1) * (Δ' * (domainComplexDimension D + 1) ^ domainComplexDimension D * 1) ≤ Z) (hQ : w * Z ≤ Q) (hZLeV : Z ≤ V) (en : domainComplexDimension D ≤ n)
  {I : Fin (domainComplexDimension D + 1) → Fin r} (hI : directionalJetDet D β (fun x => z x ∘ I) D.y₀ ≠ 0)
include c E isFormula_set_eq ht hΔ hDataZ hQ hZLeV en hI
omit hI in
theorem exists_bounded_jet_relation {v : Vec2 D.n ℝ → Option (Fin (domainComplexDimension D + 1)) → ℂ} (hBounded17 : ∀ o, D.IsAutomorphicForm M (w * 1) (v · o)) (hWitness : ∀ y ∈ S, ∀ o, IsBoundedAlgebraic V (t y * v y o))
    (hI : directionalJetDet D β (fun x i => v x (some i)) D.y₀ ≠ 0) (hw : D.IsHolomorphicAtIdentity (directionalJetDet D β fun x i => v x (some i))) : ∃ d ≤ Z,
    ∃ p : Option (Fin (domainComplexDimension D + 1)) → Vec2 D.n ℝ → ℂ, (∀ o, BoundedWeightedSection M w d S t (p o) (b1 (n + 2) V)) ∧ (∃ y ∈ D.X, p none y ≠ 0) ∧
      ∀ y ∈ D.X, p none y • jets (v · none) β y = ∑ i, ((-1) ^ 1 * p (some i) y) • jets (v · (some i)) β y := by
  classical
  obtain ⟨-, M0, -, hPosAux, -⟩ := E.pos
  have m0 := EntrywiseAnalyticAt.P.base_point_mem_domain (D := D)
  have scaleChain := c.scaleChain E M0 hPosAux (wt := 1) (u := v) hBounded17 isFormula_set_eq hQ (B := V) (fun y m => ⟨t y, (ht y m).1, fun o => by
    rw [Pi.one_apply, pow_one]; exact hWitness y m o⟩) hΔ
  have e1 : (fun o : Option (Fin (domainComplexDimension D + 1)) => o.elim 1 fun _ => 1) = (1 : Option (Fin (domainComplexDimension D + 1)) → ℕ) := _root_.funext fun o => by cases o <;> rfl
  obtain ⟨F₀, a1, a2, -, a3⟩ := W.Closure4.count2 scaleChain.deg 1 X fun o => by rw [congrFun e1 o]; exact isWeightedHomogeneous_X ℂ 1 o
  rw [e1] at a2
  rw [aeval_X_left_apply] at a3
  have ex : ∃ δ, δ ≤ Z ∧ ∃ F : MvPolynomial (Option (Fin (domainComplexDimension D + 1))) ℂ, F ≠ 0 ∧ F.IsHomogeneous δ ∧
      ∀ y ∈ D.X, eval (v y) F = 0 := ⟨_, hDataZ, F₀, a1, a2, fun y hy => Polynomial.C_eq_zero.1
        ((mul_eq_zero.1 ((W.Closure4.aeval_homogeneous D.X 1 v a2 ⟨y, hy⟩).symm.trans (congrFun a3 ⟨y, hy⟩))).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero))⟩
  obtain ⟨hDeltaLe20, F, hFCondition, hFDegree, hFProperty⟩ := Nat.find_spec ex
  have hDegreeMinimal := fun δ => Nat.find_min ex (m := δ)
  generalize Nat.find ex = δ at hDeltaLe20 hFDegree hDegreeMinimal
  obtain ⟨G, hGNonzero, g1, g2⟩ := exists_bounded_derivative_relation (S := S) (x := fun y => t y • v y) (s := n + 2)
    hWitness hFCondition hFDegree (fun y m => by rw [eval_smul_homogeneous7 hFDegree, hFProperty y (isFormula_set_eq.1 m), mul_zero]) ((Nat.cast_le.2 hDeltaLe20).trans hZLeV)
    (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  have hEvalGAux := isFormula_set_eq.2 _ ((Nat.mul_le_mul_left w hDeltaLe20).trans hQ) _ (homogeneous_eval_weighted (wt := 1) (u := v) hBounded17 g1) fun y m =>
    (mul_eq_zero.1 ((eval_smul_homogeneous7 g1 (t y) (v y)).symm.trans (g2 y m).1)).resolve_left (pow_ne_zero _ (ht y m).1)
  have hPderivAux := fun o => homogeneous_eval_weighted (wt := 1) (u := v) hBounded17 (g1.pderiv (i := o))
  have hEulerIdentity := g1.sum_X_mul_pderiv
  have k : ∀ y ∈ D.X, eval (v y) (pderiv none G) • jets (v · none) β y =
      ∑ i, ((-1) ^ 1 * eval (v y) (pderiv (some i) G)) • jets (v · (some i)) β y := fun y hy => by
    simp only [pow_one, neg_one_mul, neg_smul, Finset.sum_neg_distrib, eq_neg_iff_add_eq_zero]
    refine (Fintype.sum_option fun o => eval (v y) (pderiv o G) • jets (v · o) β y).symm.trans
      (_root_.funext fun a => (Finset.sum_apply _ _ _).trans (Fin.cases ?_ (fun a => ?_) a))
    · have := congrArg (eval (v y)) hEulerIdentity
      rw [map_nsmul, hEvalGAux y hy, smul_zero, map_sum] at this
      exact (Finset.sum_congr rfl fun o _ => by rw [map_mul, eval_X]; exact mul_comm _ _).trans this
    · exact (c.derivation_eval_poly (u := v) (fun o => (hBounded17 o).1.1) G hy a).symm.trans ((c.derivation_congr (f := fun x => eval (v x) G) (g := fun _ => 0) hEvalGAux hy a).trans
        (deriv_const (0 : ℂ) (0 : ℂ)))
  refine ⟨δ - 1, tsub_le_self.trans hDeltaLe20, fun o y => eval (v y) (pderiv o G), fun o => ⟨hPderivAux o, fun y m => by
    rw [← eval_smul_homogeneous7 g1.pderiv]; exact (g2 y m).2 o⟩, by_contra fun z0 => ?_, k⟩
  have d0 : δ ≠ 0 := by
    rintro rfl
    obtain ⟨a, rfl⟩ : ∃ a, G = C a := ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 g1)⟩
    exact hGNonzero (by rw [(eval_C a).symm.trans (hEvalGAux _ m0), map_zero])
  have hEvalPderivNoneZero : ∀ y ∈ D.X, eval (v y) (pderiv none G) = 0 := fun y hy => by_contra fun n => z0 ⟨y, hy, n⟩
  refine hGNonzero ((smul_eq_zero.1 (hEulerIdentity.symm.trans (Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (by_contra fun n =>
    hDegreeMinimal (δ - 1) (by omega) ⟨tsub_le_self.trans hDeltaLe20, _, n, g1.pderiv, ?_⟩)))).resolve_left d0)
  obtain _ | i := o
  · exact hEvalPderivNoneZero
  refine (c.eq_zero_of_eventually_zero_convex (hPderivAux _).1.1 hw fun y hy => mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => ?_)).resolve_right fun q => hI (q _ m0)
  have := k y hy
  rw [hEvalPderivNoneZero y hy, zero_smul] at this
  exact (mul_eq_zero.1 (congrFun (eq_zero_of_vecMul_eq_zero (M := of fun i => jets (v · (some i)) β y)
    (v := fun i => (-1) ^ 1 * eval (v y) (pderiv (some i) G)) n ((vecMul_eq_sum _ _).trans this.symm)) i)).resolve_left (by simp)

theorem row (hw : D.IsHolomorphicAtIdentity (directionalJetDet D β fun x => z x ∘ I)) (j : Fin r) : ∃ d ≤ Z, ∃ p : Option (Fin (domainComplexDimension D + 1)) → Vec2 D.n ℝ → ℂ, (∀ o, BoundedWeightedSection M w d S t (p o) (b1 (n + 2) V)) ∧
    (∃ y ∈ D.X, p none y ≠ 0) ∧ ∀ y ∈ D.X, p none y • jets (z · j) β y = ∑ i, ((-1) ^ 1 * p (some i) y) • jets (z · (I i)) β y :=
  exists_bounded_jet_relation c E isFormula_set_eq ht hΔ hDataZ hQ hZLeV en (v := fun y o => z y (o.elim j I)) (fun o => by rw [mul_one]; exact E.coordForm _) (fun y m _ => (ht y m).2 _) hI hw

theorem exists_proportional_bounded_weighted_sections (rZ : r ≤ Z) (eZ : domainComplexDimension D + 1 ≤ Z) (hw : ∀ J, D.IsHolomorphicAtIdentity (directionalJetDet D β fun x => z x ∘ J)) : ∃ d ≤ Z * (Z * Z),
    ∃ G : (Fin (domainComplexDimension D + 1) → Fin r) → Vec2 D.n ℝ → ℂ, (∀ J, BoundedWeightedSection M w d S t (G J) (V * (V * b1 (n + 2) V + V))) ∧ (∃ y ∈ D.X, G I y ≠ 0) ∧
      ∀ J J', ∀ y ∈ D.X, G J y * directionalJetDet D β (fun x => z x ∘ J') y = G J' y * directionalJetDet D β (fun x => z x ∘ J) y := by
  classical
  choose d hDeltaLe20 p p1 p2 hStep16 using row c E isFormula_set_eq ht hΔ hDataZ hQ hZLeV en hI (hw I)
  have hVNonneg : 0 ≤ V := Z.cast_nonneg.trans hZLeV
  have hScaleNonneg : 0 ≤ b1 (n + 2) V := by unfold b1; positivity
  have hSuccCastLeV : ((domainComplexDimension D + 1 : ℕ) : ℝ) ≤ V := (Nat.cast_le.2 eZ).trans hZLeV
  obtain ⟨A, a1, a2⟩ : ∃ A : Fin r → Fin (domainComplexDimension D + 1) → Vec2 D.n ℝ → ℂ, (∀ j i, BoundedWeightedSection M w (∑ j, d j) S t (A j i) (V * b1 (n + 2) V)) ∧
      ∀ y ∈ D.X, ∀ j, (∏ j, p j none y) • jets (z · j) β y = ∑ i, A j i y • jets (z · (I i)) β y := by
    refine ⟨fun j i y => ∏ l, (if l = j then fun y => (-1) ^ 1 * p l (some i) y else p l none) y, fun j i => (BoundedWeightedSection.abelianProd fun l => by
      split_ifs; exacts [(p1 l _).neg2, p1 l _]).mono (mul_le_mul_of_nonneg_right (by
        rw [Fintype.card_fin]; exact (Nat.cast_le.2 rZ).trans hZLeV) hScaleNonneg), fun y hy j => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul, hStep16 j y hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), if_pos rfl, smul_smul]
    exact congrArg (fun u => (u * _) • _) (Finset.prod_congr rfl fun l h => by rw [if_neg (Finset.ne_of_mem_erase h)])
  have hMinorDet := fun J : Fin (domainComplexDimension D + 1) → Fin r => BoundedWeightedSection.det fun a i => a1 (J a) i
  have k : ∀ J : Fin (domainComplexDimension D + 1) → Fin r, ∀ y ∈ D.X, (∏ j, p j none y) ^ (domainComplexDimension D + 1) * directionalJetDet D β (fun x => z x ∘ J) y =
      (of fun a i => A (J a) i y).det * directionalJetDet D β (fun x => z x ∘ I) y := fun J y hy => by
    have : (∏ j, p j none y) • (of fun a => jets (z · (J a)) β y) = (of fun a i => A (J a) i y) * of fun i => jets (z · (I i)) β y :=
      Matrix.ext fun a b => (congrFun (a2 y hy (J a)) b).trans (Finset.sum_apply _ _ _)
    have := congrArg det this
    rwa [det_smul, det_mul, Fintype.card_fin] at this
  refine ⟨_, Nat.mul_le_mul eZ ((Finset.sum_le_card_nsmul _ _ Z fun j _ => hDeltaLe20 j).trans (by
    rw [Finset.card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right Z rZ)), _, fun J => (hMinorDet J).mono (by gcongr), ?_,
      fun J J' y hy => sub_eq_zero.1 ((c.eq_zero_of_eventually_zero_convex (f := fun y => (of fun a i => A (J a) i y).det * directionalJetDet D β (fun x => z x ∘ J') y -
        (of fun a i => A (J' a) i y).det * directionalJetDet D β (fun x => z x ∘ J) y) ((holomorphicAtIdentitySubalgebra D).sub_mem ((holomorphicAtIdentitySubalgebra D).mul_mem (hMinorDet J).1.1.1 (hw J'))
          ((holomorphicAtIdentitySubalgebra D).mul_mem (hMinorDet J').1.1.1 (hw J))) (hw I) fun y hy => by
            linear_combination directionalJetDet D β (fun x => z x ∘ J) y * k J' y hy - directionalJetDet D β (fun x => z x ∘ J') y * k J y hy).resolve_right
              (fun q => hI (q _ EntrywiseAnalyticAt.P.base_point_mem_domain)) y hy)⟩
  obtain ⟨y, hy, v⟩ := c.modelPoint (fun o : Option (Fin r) => o.elim (directionalJetDet D β fun x => z x ∘ I) fun j => p j none) fun o => by
    cases o; exacts [hw I, (p1 _ _).1.1.1]
  exact ⟨y, hy, left_ne_zero_of_mul ((k I y hy).symm.trans_ne (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ q =>
    let ⟨x, hx, n⟩ := p2 j; n (v (some j) q x hx))) fun q => hI (v none q _ EntrywiseAnalyticAt.P.base_point_mem_domain)))⟩

end PureShimura2.ModelValuationsAndHeights.RationalPeriodMap
