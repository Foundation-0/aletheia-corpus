/- Reading edition
Bounds dimensions of homogeneous function spaces, constructs integral coefficient
combinations with controlled size, and shows the explicit parameter constraints are all
dominated by a single polynomial function of the dimension bound.
-/

import P.PureShimura.I.IntegralLinearCombinationExistence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.K
open Matrix MvPolynomial W W.Closure4 A Filter Topology

variable {D : Datum2} {M w r Δ Y : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} {y : Vec2 D.n ℝ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ}
  {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : Vec2 D.n ℝ → σ → ℂ} {ι : Fin r → σ}
theorem right_independent_of_basis_change (E : CoordinateRankEmbedding D M w z Δ) (k : ℕ) : ∃ ρ ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ domainComplexDimension D, ∃ x : Vec2 D.n ℝ → Fin ρ → ℂ,
    (∀ i, D.IsAutomorphicForm M k (x · i)) ∧ ∀ f, D.IsAutomorphicForm M k f → ∃ a : Fin ρ → ℂ, ∀ y ∈ D.X, f y = ∑ i, a i * x y i := by
  obtain ⟨ρ, h, I, ⟨J, hJSpec⟩, h1⟩ := exists_max_rank_minor_basis (fun (y : D.X) (f : {f // D.IsAutomorphicForm M k f}) => f.1 y) _
    fun n J => E.dim M k n _ E.pos.2.1 fun i => (J i).2
  exact ⟨ρ, h, fun y i => (J i).1 y, fun i => (J i).2, fun f hf => (h1 J hJSpec ⟨f, hf⟩).imp fun a ha y hy => ha ⟨y, hy⟩⟩
variable (c : complementDigitSum D β cd) (E : CoordinateRankEmbedding D M w z Δ)
include c E
theorem complementDigitSum.curve_point_gives_solution [Fintype σ] (bs : ThetaBaseExistence) (down2 : PrimeZeroLocusOpenDense) (pr : SubdataAndModularForms.QuotientGrowthBound) (sd : DenseTransverseLinearMaps) (S : depth4 M w z wt u ι) (hd : DegreeBound4 D.X wt u (domainComplexDimension D) Y)
    (w0 : ∀ o, 0 < wt o) {lam : ℂ} (relativeMass : lam ≠ 0) (G : (Fin (domainComplexDimension D + 1) → Fin r → ℂ) → MvPolynomial σ ℂ)
    (hG : ∀ A, IsWeightedHomogeneous wt (G A) (w * (domainComplexDimension D + 1) + 1) ∧ ∀ y ∈ D.X, eval (u y) (G A) = lam * directionalJetDet D β (linearCoordinates z A) y ^ w)
    (N : ℕ) (hN : ∑ o, Y * (domainComplexDimension D + 1) ^ domainComplexDimension D * (Y * (domainComplexDimension D + 1) ^ domainComplexDimension D * (w * (domainComplexDimension D + 1) + 1)) * wt o < N)
    (hm : w * (domainComplexDimension D + 1) + 1 ≤ N) (hy : y ∈ D.X) : ∃ q : MvPolynomial (Fin (domainComplexDimension D + 1) × Fin r) ℂ, q ≠ 0 ∧
      q.totalDegree ≤ Y * (N + 1) ^ domainComplexDimension D * (w * (domainComplexDimension D + 1) + 2) ∧ ∀ A : Fin (domainComplexDimension D + 1) → Fin r → ℂ, eval A.uncurry q ≠ 0 →
        ∀ v ∈ transport2 D.X wt u, (∀ j, ∑ i, A j i * v (ι i) = linearCoordinates z A y j) → eval v (G A) = 0 → ∀ i, v (ι i) = 0 := by
  obtain ⟨A, a1, a2, a3, hASpec⟩ := c.exists_normalized_integral_combination E pr sd hy
  have h0 := subalgebra_eq_top_of_generators2 E E.pos.2.1 S a1
  let g : (Fin (domainComplexDimension D + 1) × Fin r → ℂ) → Option (Fin (domainComplexDimension D + 1)) → MvPolynomial σ ℂ := fun a o => o.elim (G a.curry) fun j =>
    C (linearCoordinates z a.curry y 0) * linearForm12 ι (a.curry j) - C (linearCoordinates z a.curry y j) * linearForm12 ι (a.curry 0)
  have hg : ∀ a o, IsWeightedHomogeneous wt (g a o) (optionWeights (w * (domainComplexDimension D + 1) + 1) o) := fun a o => by
    cases o
    exacts [(hG _).1, ((S.linearForm12 _).C_mul _).sub ((S.linearForm12 _).C_mul _)]
  have hk : ∀ o : Option (Fin (domainComplexDimension D + 1)), optionWeights (w * (domainComplexDimension D + 1) + 1) o ≤ N := fun o => by
    cases o
    exacts [hm, le_trans (Nat.le_add_left _ _) hm]
  have hProdMk := fun (j : Fin (domainComplexDimension D + 1)) (x : Fin r → ℂ) => linear_combo_homogeneous (Prod.mk j) x
  obtain ⟨n, n1, H, h1, h2, -, h3⟩ := c.squareZeroMap E S hd h0 (hG A).1
  have hp : eval (fun o : Option _ => o.elim 0 (Fin.cons 1 0 : Fin (domainComplexDimension D + 1) → ℂ)) H ≠ 0 := fun hp => by
    obtain ⟨v, v1, v2, v3⟩ := h3 _ hp
    obtain ⟨x, hx, l, rfl⟩ := c.controlledTensor bs down2 E S (S.linearForm12 (A 0)) (by simpa only [eval_linearCombo, S.eq] using a3) v1
      (by rw [eval_linearCombo, v3]; exact one_ne_zero)
    have hRowEq5 : ∀ j, l * linearCoordinates z A x j = (Fin.cons 1 0 : Fin (domainComplexDimension D + 1) → ℂ) j := fun j => by
      simpa only [S.one, S.eq, pow_one, Finset.mul_sum, mul_left_comm l, Option.elim_some] using v3 j
    have hFactorsNeZero := mul_ne_zero_iff.1 ((hRowEq5 0).trans_ne one_ne_zero)
    refine mul_ne_zero (pow_ne_zero _ hFactorsNeZero.1) ?_ ((estimates6.eval2_pow_mul_of_isWeightedHomogeneous (RingHom.id ℂ) (hG A).1 l (u x)).symm.trans v2)
    exact ((hG A).2 x hx).trans_ne (mul_ne_zero relativeMass (pow_ne_zero _ (hASpec x hx (fun j =>
      (mul_eq_zero.1 (hRowEq5 j.succ)).resolve_left hFactorsNeZero.1) hFactorsNeZero.2)))
  obtain ⟨q, hQLe19, complement_mul_add, hqSpec⟩ := exists_finite_valuation_conditions hd g _ hg (w * (domainComplexDimension D + 1) + 2) (fun x hx o => by
    cases o with
    | none =>
      refine ⟨C lam * (∑ J : Fin (domainComplexDimension D + 1) → Fin r, C (directionalJetDet D β (fun x => z x ∘ J) x) * ∏ j, X (j, J j)) ^ w,
        (((IsHomogeneous.sum _ _ (∑ _j : Fin (domainComplexDimension D + 1), 1) fun J _ => (IsHomogeneous.prod _ _ _ fun j _ =>
          isHomogeneous_X ℂ _).C_mul _).pow w).C_mul _).totalDegree_le.trans (by simp [mul_comm]), fun a => ?_⟩
      rw [show eval (u x) (g a none) = _ from (hG _).2 x hx, c.wronskian_linear_combination (fun i => (E.coordForm i).1.1) _ hx]
      simp [mul_comm]
    | some j => exact ⟨_, (((hProdMk 0 (z y)).mul (hProdMk j (z x))).sub ((hProdMk j (z y)).mul (hProdMk 0 (z x)))).totalDegree_le.trans (by omega),
        fun a => by simp [g, eval_linearCombo, S.eq, mul_comm]⟩) N hk A.uncurry (mem_ideal_of_weightedHomogeneous _ _ N (fun o => by
    obtain ⟨n', neg_one_zpow_mul_self3, H', h4, h5, -⟩ := c.squareZeroMap E S hd h0 (isWeightedHomogeneous_X ℂ wt o)
    have := empty2 (Ideal.span (Set.range fun p => toCoordinateRing4 D.X wt u (g A.uncurry p))) h1 (aeval_option_map_eq_zero _ ((h2 H).2 dvd_rfl))
      (Ideal.subset_span ⟨none, rfl⟩) (fun j => Ideal.subset_span ⟨some j.succ, by
        show toCoordinateRing4 D.X wt u (C (linearCoordinates z A y 0) * linearForm12 ι (A j.succ) - C (linearCoordinates z A y j.succ) * linearForm12 ι (A 0)) = _
        rw [a2]; simp⟩) hp
      (h4.scale2 (w0 o) _ _ (aeval_option_map_eq_zero _ ((h5 H').2 dvd_rfl)))
    rw [← pow_mul] at this
    exact Ideal.pow_mem_of_pow_mem _ this (Nat.mul_le_mul neg_one_zpow_mul_self3 (Nat.mul_le_mul_right _ n1))) hN)
  refine ⟨q, fun e => hQLe19 (by rw [e, map_zero]), complement_mul_add, fun B hB v v1 v2 v3 i => ?_⟩
  have h4 : IsWeightedHomogeneous wt (X (ι i) ^ N : MvPolynomial σ ℂ) N := by simpa using (S.x i).pow N
  obtain ⟨a, b1, b2⟩ := comp (hg _) h4 hk (hqSpec _ hB _ h4)
  have h5 := eval_eq_zero_on_cone_closure (h4.sub (IsWeightedHomogeneous.sum Finset.univ _ _ fun p _ => Nat.sub_add_cancel (hk p) ▸
    (b1 p).mul (hg B.uncurry p))) (fun x hx => by rw [map_sub, b2 x hx]; simp) v1
  rw [map_sub, map_sum, Finset.sum_eq_zero fun p _ => ?_, sub_zero, map_pow, eval_X] at h5
  · exact eq_zero_of_pow_eq_zero h5
  · rw [map_mul]
    refine mul_eq_zero_of_right _ ?_
    cases p
    · exact v3
    · show eval v (C _ * linearForm12 ι (B _) - C _ * linearForm12 ι (B 0)) = 0
      rw [map_sub, map_mul, map_mul, eval_C, eval_C, eval_linearCombo, eval_linearCombo, v2, v2]
      exact sub_eq_zero.2 (mul_comm _ _)
theorem complementDigitSum.scale_ne_zero_of_mem {A : Fin (domainComplexDimension D + 1) → Fin r → ℂ} (h : IntegralOverCoordinates z A) (hy : y ∈ D.X) : linearCoordinates z A y ≠ 0 := by
  refine fun e => coord_ne_zero_of_mem E hy (funext fun i => ?_)
  obtain ⟨n, -, H, h1, -, h2, -⟩ := c.squareZeroMap E (basis_self_weighted_system E) (indexWeight E E.pos.2.1 E.pos.2.2.2.1 (basis_self_weighted_system E).coordForm le_rfl)
    (subalgebra_eq_top_of_generators2 E E.pos.2.1 (basis_self_weighted_system E) h) ((basis_self_weighted_system E).x i)
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h1.scale2 one_pos _ _ ((h2 _ H h1.hom).2 dvd_rfl y hy))
  rw [e, eval_X] at ha
  exact eq_zero_of_pow_eq_zero (ha.symm.trans (by simp))
def heightParameterBound {R : Type} [Semiring R] (e : ℕ) (Y : R) : R :=
  Y * ((Y + Y * Y) * (Y * (e + 1) ^ e * (Y * (e + 1) ^ e * Y)) + Y + 1) ^ e * (Y + 1)
set_option maxHeartbeats 800000 in
theorem complementDigitSum.exists_dividing_polynomial_nonvanishing (bs : ThetaBaseExistence) (down2 : PrimeZeroLocusOpenDense) (pr : SubdataAndModularForms.QuotientGrowthBound) (sd : DenseTransverseLinearMaps) {lam : ℂ} (relativeMass : lam ≠ 0) (hScaleLe25 : Δ * M ^ D.n ^ 2 * w ^ domainComplexDimension D ≤ Y)
    (y2 : w * (domainComplexDimension D + 1) + 1 ≤ Y) (hRankLe9 : r ≤ Y) (hNestedBoundLe : Δ * M ^ D.n ^ 2 * (w * (w * (domainComplexDimension D + 1) + 1) + 1) ^ domainComplexDimension D ≤ Y)
    (Ξ : Finset (Vec2 D.n ℝ)) (hSubset37 : ↑Ξ ⊆ D.X) : ∃ A : Fin (domainComplexDimension D + 1) → Fin r → ℕ, (∀ j i, A j i ≤ (Ξ.card + 1) * heightParameterBound (domainComplexDimension D) Y) ∧
      IntegralOverCoordinates z (fun j i => A j i) ∧ ∃ n ≤ Y * (domainComplexDimension D + 1) ^ domainComplexDimension D, ∃ H, polynomialGrowthLiftSubring (w * (domainComplexDimension D + 1) + 1) n H ∧
      (∀ j F, IsWeightedHomogeneous (optionWeights (w * (domainComplexDimension D + 1) + 1)) F j → ((∀ y ∈ D.X, eval (fun o : Option _ =>
        o.elim (lam * directionalJetDet D β (linearCoordinates z fun j i => A j i) y ^ w) (linearCoordinates z (fun j i => A j i) y)) F = 0) ↔ H ∣ F)) ∧
      ∀ y ∈ Ξ, eval (fun o : Option _ => o.elim 0 (linearCoordinates z (fun j i => A j i) y)) H ≠ 0 := by
  obtain ⟨ρ, r1, x, x1, hxSpec⟩ := right_independent_of_basis_change E (w * (w * (domainComplexDimension D + 1) + 1))
  have S : depth4 M w z (Sum.elim 1 fun _ => w * (domainComplexDimension D + 1) + 1) (fun y => Sum.elim (z y) (x y)) .inl :=
    ⟨fun o => by cases o; exacts [(basis_self_weighted_system E).coordForm _, x1 _], fun _ => rfl, fun _ _ => rfl⟩
  have hd := indexWeight E E.pos.2.1 E.pos.2.2.2.1 S.coordForm hScaleLe25
  choose a ha using fun A => hxSpec _ (homogeneous_const_mul lam (homogeneous_pow3 (wronskian_combination_homogeneous pr E c.bs A) w))
  have hG : ∀ A, IsWeightedHomogeneous (Sum.elim 1 fun _ => w * (domainComplexDimension D + 1) + 1) (linearForm12 (Sum.inr : _ → Fin r ⊕ _) (a A))
      (w * (domainComplexDimension D + 1) + 1) ∧ ∀ y ∈ D.X, eval (Sum.elim (z y) (x y)) (linearForm12 .inr (a A)) = lam * directionalJetDet D β (linearCoordinates z A) y ^ w := fun A =>
    ⟨IsWeightedHomogeneous.sum _ _ _ fun i _ => (isWeightedHomogeneous_X ℂ _ (Sum.inr i)).C_mul _,
      fun y hy => (eval_linearCombo _ _).trans (ha A y hy).symm⟩
  generalize hn : Y * (domainComplexDimension D + 1) ^ domainComplexDimension D = n₀
  have e1 : heightParameterBound (domainComplexDimension D) Y = Y * ((Y + Y * Y) * (n₀ * (n₀ * Y)) + Y + 1) ^ domainComplexDimension D * (Y + 1) := by rw [← hn]; rfl
  have hYPos : 0 < Y := by omega
  choose! q q0 hQLe19 complement_mul_add using fun y hy => c.curve_point_gives_solution E bs down2 pr sd S hd (fun o => by cases o <;> simp) relativeMass _ hG
    ((Y + Y * Y) * (n₀ * (n₀ * Y)) + Y) (by
      rw [← Finset.mul_sum, hn, mul_comm]
      refine lt_add_of_le_of_pos (Nat.mul_le_mul ?_ (by gcongr)) hYPos
      simpa using add_le_add hRankLe9 (Nat.mul_le_mul (r1.trans hNestedBoundLe) y2)) (by omega) (y := y) hy
  obtain ⟨A₀, h0⟩ := c.exists_integral_combination E
  obtain ⟨p, p0, p1, p2⟩ := c.exists_generic_polynomial_for_integral E hScaleLe25 h0
  obtain ⟨A, a1, a2⟩ := exists_bounded_coeffs_det_ne_zero _ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun y hy => q0 y (hSubset37 hy))
    fun e : p = 0 => p0 (by rw [e, map_zero]))
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at a2
  have bounds_pull := p2 (fun j i => A (j, i)) a2.2
  obtain ⟨n, n1, H, h1, -, h2, h3⟩ := c.squareZeroMap E S hd (subalgebra_eq_top_of_generators2 E E.pos.2.1 S bounds_pull) (hG fun j i => A (j, i)).1
  refine ⟨A.curry, fun j i => (a1 _).trans ((totalDegree_mul _ _).trans ?_), bounds_pull, n, hn ▸ n1, H, h1, fun j F hF =>
    Iff.trans (forall₂_congr fun y hy => by rw [(hG _).2 y hy]; rfl) (h2 j F hF), fun y hy h => ?_⟩
  · rw [add_mul, one_mul, e1]
    refine add_le_add ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun y hy => (hQLe19 y (hSubset37 hy)).trans
      (Nat.mul_le_mul_left _ (by omega)))) (p1.trans ?_)
    rw [hn]
    have := Nat.mul_le_mul (hRankLe9.trans (Nat.le_add_right Y (Y * Y)))
      ((Nat.le_mul_self n₀).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hYPos)))
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)
  · obtain ⟨v, v1, v2, v3⟩ := h3 _ h
    have hy' : y ∈ D.X := hSubset37 (Finset.mem_coe.2 hy)
    have hRowEq5 : ∀ j, ∑ i, (A (j, i) : ℂ) * v (Sum.inl i) = linearCoordinates z (fun j i => (A (j, i) : ℂ)) y j := v3
    have h4 := complement_mul_add y hy' (fun j i => (A (j, i) : ℂ)) (a2.1 y hy) v v1 hRowEq5 v2
    have h5 := c.scale_ne_zero_of_mem E bounds_pull hy'
    exact h5 (funext fun j => (hRowEq5 j).symm.trans (Finset.sum_eq_zero fun i _ => by rw [h4 i, mul_zero]))
def combinedHeightBound2 (e : ℕ) (Y L B : ℝ) : ℝ := (Y + 1) * auxiliaryPowerBound e (Y * (e + 1) ^ e) Y (Y * ((e + 1) * (L + 2 * heightParameterBound e Y * Y) + B)) +
  (L + 2 * heightParameterBound e Y * Y) + Y * (e + 1) ^ e * Y
theorem complementDigitSum.chart2 (bs : ThetaBaseExistence) (down2 : PrimeZeroLocusOpenDense) (pr : SubdataAndModularForms.QuotientGrowthBound) (sd : DenseTransverseLinearMaps) (cast_val_of_dvd : PeriodRepresentationOfChartBounds) {lam : ℂ} {Q : ℕ} {B : ℝ} (hBNonneg : 0 ≤ B)
    (hL : logBalancedWordCount D M w z β lam Q B) (hScaleLe25 : Δ * M ^ D.n ^ 2 * w ^ domainComplexDimension D ≤ Y) (y2 : w * (domainComplexDimension D + 1) + 1 ≤ Y) (hRankLe9 : r ≤ Y)
    (hNestedBoundLe : Δ * M ^ D.n ^ 2 * (w * (w * (domainComplexDimension D + 1) + 1) + 1) ^ domainComplexDimension D ≤ Y) (hQ : Y * (Y * (domainComplexDimension D + 1) ^ domainComplexDimension D * Y) ≤ Q)
    (Ξ : Finset (Vec2 D.n ℝ)) (hSubset37 : ↑Ξ ⊆ D.X) {B' : ℝ} (hB : combinedHeightBound2 (domainComplexDimension D) Y (Real.log (1 + Ξ.card)) B ≤ B') :
    ∃ s 𝔇, GaussianRayAgreement D z Ξ B' s 𝔇 ∧ (∃ h, IsGoodSection D β M w s 𝔇 h) ∧ ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic B' d ∧
      IntegralBoundedRelation D.X B' (w * (domainComplexDimension D + 1) + 1) (fun y => d * (lam * directionalJetDet D β s y ^ w)) s := by
  classical
  obtain ⟨-, relativeMass, S, s1, s2⟩ := hL
  obtain ⟨A, a1, bounds_pull, n, n1, H, h1, h2, h3⟩ := c.exists_dividing_polynomial_nonvanishing E bs down2 pr sd relativeMass hScaleLe25 y2 hRankLe9 hNestedBoundLe (insert D.y₀ Ξ)
    (by rw [Finset.coe_insert]; exact Set.insert_subset EntrywiseAnalyticAt.P.base_point_mem_domain hSubset37)
  have w0 := E.pos.2.2.2.1
  have hwLeY : w ≤ Y := (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_of_succ_le y2)
  have hOneLeY : (1 : ℝ) ≤ Y := by exact_mod_cast w0.trans_le hwLeY
  have hLogNonneg56 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  rw [combinedHeightBound2, show heightParameterBound (domainComplexDimension D) (Y : ℝ) = (heightParameterBound (domainComplexDimension D) Y : ℕ) by simp [heightParameterBound], show (Y : ℝ) * (domainComplexDimension D + 1) ^ domainComplexDimension D =
    (Y * (domainComplexDimension D + 1) ^ domainComplexDimension D : ℕ) by simp] at hB
  generalize heightParameterBound (domainComplexDimension D) Y = δ at a1 hB
  generalize hB1 : Real.log (1 + Ξ.card) + 2 * δ * Y = B₁ at hB
  have b1 : 0 ≤ B₁ := by rw [← hB1]; positivity
  have a2 : ∀ j, ∑ i, |((A j i : ℤ) : ℝ)| ≤ Real.exp B₁ := fun j => by
    have : ∑ i, A j i ≤ (1 + Ξ.card) * (2 * δ * Y) :=
      calc _ ≤ r * (2 * (1 + Ξ.card) * δ) := (Finset.sum_le_card_nsmul _ _ (2 * (1 + Ξ.card) * δ) fun i _ => (a1 j i).trans
            (Nat.mul_le_mul_right _             (by have := Finset.card_insert_le D.y₀ Ξ; omega))).trans (by simp)
        _ ≤ Y * (2 * (1 + Ξ.card) * δ) := Nat.mul_le_mul_right _ hRankLe9
        _ = _ := by ring
    rw [← hB1, Real.exp_add, Real.exp_log (by positivity)]
    simp only [Int.cast_natCast, Nat.abs_cast]
    exact le_trans (by exact_mod_cast this) (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp (2 * δ * Y))) (by positivity))
  generalize hBoundDef : (Y : ℝ) * ((domainComplexDimension D + 1) * B₁ + B) = B₂ at hB
  have b2 : B₁ + B ≤ B₂ := by
    have : 0 ≤ domainComplexDimension D * B₁ := by positivity
    rw [← hBoundDef]
    exact le_trans (by linarith) (le_mul_of_one_le_left (by positivity) hOneLeY)
  set s := linearCoordinates z fun j i => (A j i : ℂ) with hs
  have fs : ∀ j, D.IsAutomorphicForm M w (s · j) := combination_homogeneous E _
  have hHomogeneous : D.IsAutomorphicForm M (w * (domainComplexDimension D + 1) + 1) (directionalJetDet D β s) := wronskian_combination_homogeneous pr E c.bs _
  have hLambdaProp := homogeneous_const_mul lam (homogeneous_pow3 hHomogeneous w)
  have scaleChain : ∀ k a, D.IsAutomorphicForm M (w * k) a → (∀ y ∈ S, ∀ l, (∀ i, IsBoundedAlgebraic B (l * z y i)) → (∀ J, IsBoundedAlgebraic B (l ^ (w * (domainComplexDimension D + 1) + 1) *
      (lam * directionalJetDet D β (fun x => z x ∘ J) y ^ w))) → IsBoundedAlgebraic B₂ (l ^ k * a y)) → Condition D.X (optionWeights k) (fun y o => o.elim (a y) (s y)) (domainComplexDimension D) Y
        (Y * (domainComplexDimension D + 1) ^ domainComplexDimension D * Y) B₂ := fun k a ha h => by
    refine c.scaleChain E E.pos.2.1 w0 (fun o => ?_) s1 ((Nat.mul_le_mul_right _ hwLeY).trans hQ) (fun y hy => ?_) hScaleLe25
    · cases o
      exacts [ha, (mul_one w).symm ▸ fs _]
    · obtain ⟨l, l1, hCoeffMem35, hEvalEq47⟩ := s2 y hy
      refine ⟨l, l1, fun o => ?_⟩
      cases o with
      | none => exact h y hy l hCoeffMem35 hEvalEq47
      | some j =>
        have := CramerKernelSpan.mono (CramerKernelSpan.ratio_scalar_descends Finset.univ (fun i => (A j i : ℤ)) _ (fun i _ => hCoeffMem35 i) (a2 j)) b2
        simpa [hs, Finset.mul_sum, mul_left_comm] using this
  obtain ⟨d, d0, d1, d2, d3⟩ := bounded_family_equation_replacement (scaleChain _ _ hLambdaProp fun y hy l _ hEvalEq47 => by
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (l ^ (w * (domainComplexDimension D + 1) + 1) * lam) w0
    have := CramerKernelSpan.pow (CramerKernelSpan.ratio_scalar_descends (B' := (domainComplexDimension D + 1 : ℕ) * B₁) Finset.univ (fun J : Fin (domainComplexDimension D + 1) → Fin r => ∏ j, (A j (J j) : ℤ))
      (fun J => ζ * directionalJetDet D β (fun x => z x ∘ J) y) (fun J _ => isBoundedAlgebraic_of_pow w0 hBNonneg (by rw [mul_pow, hζ, mul_assoc]; exact hEvalEq47 J)) (by
        simp only [Int.cast_prod, Finset.abs_prod]
        rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun j i => |((A j i : ℤ) : ℝ)|, Real.exp_nat_mul]
        exact (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => a2 j).trans (by simp))) w
    rw [← mul_assoc, ← hζ, ← mul_pow, hs, c.wronskian_linear_combination (fun i => (E.coordForm i).1.1) _ (s1.1 hy), Finset.mul_sum]
    refine CramerKernelSpan.mono (by simpa [mul_left_comm] using this) ?_
    rw [← hBoundDef]
    gcongr) (by linarith) h1 n1 y2 le_rfl h2
  have hz : ∀ i, ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic (auxiliaryPowerBound (domainComplexDimension D) (Y * (domainComplexDimension D + 1) ^ domainComplexDimension D : ℕ) Y B₂) d ∧
      IntegralBoundedRelation D.X (auxiliaryPowerBound (domainComplexDimension D) (Y * (domainComplexDimension D + 1) ^ domainComplexDimension D : ℕ) Y B₂) 1 (fun y => d * z y i) s := fun i => by
    obtain ⟨n', neg_one_zpow_mul_self3, H', h4, -, h5, -⟩ := c.squareZeroMap E (basis_self_weighted_system E) (indexWeight E E.pos.2.1 w0 (basis_self_weighted_system E).coordForm hScaleLe25) (subalgebra_eq_top_of_generators2 E E.pos.2.1 (basis_self_weighted_system E) bounds_pull)
      ((basis_self_weighted_system E).x i)
    simp only [eval_X] at h5
    obtain ⟨d, a, b, e, -⟩ := bounded_family_equation_replacement (scaleChain 1 _ ((basis_self_weighted_system E).coordForm i) fun y _ l hCoeffMem35 _ => CramerKernelSpan.mono (by simpa using hCoeffMem35 i) (by linarith))
      (by linarith) h4 neg_one_zpow_mul_self3 (w0.trans_le hwLeY) le_rfl h5
    exact ⟨d, a, b, e⟩
  choose t t0 t1 t2 using hz
  have neg_one_zpow_mul_self3 : ((n * (w * (domainComplexDimension D + 1) + 1) : ℕ) : ℝ) ≤ (Y * (domainComplexDimension D + 1) ^ domainComplexDimension D : ℕ) * Y := by exact_mod_cast Nat.mul_le_mul n1 y2
  have hCostNonneg : 0 ≤ auxiliaryPowerBound (domainComplexDimension D) (Y * (domainComplexDimension D + 1) ^ domainComplexDimension D : ℕ) Y B₂ := by
    have : 0 ≤ B₂ := by linarith
    rw [auxiliaryPowerBound]; positivity
  generalize auxiliaryPowerBound (domainComplexDimension D) (Y * (domainComplexDimension D + 1) ^ domainComplexDimension D : ℕ) Y B₂ = B₄ at hB d1 d2 d3 t1 t2 hCostNonneg
  have hBoundNonneg := (Nat.cast_nonneg _).trans neg_one_zpow_mul_self3
  have combinedHeightBound2 : 0 ≤ Y * B₄ := by positivity
  have hSubprodBound : ∀ U : Finset (Fin r), IsBoundedAlgebraic (Y * B₄) (∏ i ∈ U, t i) := fun U => CramerKernelSpan.mono (CramerKernelSpan.abelianProd U t _ fun i _ => t1 i) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (U.card_le_univ.trans (by simpa using hRankLe9))) hCostNonneg)
  have hScaledCoordBound : ∀ i, IntegralBoundedRelation D.X B' 1 (fun y => (∏ i, t i) * z y i) s := fun i => by
    simp only [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact boundedIntegral_mono (span_products_mul_bounded2 (t2 i) (hSubprodBound _)) (by linarith)
  have hProdNeZero := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => t0 i
  have ev : ∀ x, eval x (C d * (optionEquivLeft ℂ _ H).coeff 0) ≠ 0 ↔ eval (fun o : Option _ => o.elim 0 x) H ≠ 0 := fun x => by
    rw [map_mul, eval_C, eval_coeff_zero_option_equiv, mul_ne_zero_iff_left d0]
  have hh := (h1.co 0).C_mul d
  have hTotalDegree := hh.totalDegree fun e => (ev _).2 (h3 _ (Finset.mem_insert_self _ _)) (by rw [e, map_zero])
  have h4 := (h2 _ H h1.hom).2 dvd_rfl
  refine ⟨s, C d * (optionEquivLeft ℂ _ H).coeff 0, ⟨⟨fun j i => A j i, fun j i => (Finset.single_le_sum (f := fun i =>
    |((A j i : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans ((a2 j).trans (Real.exp_le_exp.2 (by linarith))),
    fun y => funext fun j => Finset.sum_congr rfl fun i _ => congrArg (· * _) (Int.cast_natCast _).symm⟩, ⟨_, hProdNeZero, CramerKernelSpan.mono (hSubprodBound _) (by linarith), hScaledCoordBound⟩,
    by rw [hTotalDegree]; exact neg_one_zpow_mul_self3.trans (by linarith), hTotalDegree.symm ▸ hh, fun μ => ?_, fun y hy => (ev _).2 (h3 y (Finset.mem_insert_of_mem hy)),
    ?_⟩, ?_, d, d0, CramerKernelSpan.mono d1 (by linarith), boundedIntegral_mono d2 (by linarith)⟩
  · rw [coeff_C_mul, optionEquivLeft_coeff_coeff]
    exact CramerKernelSpan.mono (d3 _) (by linarith)
  · simp only [ev]
    refine c.embedInterval cast_val_of_dvd E fs (by omega) hLambdaProp (c.wronskian_power_small_at_cusp E _ lam) (fun y _ h => by simp [h, w0.ne']) H (fun y hy l => ?_)
      (C := Real.exp B' / ‖∏ i, t i‖) (by positivity) fun y hy => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    · refine Eq.trans (congrArg (fun x => eval x H) (funext fun o => ?_))
        ((estimates6.eval2_pow_mul_of_isWeightedHomogeneous (RingHom.id ℂ) h1.hom l _).trans (mul_eq_zero_of_right _ (h4 y hy)))
      cases o <;> simp
    · obtain ⟨P, -, -, p1, p2⟩ := hScaledCoordBound i
      rw [div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.2 hProdNeZero), ← norm_mul, ← pow_one ‖s y‖]
      exact p2 (RingEquiv.refl ℂ) _ _ (p1 y hy)
  · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w0.ne'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h1.pos.ne'
    refine ⟨_, c.bs, ⟨_, homogeneous_mul (homogeneous_const_mul (-d * lam) (homogeneous_pow3 hHomogeneous w)) (homogeneous_sum2 (k := (w + 1) * (n * ((w + 1) * (domainComplexDimension D + 1) + 1)))
      (Finset.range (n + 1))
      (F := fun i y => eval (s y) ((optionEquivLeft ℂ _ H).coeff (i + 1)) * (lam * directionalJetDet D β s y ^ (w + 1)) ^ i) fun i hi => ?_),
      ?_⟩, fun y hy => ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      convert homogeneous_mul (homogeneous_eval_weighted (wt := 1) (fun j => (mul_one (w + 1)).symm ▸ fs j) (h1.co (i + 1))) (homogeneous_pow3 hLambdaProp i) using 1
      rw [show i + j + 1 - (i + 1) = j by omega]
      ring
    · rw [hTotalDegree, Nat.sub_zero]
      ring
    · have h5 := (opt (s y) _ H).trans (h4 y hy)
      rw [Polynomial.eval₂_eq_sum_range, h1.deg, Finset.sum_range_succ', pow_zero, mul_one] at h5
      rw [map_mul, eval_C, show eval (s y) _ = _ from eq_neg_of_add_eq_zero_right h5]
      simp only [pow_succ (lam * _), ← mul_assoc, ← Finset.sum_mul]
      show _ * -((∑ i ∈ _, eval (s y) _ * _) * _ * _) = _
      ring

def nestedDegreeBound {R : Type} [Semiring R] (n : ℕ) (x : R) : R := x * x ^ n ^ 2 * (x * (x * (n + 1) + 1) + 1) ^ n + (x * (n + 1) + 1)
omit c in
theorem parameter_bounds_le_coord_function {n : ℕ} (hn : D.n ≤ n) (hM : M ≤ Δ) : domainComplexDimension D ≤ n ∧ Δ * M ^ D.n ^ 2 * w ^ domainComplexDimension D ≤ nestedDegreeBound n Δ ∧ w * (domainComplexDimension D + 1) + 1 ≤ nestedDegreeBound n Δ ∧
    r ≤ nestedDegreeBound n Δ ∧ Δ * M ^ D.n ^ 2 * (w * (w * (domainComplexDimension D + 1) + 1) + 1) ^ domainComplexDimension D ≤ nestedDegreeBound n Δ := by
  have h1 : domainComplexDimension D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_width _).trans hn)
  obtain ⟨-, M0, -, w0, h2⟩ := E.pos
  have h3 : w ≤ Δ := by omega
  have h4 : Δ * M ^ D.n ^ 2 * (w * (w * (domainComplexDimension D + 1) + 1) + 1) ^ domainComplexDimension D ≤ nestedDegreeBound n Δ := le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hn _))))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (by simp only [Nat.cast_id]; gcongr) _))) (Nat.le_add_right _ _)
  have h5 : Δ * (n + 1) + 1 ≤ nestedDegreeBound n Δ := Nat.le_add_left _ _
  have hDeltaLeMul : Δ ≤ Δ * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨h1, le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_succ _)) _)) h4,
    le_trans (by gcongr) h5, by omega, h4⟩
omit c E in
theorem chart2 : FiniteSetRayWitnessStage := by
  intro bs hInput pr down2 cast_val_of_dvd sd n
  obtain ⟨k, hk⟩ := exists_uniform_of_eventually_forall_le (P := fun e c => (∀ x : ℝ, x ≥ 0 → |nestedDegreeBound n x * (nestedDegreeBound n x * (e + 1) ^ e * nestedDegreeBound n x)| ≤ (x + 2) ^ c) ∧
      ∀ x : ℝ, x ≥ 0 → |combinedHeightBound2 e (nestedDegreeBound n x) x x| ≤ (x + 2) ^ c) (fun e => by
    refine Eventually.and (show Place2 _ from ?_) (show Place2 _ from ?_) <;> simp only [combinedHeightBound2, auxiliaryPowerBound, heightParameterBound, nestedDegreeBound] <;>
      with_reducible_and_instances repeat' first | exact Place2.identity5 | exact Place2.const _ | apply Place2.add | apply Place2.mul | apply Place2.pow) n
  refine ⟨k, fun D r M w z Δ hn hM E β lam B importedConstantZero hL Ξ hSubset37 => ?_⟩
  obtain ⟨cd, c⟩ := ex hInput hL.1
  obtain ⟨boundParams, hScaleLe25, y2, hRankLe9, hNestedBoundLe⟩ := parameter_bounds_le_coord_function E hn hM
  have e1 : ((nestedDegreeBound n Δ : ℕ) : ℝ) = nestedDegreeBound n (Δ : ℝ) := by simp [nestedDegreeBound]
  have hLogNonneg56 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  have hDeltaNonneg : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  refine c.chart2 E bs down2 pr sd cast_val_of_dvd importedConstantZero hL hScaleLe25 y2 hRankLe9 hNestedBoundLe ?_ Ξ hSubset37 (le_trans ?_ ((le_abs_self _).trans ((hk _ boundParams).2 _ (by positivity))))
  · have := (le_abs_self _).trans ((hk _ boundParams).1 _ hDeltaNonneg)
    rw [← e1] at this
    exact_mod_cast this
  · have h1 : nestedDegreeBound n (Δ : ℝ) ≤ nestedDegreeBound n (Δ + B + Real.log (1 + Ξ.card)) := by
      simp only [nestedDegreeBound]
      gcongr <;> linarith
    have h2 : 0 ≤ nestedDegreeBound n (Δ : ℝ) := e1 ▸ Nat.cast_nonneg _
    rw [e1]
    generalize nestedDegreeBound n (Δ : ℝ) = a, nestedDegreeBound n (Δ + B + Real.log (1 + Ξ.card)) = b at h1 h2
    have h3 := h2.trans h1
    simp only [combinedHeightBound2, auxiliaryPowerBound, heightParameterBound]
    gcongr <;> linarith

end PureShimura2.ModelValuationsAndHeights.K
