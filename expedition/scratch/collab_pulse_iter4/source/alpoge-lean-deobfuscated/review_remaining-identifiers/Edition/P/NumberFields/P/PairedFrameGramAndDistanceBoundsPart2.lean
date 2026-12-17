/- Reading edition
Computes Gram products for paired row shears by swapping adjacent orders and derives a
distance bound for weighted filtrations at distinct residue points.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.P.PairedRowChartsAndFiltrationDistancesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone PairedRowGeometry

section Pair
variable {A : LocalExpansionData} {n : ℕ} {S : IntervalDimensionModel A n} {P : A.pairConsistencyIndicator} {𝒜 σ B : Type} [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] [Fintype B] {w : σ → 𝒜 → A.CoordPolynomial} {E : PrimePowerApproximation A n P 𝒜}
  {top bot : B → σ} {o : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem IsDisjointPredecessorPairing.top_injective (hPaired : IsDisjointPredecessorPairing top bot o) : Function.Injective top :=
  fun β β' e => Sum.inl_injective (hPaired.1 (a₁ := .inl β) (a₂ := .inl β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem IsDisjointPredecessorPairing.bot_injective (hPaired : IsDisjointPredecessorPairing top bot o) : Function.Injective bot :=
  fun β β' e => Sum.inr_injective (hPaired.1 (a₁ := .inr β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem IsDisjointPredecessorPairing.top_ne_bot2 (hPaired : IsDisjointPredecessorPairing top bot o) (β β' : B) : top β ≠ bot β' :=
  fun e => Sum.inl_ne_inr (hPaired.1 (a₁ := .inl β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem IsDisjointPredecessorPairing.pair_swap_involutive (hPaired : IsDisjointPredecessorPairing top bot o) :
    Function.Involutive (swapPairedRows top bot) :=
  swap_paired_rows_involutive hPaired.top_injective hPaired.bot_injective hPaired.top_ne_bot2

omit [DecidableEq σ] in
private theorem sum_min_swapped_add_active_count (hPaired : IsDisjointPredecessorPairing top bot o) :
    ∑ α, min (o α) (o (swapPairedRows top bot α)) + activeTopCount top o = ∑ α, o α := by
  classical
  have ht := hPaired.top_injective
  have key : ∀ α, min (o α) (o (swapPairedRows top bot α)) +
      ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = o α := by
    intro α
    by_cases h : ∃ β, top β = α
    · obtain ⟨β, rfl⟩ := h
      rw [swap_paired_rows_top ht, hPaired.2 β,
        Finset.sum_eq_single β (fun β' _ h' => by simp [ht.ne h']) (by simp)]
      simp only [true_and]
      split_ifs <;> omega
    by_cases h' : ∃ β, bot β = α
    · obtain ⟨β, rfl⟩ := h'
      rw [swap_paired_rows_bot hPaired.bot_injective hPaired.top_ne_bot2, hPaired.2 β,
        Finset.sum_eq_zero (fun β' _ => by simp [hPaired.top_ne_bot2 β' β])]
      omega
    simp only [not_exists] at h h'
    rw [swap_paired_rows_off_pair h h', Finset.sum_eq_zero (fun β _ => by simp [h β])]
    simp
  have count : ∑ α, ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = activeTopCount top o := by
    rw [Finset.sum_comm, activeTopCount, Finset.card_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (top β) (fun α _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [← count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => key α

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem bot_order_profile_le_top (hPaired : IsDisjointPredecessorPairing top bot o)
    (hIndicator6 : ∀ α l, tailWeight (fun j : Fin n => orderIndicator o (α, j)) l = if l < o α then 1 else 0) (β : B)
    (l : ℕ) :
    tailWeight (fun j : Fin n => orderIndicator o (bot β, j)) l ≤
      tailWeight (fun j : Fin n => orderIndicator o (top β, j)) l := by
  rw [hIndicator6, hIndicator6, hPaired.2 β]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

private theorem gram_form_add_right (S : IntervalDimensionModel A n) (f g h : σ × Fin n → ℝ) :
    blockMinGramForm S f (fun q => g q + h q) = blockMinGramForm S f g + blockMinGramForm S f h := by
  simp only [blockMinGramForm, mul_add, Finset.sum_add_distrib]

private theorem gram_form_add_left (S : IntervalDimensionModel A n) (f g h : σ × Fin n → ℝ) :
    blockMinGramForm S (fun q => f q + g q) h = blockMinGramForm S f h + blockMinGramForm S g h := by
  simp only [blockMinGramForm, add_mul, Finset.sum_add_distrib]

omit [Fintype B] in
private theorem gram_order_self_eq_norm_sq (order : LevelWeightNormAndMassLaws) (S : IntervalDimensionModel A n) (ho : ∀ α, o α ≤ n) :
    blockMinGramForm S (fun q => (orderIndicator o q : ℝ)) (fun q => (orderIndicator o q : ℝ)) = hRelation3 S (orderIndicator o) 0 ^ 2 := by
  rw [(order S o ho).2.2.2.1 o ho, (order S o ho).1]
  simp

private theorem gram_order_swapped_eq (order : LevelWeightNormAndMassLaws) (S : IntervalDimensionModel A n) (hPaired : IsDisjointPredecessorPairing top bot o)
    (ho : ∀ α, o α ≤ n) :
    blockMinGramForm S (fun q => (orderIndicator o q : ℝ)) (fun q => (orderIndicator (o ∘ swapPairedRows top bot) q : ℝ)) =
      hRelation3 S (orderIndicator o) 0 ^ 2 - activeTopCount top o * S.κ := by
  rw [(order S o ho).2.2.2.1 (o ∘ swapPairedRows top bot) (fun α => ho _), (order S o ho).1,
    ← sum_min_swapped_add_active_count hPaired]
  push_cast
  simp only [Function.comp_apply]
  ring

private theorem gram_swapped_order_eq (order : LevelWeightNormAndMassLaws) (S : IntervalDimensionModel A n) (hPaired : IsDisjointPredecessorPairing top bot o)
    (ho : ∀ α, o α ≤ n) :
    blockMinGramForm S (fun q => (orderIndicator (o ∘ swapPairedRows top bot) q : ℝ)) (fun q => (orderIndicator o q : ℝ)) =
      hRelation3 S (orderIndicator o) 0 ^ 2 - activeTopCount top o * S.κ := by
  rw [(order S (o ∘ swapPairedRows top bot) (fun α => ho _)).2.2.2.1 o ho, (order S o ho).1,
    ← sum_min_swapped_add_active_count hPaired]
  push_cast
  simp only [Function.comp_apply, min_comm]
  ring

omit [Fintype B] in
private theorem gram_swapped_self_eq_norm_sq (order : LevelWeightNormAndMassLaws) (S : IntervalDimensionModel A n) (hPaired : IsDisjointPredecessorPairing top bot o)
    (ho : ∀ α, o α ≤ n) :
    blockMinGramForm S (fun q => (orderIndicator (o ∘ swapPairedRows top bot) q : ℝ))
      (fun q => (orderIndicator (o ∘ swapPairedRows top bot) q : ℝ)) = hRelation3 S (orderIndicator o) 0 ^ 2 := by
  rw [(order S (o ∘ swapPairedRows top bot) (fun α => ho _)).2.2.2.1 (o ∘ swapPairedRows top bot)
    (fun α => ho _), (order S o ho).1]
  simp only [Function.comp_apply, min_self]
  congr 1
  exact_mod_cast Equiv.sum_comp (hPaired.pair_swap_involutive.toPerm _) o

variable (point : ModelPointGeometry) (order : LevelWeightNormAndMassLaws) (hP : P ∈ S.W) (exists_uniform_multiplier_of_lifts : Uniform2 fun ω α => E α ω)
  (hPaired : IsDisjointPredecessorPairing top bot o) (ho : ∀ α, o α ≤ n)

omit [Fintype σ] in
include point hP exists_uniform_multiplier_of_lifts hPaired in
private theorem is_frame_shear [Finite σ] (frame : IsFrameAtPrime P w) (t : A.CoordPolynomial) :
    IsFrameAtPrime P (addRowsWithCoefficients top bot (fun _ => t) w) :=
  have := Fintype.ofFinite σ
  ((point S P w E hP frame exists_uniform_multiplier_of_lifts).shearMatrix top bot (fun _ => t)
    ⟨hPaired.top_injective, hPaired.top_ne_bot2⟩).1

include point order hP exists_uniform_multiplier_of_lifts hPaired ho in
private theorem pair_chart_frame_and_point_eq (frame : IsFrameAtPrime P w) (x y : A.CoordPolynomial)
    (hd : IsUnit (P.2 (y - x))) :
    IsFrameAtPrime P (transformRowPairs top bot x y w) ∧ S.point2 (addRowsWithCoefficients top bot (fun _ => x) w) (orderIndicator o) P E =
      S.point2 (transformRowPairs top bot x y w) (orderIndicator o) P E := by
  have f1 := is_frame_shear point hP exists_uniform_multiplier_of_lifts hPaired frame x
  have hu := is_unit_eval_bottom_row_scale P hPaired.bot_injective hd
  have f2 := frame_at_of_unit_row_scaling P f1 hu
  obtain ⟨hLowerBound, hExpEqPow2⟩ := (point S P _ E hP f2 exists_uniform_multiplier_of_lifts).shearMatrix bot top (fun _ => 1)
    ⟨hPaired.bot_injective, fun β β' e => hPaired.top_ne_bot2 β' β e.symm⟩
  refine ⟨hLowerBound, ?_⟩
  rw [transformRowPairs, hExpEqPow2 _ fun β => .inr (bot_order_profile_le_top hPaired (order S o ho).2.2.1 β),
    point_to_model_unit_row_scaling S hP exists_uniform_multiplier_of_lifts f1 hu]

include point hP exists_uniform_multiplier_of_lifts hPaired in
private theorem pair_chart_swap_eq_swapped_orders (x y : A.CoordPolynomial) (f : IsFrameAtPrime P (transformRowPairs top bot x y w)) :
    S.point2 (transformRowPairs top bot y x w) (orderIndicator o) P E =
      S.point2 (transformRowPairs top bot x y w) (orderIndicator (o ∘ swapPairedRows top bot)) P E := by
  have inv := hPaired.pair_swap_involutive
  obtain ⟨-, e⟩ := (point S P _ E hP f exists_uniform_multiplier_of_lifts).sub (swapPairedRows top bot)
    (orderIndicator (o ∘ swapPairedRows top bot))
    (orderIndicator o) inv.injective (fun β j => by simp [orderIndicator, inv β])
    (fun q hq => absurd ⟨swapPairedRows top bot q.1, inv q.1⟩ hq)
  rw [e, pair_chart_comp_swap_paired_rows hPaired.top_injective hPaired.bot_injective hPaired.top_ne_bot2]

include point order hP exists_uniform_multiplier_of_lifts hPaired ho in
private theorem gram_sheared_points_eq (frame : IsFrameAtPrime P w) (x y : A.CoordPolynomial) (hd : IsUnit (P.2 (y - x))) :
    pairing2 (S.point2 (addRowsWithCoefficients top bot (fun _ => x) w) (orderIndicator o) P E)
      (S.point2 (addRowsWithCoefficients top bot (fun _ => y) w) (orderIndicator o) P E) =
      hRelation3 S (orderIndicator o) 0 ^ 2 - activeTopCount top o * S.κ := by
  obtain ⟨f, ex⟩ := pair_chart_frame_and_point_eq point order hP exists_uniform_multiplier_of_lifts hPaired ho frame x y hd
  obtain ⟨-, hUpperBound⟩ := pair_chart_frame_and_point_eq point order hP exists_uniform_multiplier_of_lifts hPaired ho frame y x
    (by rw [← neg_sub, map_neg]; exact hd.neg)
  rw [ex, hUpperBound, pair_chart_swap_eq_swapped_orders point hP exists_uniform_multiplier_of_lifts hPaired x y f,
    ((point S P _ E hP f exists_uniform_multiplier_of_lifts).metric _ _).2.2.2, gram_order_swapped_eq order S hPaired ho]

include point hP exists_uniform_multiplier_of_lifts hPaired in
private theorem pair_chart_sum_weights_independent (x y s : A.CoordPolynomial) (hd : IsUnit (P.2 (y - x)))
    (he : IsUnit (P.2 (s - x)))
    (f : IsFrameAtPrime P (transformRowPairs top bot x y w)) (f' : IsFrameAtPrime P (transformRowPairs top bot x s w)) :
    S.point2 (transformRowPairs top bot x y w) (orderIndicator o + orderIndicator (o ∘ swapPairedRows top bot)) P E =
      S.point2 (transformRowPairs top bot x s w) (orderIndicator o + orderIndicator (o ∘ swapPairedRows top bot)) P E := by
  have ht := hPaired.top_injective
  have hb := hPaired.bot_injective
  have hModelBound := hPaired.top_ne_bot2
  have hu := is_unit_eval_bottom_row_scale P hb he
  have f2 := frame_at_of_unit_row_scaling P f hu
  have sym : ∀ β,
      (fun j : Fin n => (orderIndicator o + orderIndicator (o ∘ swapPairedRows top bot) : σ × Fin n → ℝ≥0) (bot β, j)) =
      fun j : Fin n => (orderIndicator o + orderIndicator (o ∘ swapPairedRows top bot) : σ × Fin n → ℝ≥0) (top β, j) :=
    fun β => by
    funext j
    simp only [Pi.add_apply, orderIndicator, Function.comp_apply, swap_paired_rows_top ht, swap_paired_rows_bot hb hModelBound]
    exact add_comm _ _
  obtain ⟨-, hExpEqPow2⟩ := (point S P _ E hP f2 exists_uniform_multiplier_of_lifts).shearMatrix bot top (fun _ => (y - x) - (s - x))
    ⟨hb, fun β β' e => hModelBound β' β e.symm⟩
  have key : addRowsWithCoefficients bot top (fun _ => (y - x) - (s - x))
      (scaleRows (bottomRowScale bot (s - x)) (transformRowPairs top bot x y w)) =
      scaleRows (bottomRowScale bot (y - x)) (transformRowPairs top bot x s w) := by
    refine ext_top_bot_and_complement (top := top) (bot := bot) (fun β => funext fun l => ?_)
      (fun β => funext fun l => ?_) (fun α h h' => funext fun l => ?_)
    · rw [row_shear_apply_off_top _ _ _ (fun β' => (hModelBound β β').symm)]
      simp only [scaleRows, bottom_row_scale_off_bot _ (fun β' => (hModelBound β β').symm),
        pair_chart_apply_top ht hModelBound]
    · rw [row_shear_apply_top hb]
      simp only [scaleRows, bottom_row_scale_at_bot hb, bottom_row_scale_off_bot _ (fun β' => (hModelBound β β').symm),
        pair_chart_apply_top ht hModelBound, pair_chart_apply_bot ht hb hModelBound]
      ring
    · rw [row_shear_apply_off_top _ _ _ h']
      simp only [scaleRows, bottom_row_scale_off_bot _ h', pair_chart_apply_off_pair _ _ _ h h']
  rw [← point_to_model_unit_row_scaling S hP exists_uniform_multiplier_of_lifts f hu, ← hExpEqPow2 _ fun β => .inr fun l => (congrArg (tailWeight · l) (sym β)).le,
    key, point_to_model_unit_row_scaling S hP exists_uniform_multiplier_of_lifts f' (is_unit_eval_bottom_row_scale P hb hd)]

include point order hP exists_uniform_multiplier_of_lifts hPaired ho in
private theorem gram_lower_bound_of_interpolation (frame : IsFrameAtPrime P w) (k Q : ℕ) (N : Fin k → ℤ)
    (u : Fin k → (A.upper_companion P).M.F) (s : A.CoordPolynomial) (t : ResidueClosureWittVectors P.1) (hQ : IsUnit (Q : ResidueClosureWittVectors P.1))
    (htSpec : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : ResidueClosureWittVectors P.1))) :
    ∑ v, hRelation3 S (orderIndicator o) 0 * (hRelation3 S (orderIndicator o) 0 -
        dist (u v) (S.point2 (addRowsWithCoefficients top bot (fun _ => (N v : A.CoordPolynomial) * Q) w) (orderIndicator o) P E)) -
      activeTopCount top o * S.κ ≤
      pairing2 (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) u (wittResiduePoint t))
        (S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) (orderIndicator o) P E) := by
  have hQ' : IsUnit (P.2 (Q : A.CoordPolynomial)) := by rwa [map_natCast]
  have hq := is_unit_eval_bottom_row_scale P hPaired.bot_injective hQ'
  have hFrameAux := frame_at_of_unit_row_scaling P frame hq
  have node : ∀ (c : A.CoordPolynomial) (t' : ResidueClosureWittVectors P.1), P.2 (Q : A.CoordPolynomial) * t' = P.2 c →
      S.ξ P.1 E (inverseBasisMatrix top bot t'
        (Matrix.of fun α l => P.2 (scaleRows (bottomRowScale bot (Q : A.CoordPolynomial)) w α l)))
        (orderIndicator o) = S.point2 (addRowsWithCoefficients top bot (fun _ => c) w) (orderIndicator o) P E := fun c t' h => by
    rw [shear_scaled_rows_eq_scale_sheared P hPaired.bot_injective hPaired.top_ne_bot2 w _ c t' h]
    exact point_to_model_unit_row_scaling S hP exists_uniform_multiplier_of_lifts (is_frame_shear point hP exists_uniform_multiplier_of_lifts hPaired frame c) hq _
  have hXiEq : ∀ v, S.ξ P.1 E (inverseBasisMatrix top bot (N v : ResidueClosureWittVectors P.1)
      (Matrix.of fun α l => P.2 (scaleRows (bottomRowScale bot (Q : A.CoordPolynomial)) w α l))) (orderIndicator o) =
      S.point2 (addRowsWithCoefficients top bot (fun _ => (N v : A.CoordPolynomial) * Q) w) (orderIndicator o) P E := fun v =>
    node _ _ (by rw [map_mul, map_intCast, map_natCast, mul_comm])
  have hs := node s t (by rw [map_natCast]; exact htSpec)
  have h0 : MetricCone.norm2
      (S.ξ P.1 E (Matrix.of fun α l => P.2 (scaleRows (bottomRowScale bot (Q : A.CoordPolynomial)) w α l))
      (orderIndicator o)) = hRelation3 S (orderIndicator o) 0 := by
    rw [← ((point S P w E hP frame exists_uniform_multiplier_of_lifts).metric (orderIndicator o) (orderIndicator o)).2.1]
    exact congrArg MetricCone.norm2 (point_to_model_unit_row_scaling S hP exists_uniform_multiplier_of_lifts frame hq _)
  have facts := (order S o ho).2.2.2.2 top bot hPaired
  have law := (S.cont P hP).saturated_of_lift_base E _ (orderIndicator o) top bot k N u t exists_uniform_multiplier_of_lifts hFrameAux hPaired.1 facts.1 hN hu
  beta_reduce at law
  rw [hs, facts.2] at law
  simpa only [hXiEq, h0] using law


include point order hP exists_uniform_multiplier_of_lifts hPaired ho in
private theorem weighted_filtration_dist_le (frame : IsFrameAtPrime P w) (k Q : ℕ) (N : Fin (k + 2) → ℤ)
    (c : Fin (k + 2) → ℝ≥0) (s : A.CoordPolynomial) (t : ResidueClosureWittVectors P.1) (hQ : IsUnit (Q : ResidueClosureWittVectors P.1))
    (htSpec : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : ResidueClosureWittVectors P.1))) (c0 : c 0 = 1) (c1 : c 1 = 1) (hLeOne8 : ∀ v, c v ≤ 1) :
    dist (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1))
        (fun v => c v • S.point2 (addRowsWithCoefficients top bot (fun _ => (N v : A.CoordPolynomial) * Q) w) (orderIndicator o) P E)
        (wittResiduePoint t))
      ((∑ v, c v) • S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) (orderIndicator o) P E) ≤
      √(2 * (activeTopCount top o * S.κ)) := by
  have hr : ∀ x : A.CoordPolynomial, MetricCone.norm2 (S.point2 (addRowsWithCoefficients top bot (fun _ => x) w) (orderIndicator o) P E) =
      hRelation3 S (orderIndicator o) 0 := fun x =>
    ((point S P _ E hP (is_frame_shear point hP exists_uniform_multiplier_of_lifts hPaired frame x) exists_uniform_multiplier_of_lifts).metric (orderIndicator o)
      (orderIndicator o)).2.1
  have hc := gram_lower_bound_of_interpolation point order hP exists_uniform_multiplier_of_lifts hPaired ho frame (k + 2) Q N
    (fun v => c v • S.point2 (addRowsWithCoefficients top bot (fun _ => (N v : A.CoordPolynomial) * Q) w) (orderIndicator o) P E) s t hQ htSpec
    hN hu
  simp only [dist_smul_self_of_le_one (hLeOne8 _), hr] at hc
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, c0, c1]
    ring
  have hSumEq : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  have hSumBound : (((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2) *
      MetricCone.norm2 (S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) (orderIndicator o) P E) ^ 2 -
      activeTopCount top o * S.κ ≤
      pairing2 (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1))
        (fun v => c v • S.point2 (addRowsWithCoefficients top bot (fun _ => (N v : A.CoordPolynomial) * Q) w) (orderIndicator o) P E)
        (wittResiduePoint t)) (S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) (orderIndicator o) P E) := by
    have e : ∑ v, hRelation3 S (orderIndicator o) 0 * (hRelation3 S (orderIndicator o) 0 - (1 - (c v : ℝ)) * hRelation3 S (orderIndicator o) 0) =
        (∑ v, (c v : ℝ)) * hRelation3 S (orderIndicator o) 0 ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, hSumEq] at hc
    rw [hr]
    exact hc
  have hNDistinct : (N 1 : ZMod P.1) ≠ (N 0 : ZMod P.1) := fun e => by
    have := congrArg Fin.val (hN e)
    simp at this
  have hMulComm : ∀ v, P.2 ((N v : A.CoordPolynomial) * Q) = (Q : ResidueClosureWittVectors P.1) * (N v : ResidueClosureWittVectors P.1) := fun v => by
    rw [map_mul, map_intCast, map_natCast, mul_comm]
  have hxy : IsUnit (P.2 ((N 1 : A.CoordPolynomial) * Q - (N 0 : A.CoordPolynomial) * Q)) := by
    rw [map_sub, hMulComm, hMulComm, ← mul_sub]
    exact hQ.mul (is_unit_sub_int_cast_of_ne_mod hNDistinct)
  have hyx : IsUnit (P.2 ((N 0 : A.CoordPolynomial) * Q - (N 1 : A.CoordPolynomial) * Q)) := by
    rw [← neg_sub, map_neg]
    exact hxy.neg
  have hxs : IsUnit (P.2 (s - (N 0 : A.CoordPolynomial) * Q)) := by
    rw [map_sub, hMulComm, ← htSpec, ← mul_sub]
    exact hQ.mul (hu 0)
  have hsx : IsUnit (P.2 ((N 0 : A.CoordPolynomial) * Q - s)) := by
    rw [← neg_sub, map_neg]
    exact hxs.neg
  have hSumApply := dist_filtration_add_le_tail_norms (A.upper_companion P) k N
    (fun v => c v • S.point2 (addRowsWithCoefficients top bot (fun _ => (N v : A.CoordPolynomial) * Q) w) (orderIndicator o) P E) t hN
  simp only [c0, c1, one_smul, normOf_smul, hr] at hSumApply
  rw [← Finset.sum_mul] at hSumApply
  obtain ⟨fxy, hxyBound⟩ := pair_chart_frame_and_point_eq point order hP exists_uniform_multiplier_of_lifts hPaired ho frame _ _ hxy
  obtain ⟨-, hyxBound⟩ := pair_chart_frame_and_point_eq point order hP exists_uniform_multiplier_of_lifts hPaired ho frame _ _ hyx
  obtain ⟨hxsBound, -⟩ := pair_chart_frame_and_point_eq point order hP exists_uniform_multiplier_of_lifts hPaired ho frame _ _ hxs
  obtain ⟨-, hsxBound⟩ := pair_chart_frame_and_point_eq point order hP exists_uniform_multiplier_of_lifts hPaired ho frame _ _ hsx
  have hV : S.point2 (addRowsWithCoefficients top bot (fun _ => (N 0 : A.CoordPolynomial) * Q) w) (orderIndicator o) P E ⊞₂
      S.point2 (addRowsWithCoefficients top bot (fun _ => (N 1 : A.CoordPolynomial) * Q) w) (orderIndicator o) P E =
      S.point2 (transformRowPairs top bot ((N 0 : A.CoordPolynomial) * Q) s w)
        (orderIndicator o + orderIndicator (o ∘ swapPairedRows top bot)) P E := by
    rw [← pair_chart_sum_weights_independent point hP exists_uniform_multiplier_of_lifts hPaired _ _ s hxy hxs fxy hxsBound, hxyBound, hyxBound,
      pair_chart_swap_eq_swapped_orders point hP exists_uniform_multiplier_of_lifts hPaired _ _ fxy]
    exact ((S.cont P hP).spanningFamily.add E _ _ _ exists_uniform_multiplier_of_lifts fxy).symm
  have hzs : S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) (orderIndicator o) P E =
      S.point2 (transformRowPairs top bot ((N 0 : A.CoordPolynomial) * Q) s w) (orderIndicator (o ∘ swapPairedRows top bot)) P E := by
    rw [hsxBound, pair_chart_swap_eq_swapped_orders point hP exists_uniform_multiplier_of_lifts hPaired _ _ hxsBound]
  have hMetric := (point S P _ E hP hxsBound exists_uniform_multiplier_of_lifts).metric
  have coe : (fun q => ((orderIndicator o + orderIndicator (o ∘ swapPairedRows top bot) : σ × Fin n → ℝ≥0) q : ℝ)) =
      fun q => (orderIndicator o q : ℝ) + (orderIndicator (o ∘ swapPairedRows top bot) q : ℝ) := by
    funext q
    simp
  have hzV : pairing2 (S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) (orderIndicator o) P E)
      (S.point2 (addRowsWithCoefficients top bot (fun _ => (N 0 : A.CoordPolynomial) * Q) w) (orderIndicator o) P E ⊞₂
        S.point2 (addRowsWithCoefficients top bot (fun _ => (N 1 : A.CoordPolynomial) * Q) w) (orderIndicator o) P E) =
      2 * MetricCone.norm2 (S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) (orderIndicator o) P E) ^ 2 -
        activeTopCount top o * S.κ := by
    rw [hr, hV, hzs, (hMetric _ _).2.2.2, coe, gram_form_add_right, gram_swapped_order_eq order S hPaired ho,
      gram_swapped_self_eq_norm_sq order S hPaired ho]
    ring
  have hBoxBound : pairing2 (S.point2 (addRowsWithCoefficients top bot (fun _ => (N 0 : A.CoordPolynomial) * Q) w) (orderIndicator o) P E ⊞₂
        S.point2 (addRowsWithCoefficients top bot (fun _ => (N 1 : A.CoordPolynomial) * Q) w) (orderIndicator o) P E)
      (S.point2 (addRowsWithCoefficients top bot (fun _ => (N 0 : A.CoordPolynomial) * Q) w) (orderIndicator o) P E ⊞₂
        S.point2 (addRowsWithCoefficients top bot (fun _ => (N 1 : A.CoordPolynomial) * Q) w) (orderIndicator o) P E) +
      4 * MetricCone.norm2 (S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) (orderIndicator o) P E) ^ 2 -
      4 * pairing2 (S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) (orderIndicator o) P E)
        (S.point2 (addRowsWithCoefficients top bot (fun _ => (N 0 : A.CoordPolynomial) * Q) w) (orderIndicator o) P E ⊞₂
          S.point2 (addRowsWithCoefficients top bot (fun _ => (N 1 : A.CoordPolynomial) * Q) w) (orderIndicator o) P E) =
      2 * (activeTopCount top o * S.κ) := by
    rw [hzV, hr, hV, (hMetric _ _).2.2.2, coe, gram_form_add_right, gram_form_add_left, gram_form_add_left,
      gram_swapped_order_eq order S hPaired ho, gram_swapped_self_eq_norm_sq order S hPaired ho, gram_order_swapped_eq order S hPaired ho,
      gram_order_self_eq_norm_sq order S ho]
    ring
  have hdist : dist (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1))
        (fun v => c v • S.point2 (addRowsWithCoefficients top bot (fun _ => (N v : A.CoordPolynomial) * Q) w) (orderIndicator o) P E)
        (wittResiduePoint t))
      (S.point2 (addRowsWithCoefficients top bot (fun _ => (N 0 : A.CoordPolynomial) * Q) w) (orderIndicator o) P E ⊞₂
        S.point2 (addRowsWithCoefficients top bot (fun _ => (N 1 : A.CoordPolynomial) * Q) w) (orderIndicator o) P E) ≤
      ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) *
        MetricCone.norm2 (S.point2 (addRowsWithCoefficients top bot (fun _ => s) w) (orderIndicator o) P E) := by
    rw [hr, NNReal.coe_sum]
    exact hSumApply
  rw [hsum]
  exact dist_smul_add_two_le_sqrt hSumBound hdist hzV hBoxBound

end Pair

theorem frame_gram_order_step : frameGramOrderStep := by
  intro point order A n S P 𝒜 σ B _ _ _ _ _ w E top bot o hP frame exists_uniform_multiplier_of_lifts hPaired ho
  refine ⟨fun s hs => ?_, fun k Q N u s t hQ htSpec hN hu => ?_,
    fun k Q N c s t hQ htSpec hN hu c0 c1 hLeOne8 => ?_⟩
  · exact gram_sheared_points_eq point order hP exists_uniform_multiplier_of_lifts hPaired ho frame s 0
      (by rw [zero_sub, map_neg]; exact hs.neg)
  · exact gram_lower_bound_of_interpolation point order hP exists_uniform_multiplier_of_lifts hPaired ho frame k Q N u s t hQ htSpec hN hu
  · exact weighted_filtration_dist_le point order hP exists_uniform_multiplier_of_lifts hPaired ho frame k Q N c s t hQ htSpec hN hu c0 c1 hLeOne8

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
