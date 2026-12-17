/- Reading edition
Builds a plane chart from a nodal reduction and a branch, and computes the orders of its
differential and of the derivative quotient at places and branches in the same local ring.
-/

import P.Arithmetic.R.ResidueDerivationsOnBranches

noncomputable section
namespace ArithmeticCore.Pipeline.LocalChartSelection
open coordinateData.V IsLocalRing Polynomial IntermediateField Module PlaneChartConstruction
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]
  {W : ValuationSubring K} [H : ResidueFieldHypotheses W] {f x y z : L} {U U' : ValuationSubring L} {b b' : GoodReductionData L W} {V : ResidualTranscendentalValuation L W}
  {m : ℕ} {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q)

theorem order_div3 {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place2 k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.ord2 (x / y) = P.ord2 x - P.ord2 y := by
  rw [eq_sub_iff_add_eq, ← P.order_mul3 (div_ne_zero hx hy) hy, div_mul_cancel₀ _ hy]

theorem order_eq_of_val_eq {k F : Type} [Field k] [Field F] [Algebra k F] {P : Place2 k F} {x y : F} (h : P.1 x = P.1 y) :
    P.ord2 x = P.ord2 y := by rw [Place2.ord2, h, Place2.ord2]

def chart2 (z : L) (b : GoodReductionData L W) (G h : K[X][Y]) : GaussianRayAgreement K L m :=
  ⟨f, z, G, h, if e : ∃ j, ν.points9 j = b then some e.choose else none⟩

theorem chart_marked_eq_some_iff {G h : K[X][Y]} {j} : (chart2 ν z b G h).points9 = some j ↔ ν.points9 j = b := by
  simp only [chart2]
  split_ifs with e
  · rw [Option.some_inj]
    exact ⟨fun i => i ▸ e.choose_spec, fun i => ν.inj (e.choose_spec.trans i.symm)⟩
  · exact iff_of_false (by simp) fun i => e ⟨j, i⟩

theorem marked_eq_of_same_ring (hb : b.1 ∈ residualTranscendenceLocus W f) {j} (e : b.localizedCoordinateSubring f = (ν.points9 j).localizedCoordinateSubring f) : ν.points9 j = b :=
  (only ν (ν.memCover j) (ν.off j) hb e).symm

theorem order_reduce_sub_eq_one (T : ν.HasSimpleMarkedFibersAndDivisor) (s : b ∈ ν.N ∨ b ∈ Set.range ν.points9) (hb : b.1 ∈ residualTranscendenceLocus W f) {a : W}
    (h : b.ring.valuation (f - algebraMap K L a) < 1) : b.2.ord2 (b.1.reduce2 (f - algebraMap K L a)) = 1 := by
  obtain ⟨a', h1, h2⟩ := T.1 b s
  rwa [residue_sub_eq_of_lt hb.1 (a' := ⟨a', (W.valuation_le_one_iff _).1 h1.le⟩) (branch_val_lt_one_iff.1 h).2 (order_one_properties h2).2.2]

theorem marked_place_properties (T : ν.HasSimpleMarkedFibersAndDivisor) (hr : f ∈ b.ring) {j} (e : ν.points9 j = b) :
    localizedCoordinateSubring W f (compositeValuationSubring W (Q j)) = b.localizedCoordinateSubring f ∧ f - algebraMap K L ((Q j).ev f) ∈ b.localizedCoordinateSubring f ∧
      (Q j).1 (f - algebraMap K L ((Q j).ev f)) < 1 ∧ b.2.ord2 (b.1.reduce2 (f - algebraMap K L ((Q j).ev f))) = 1 := by
  subst e
  have m := closure_le_localRing ν.tr (branch_ring_above _) hr generator_mem_integral_closure
  obtain ⟨h1, h2, h3⟩ := sub_ev_mem_and_lt_one ν.tr hr (ν.centre j).symm m
  exact ⟨(ν.centre j).symm, h1, h2,
    order_reduce_sub_eq_one ν T (.inr ⟨j, rfl⟩) (ν.memCover j) (a := ⟨_, (place_val_le_one_and_ev_mem ν.tr (ν.centre j).symm m).2⟩) h3⟩

theorem chart_differential_orders (T : ν.HasSimpleMarkedFibersAndDivisor) (hb : b.1 ∈ residualTranscendenceLocus W f) (hr : f ∈ b.ring) (G h : K[X][Y]) :
    (∀ P, localizedCoordinateSubring W f (compositeValuationSubring W P) = b.localizedCoordinateSubring f → P.ord2 ((chart2 ν z b G h).residualTerm Q) = (∑ j, point2 (Q j)) P) ∧
    ∀ b' : GoodReductionData L W, b'.1 ∈ residualTranscendenceLocus W f → b'.localizedCoordinateSubring f = b.localizedCoordinateSubring f → b'.1.reduce2 ((chart2 ν z b G h).residualTerm Q) ≠ 0 ∧
      b'.2.ord2 (b'.1.reduce2 ((chart2 ν z b G h).residualTerm Q)) = ∑ j, if ν.points9 j = b' then 1 else 0 := by
  have hSubGtOne {P j} (e : localizedCoordinateSubring W f (compositeValuationSubring W P) = b.localizedCoordinateSubring f) (i : Q j = P) : ν.points9 j = b :=
    marked_eq_of_same_ring ν hb (by rw [ν.centre, i, e])
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  cases hm : (chart2 ν z b G h).points9 with
  | none =>
    have n (j) : ν.points9 j ≠ b := fun i => by simp [(chart_marked_eq_some_iff ν).2 i] at hm
    simp only [GaussianRayAgreement.residualTerm, hm, Option.elim, ResidualTranscendentalValuation.reduce_one4]
    refine ⟨fun P e => ?_, fun b' _ e => ⟨one_ne_zero, ?_⟩⟩
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun i => n j (hSubGtOne e i)]; simp [Place2.ord2]
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun i => n j (marked_eq_of_same_ring ν hb (by rw [i, e]))]; simp [Place2.ord2]
  | some j =>
    have i := (chart_marked_eq_some_iff ν).1 hm
    obtain ⟨h1, h2, h3, h4⟩ := marked_place_properties ν T hr i
    obtain ⟨h5, hJetEq⟩ := ((H.h.residueGluingAndLifting K L W H.rat f m Q ν).2 b hb (i ▸ ν.off j) _ h1).2 _ h2 h4 h3
    rw [show (chart2 ν z b G h).residualTerm Q = f - algebraMap K L ((Q j).ev f) by rw [GaussianRayAgreement.residualTerm, hm]; rfl]
    refine ⟨fun P e => ?_, fun b' hb' e => ?_⟩
    · rw [Finset.sum_eq_single j (fun j' _ n => if_neg fun i' => n (ν.inj ((hSubGtOne e i').trans i.symm))) (by simp)]
      split_ifs with s
      · exact s ▸ h5
      · rw [Place2.ord2, (place_val_le_one_and_ev_mem ν.tr e h2).1.antisymm (not_lt.1 fun l => s (hJetEq P e l).symm)]; simp
    · obtain rfl := only ν hb (i ▸ ν.off j) hb' e
      rw [Finset.sum_eq_single j (fun j' _ n => if_neg fun i' => n (ν.inj (i'.trans i.symm))) (by simp), if_pos i]
      exact ⟨(order_one_properties h4).1, h4⟩

structure IsLocalLogGenerator (d : Derivation K L L) (C : Divisor3 K L) (O : Subring L) (l : L) : Prop where
  ne : l ≠ 0
  generic2 : ∀ P, localizedCoordinateSubring W f (compositeValuationSubring W P) = O → P.ord2 l = -(C + ∑ j, point2 (Q j) : Divisor3 K L) P
  closed : ∀ b : GoodReductionData L W, b.1 ∈ residualTranscendenceLocus W f → b.localizedCoordinateSubring f = O → ∀ x δ, IsInducedResidueDerivation d x b.1 δ → b.1.reduce2 (l / d x) ≠ 0 ∧
    b.2.ord2 (b.1.reduce2 (l / d x)) = b.2.ord2 (δ b.2.u) - (if b ∈ ν.N then 1 else 0) - ∑ j, if ν.points9 j = b then 1 else 0

variable {a : W} {G h p : K[X][Y]} (c : LocalPlaneChartData f z b a G h) {d : Derivation K L L}
include c ν

theorem val_deriv_ratio_eq_uniformizer {P : Place2 K L} (e : localizedCoordinateSubring W f (compositeValuationSubring W P) = b.localizedCoordinateSubring f) :
    P.1 (d f / aevalAeval f z (derivative G)) = P.1 (d P.u) := by
  have l := closure_le_localRing ν.tr (branch_ring_above b) c.generator_mem_ring
  have f1 := (place_val_le_one_and_ev_mem ν.tr e (l generator_mem_integral_closure)).1
  have u : P.1 (aevalAeval f z h) = 1 := (place_val_le_one_and_ev_mem ν.tr e (c.eval_mem_local_ring ν.tr c.hmem)).1.antisymm (not_lt.1 fun i =>
    (val_lt_one_of_same_localRing ν.tr (placeRing_above W P) (branch_ring_above b) e (e ▸ c.eval_mem_local_ring ν.tr c.hmem) (placeRing_val_lt_one i)).ne c.hunit)
  have key (y) (hy : ∀ P : Place2 K L, P.1 f ≤ 1 → P.1 y ≤ 1) : aevalAeval f z h * y ∈ gen (⊤ : Subring K) {f, z} := by
    rcases eq_or_ne y 0 with rfl | hDerivTerm
    · simp
    obtain ⟨μ, hMuSpec, -, m⟩ := exists_scalar_normalizing_integral_element (W := W) ν.tr hDerivTerm hy
    have := mul_mem (gen_mono le_top le_rfl (c.denom _ m)) (algebraMap_mem_gen (Subring.mem_top μ))
    rwa [mul_assoc, div_mul_cancel₀ _ (by simpa)] at this
  refine generic2 c.eqn ν.tr d P f1 (place_val_le_one_and_ev_mem ν.tr e (l c.mem)).1 fun x hx => ?_
  have := finite_dimensional_over_parameter ν.tr
  obtain ⟨s, hs⟩ := exists_finite_local_generators ν.tr inferInstance
  have reg (q : L → K[X]) (P : Place2 K L) (i : P.1 f ≤ 1) : P.1 (∑ g ∈ s, aeval f (q g) * g) ≤ 1 :=
    P.1.map_sum_le fun g hg => (map_mul _ _ _).trans_le (mul_le_one' (valuation_aeval_le_one4 P i _) ((hs P i).1 g hg))
  obtain ⟨q, q', hSubGtOne, hSubEqOne⟩ := (hs P f1).2 x hx
  exact ⟨_, key _ (reg q'), by rw [map_mul, u, hSubGtOne, one_mul], by rw [mul_assoc, mul_comm _ x, hSubEqOne]; exact key _ (reg q)⟩

theorem residue_derivative_order (hd : d ≠ 0) (hb : b'.1 ∈ residualTranscendenceLocus W f) (e : b'.localizedCoordinateSubring f = b.localizedCoordinateSubring f) {δ} (D : IsInducedResidueDerivation d x b'.1 δ) :
    b'.1.reduce2 (aevalAeval f z (derivative G)) ≠ 0 ∧
      b'.2.ord2 (δ (b'.1.reduce2 f) / b'.1.reduce2 (aevalAeval f z (derivative G))) =
      b'.2.ord2 (δ b'.2.u) - if b' ∈ ν.N then 1 else 0 := by
  have hDerivNeZero := derivation_ne_zero_of_transcendental3 D.1 (transcendental_residue_of_label_symmetry hb)
  by_cases n : b ∈ ν.N
  · obtain ⟨h1, h2, h3⟩ := (hessian_unit_and_marked_fiber ν c hd n).2 b' hb e.symm
    have := order_eq_of_val_eq (deriv_uniformizer_ne_zero_and_val_eq D.1 _ h2).2
    rw [reduce_sub_algebraMap hb.1, map_sub, δ.map_algebraMap, sub_zero] at this
    exact ⟨(order_one_properties h1).1, by rw [order_div3 _ hDerivNeZero (order_one_properties h1).1, this, h1, if_pos h3]⟩
  · obtain rfl := only ν c.on n hb e
    have u := (branch_val_eq_one_iff.1 (valuation_partialX_eq_one ν c n)).2
    have k := congrArg b'.2.1 (eq_neg_of_add_eq_zero_left (residue_chain_rule_curve ν c hb D))
    rw [Valuation.map_neg, map_mul, map_mul, u, one_mul, (deriv_uniformizer_ne_zero_and_val_eq D.1 _ c.one).2] at k
    have hDerivTerm : b'.1.reduce2 (aevalAeval f z (derivative G)) ≠ 0 := fun i => hDerivNeZero (by rw [i] at k; simpa using k)
    refine ⟨hDerivTerm, ?_⟩
    rw [if_neg n, sub_zero]
    exact order_eq_of_val_eq (by rw [map_div₀, k, mul_div_cancel_left₀ _ (by simpa)])

theorem chart_differential_general (T : ν.HasSimpleMarkedFibersAndDivisor) (hd : d ≠ 0) {C : Divisor3 K L} (hC : IsDerivationDivisor d C) :
    IsLocalLogGenerator ν d C (b.localizedCoordinateSubring f) ((chart2 ν z b G h).chartRatio Q d) := by
  obtain ⟨hSubGtOne, hSubEqOne⟩ := chart_differential_orders (z := z) ν T c.on c.generator_mem_ring G h
  have el : (chart2 ν z b G h).chartRatio Q d = d f / aevalAeval f z (derivative G) / (chart2 ν z b G h).residualTerm Q :=
    (div_div _ _ _).symm
  rw [el]
  generalize (chart2 ν z b G h).residualTerm Q = ε at hSubGtOne hSubEqOne
  have ε0 : ε ≠ 0 := fun i => (hSubEqOne b c.on rfl).1 (i ▸ b.1.residue_zero)
  have hDivNeZero := div_ne_zero (derivation_ne_zero_of_transcendental3 hd ν.tr) (derivative_eval_ne_zero c.eqn ν.tr)
  refine ⟨div_ne_zero hDivNeZero ε0, fun P e => ?_, fun b' hb e x δ D => ?_⟩
  · rw [order_div3 _ hDivNeZero ε0, hSubGtOne P e, order_eq_of_val_eq (val_deriv_ratio_eq_uniformizer ν c e), Finsupp.add_apply, hC P]; ring
  · obtain ⟨hDerivTerm, h1⟩ := residue_derivative_order ν c hd hb e D
    obtain ⟨e0, h2⟩ := hSubEqOne b' hb e
    obtain ⟨f1, f2⟩ := D.2 f hb.1
    have hGenNeZero := b'.1.reduce_ne_zero_iff.1 hDerivTerm
    have n := div_ne_zero (derivation_ne_zero_of_transcendental3 D.1 (transcendental_residue_of_label_symmetry hb)) hDerivTerm
    rw [div_right_comm _ ε, div_right_comm _ _ (d x), b'.1.reduce_div (by rwa [← valuation_le_one_iff_mem, map_div₀, hGenNeZero, div_one, valuation_le_one_iff_mem])
      (b'.1.reduce_ne_zero_iff.1 e0), b'.1.reduce_div f1 hGenNeZero, f2, order_div3 _ n e0, h1, h2]
    exact ⟨div_ne_zero n e0, rfl⟩

end ArithmeticCore.Pipeline.LocalChartSelection
