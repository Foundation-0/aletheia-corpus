/- Reading edition
Relates a global derivation to residue derivations on components, and computes valuations
of partial derivatives of the plane equation at branches, including the nodal
second-derivative nonvanishing.
-/

import P.Arithmetic.P.PlaneEquationPartialUnits

noncomputable section
namespace ArithmeticCore.Pipeline.LocalChartSelection
open coordinateData.V IsLocalRing Polynomial IntermediateField Module PlaneChartConstruction
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]
  {W : ValuationSubring K} [H : ResidueFieldHypotheses W] {f x y z : L} {U U' : ValuationSubring L} {b b' : GoodReductionData L W} {V : ResidualTranscendentalValuation L W}
  {m : ℕ} {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q)

def IsInducedResidueDerivation (d : Derivation K L L) (x : L) (V : ResidualTranscendentalValuation L W) (δ : Derivation (ResidueField W) V.residueField4 V.residueField4) : Prop :=
  δ ≠ 0 ∧ ∀ y ∈ V.V, d y / d x ∈ V.V ∧ V.reduce2 (d y / d x) = δ (V.reduce2 y)

theorem exists_residue_derivation {d : Derivation K L L} (hd : d ≠ 0) (h : HasTranscendentalResidue K V.V x) :
    ∃ δ, δ (V.reduce2 x) = 1 ∧ IsInducedResidueDerivation d x V δ := by
  obtain ⟨δ, h1, h2⟩ := (H.h.derive K L W H.rat d hd V x h).2.2
  exact ⟨δ, h1, fun e => by simp [e] at h1, h2⟩

theorem only (hb : b.1 ∈ residualTranscendenceLocus W f) (n : b ∉ ν.N) (hb' : b'.1 ∈ residualTranscendenceLocus W f) (e : b'.localizedCoordinateSubring f = b.localizedCoordinateSubring f) : b' = b :=
  by_contra fun c => n (nodal_pair_unique ν hb hb' e.symm (Ne.symm c)).1

theorem place_val_le_one_and_ev_mem (hf : Transcendental K f) {P : Place2 K L} (e : localizedCoordinateSubring W f (compositeValuationSubring W P) = localizedCoordinateSubring W f U) (h : x ∈ localizedCoordinateSubring W f U) :
    P.1 x ≤ 1 ∧ P.ev x ∈ W := mem_placeRing_iff2.1 (mem_valuation_subring_of_mem_local_ring hf (placeRing_above W P) (e ▸ h))

theorem sub_ev_mem_and_lt_one (hf : Transcendental K f) (hr : f ∈ b.ring) {P : Place2 K L} (e : localizedCoordinateSubring W f (compositeValuationSubring W P) = b.localizedCoordinateSubring f)
    (h : x ∈ b.localizedCoordinateSubring f) : x - algebraMap K L (P.ev x) ∈ b.localizedCoordinateSubring f ∧ P.1 (x - algebraMap K L (P.ev x)) < 1 ∧
      b.ring.valuation (x - algebraMap K L (P.ev x)) < 1 := by
  obtain ⟨h1, h2⟩ := place_val_le_one_and_ev_mem hf e h
  have m := sub_mem h (closure_le_localRing hf (branch_ring_above b) hr (algebra_map_mem_integral_closure2 h2))
  exact ⟨m, P.valuation_sub_ev_lt_one h1, val_lt_one_of_same_localRing hf (placeRing_above W P) (branch_ring_above b) e (e ▸ m) (placeRing_val_lt_one (P.valuation_sub_ev_lt_one h1))⟩

theorem div_mem_local_ring_of_simple_zero (hb : b.1 ∈ residualTranscendenceLocus W f) (n : b ∉ ν.N) {P : Place2 K L} (e : localizedCoordinateSubring W f (compositeValuationSubring W P) = b.localizedCoordinateSubring f) {u : L}
    (hu : u ∈ b.localizedCoordinateSubring f) (o : b.2.ord2 (b.1.reduce2 u) = 1) (l : P.1 u < 1) (hx : x ∈ b.localizedCoordinateSubring f) (l' : P.1 x < 1) :
    x / u ∈ b.localizedCoordinateSubring f := by
  obtain ⟨hSubGtOne, hSubEqOne⟩ := ((H.h.residueGluingAndLifting K L W H.rat f m Q ν).2 b hb n P e).2 u hu o l
  refine H.h.locality K L W H.rat f ν.tr b.ring (branch_ring_above b) (branch_ring_not_symmetric b f) _ (fun b' h1 h2 => ?_) fun P' h => ?_
  · obtain rfl := only ν hb n h1 h2
    rw [← valuation_le_one_iff_mem, map_div₀, b'.1.reduce_ne_zero_iff.1 (order_one_properties o).1, div_one, valuation_le_one_iff_mem]
    exact (mem_ring_iff_mem_and_residue_le_one.1 (mem_valuation_subring_of_mem_local_ring ν.tr (branch_ring_above b') hx)).1
  · rcases (place_val_le_one_and_ev_mem ν.tr h hu).1.eq_or_lt with i | i
    · rw [map_div₀, i, div_one]; exact (place_val_le_one_and_ev_mem ν.tr h hx).1
    · obtain rfl := hSubEqOne P' h i
      exact val_div_uniformizer_le_one2 hSubGtOne l'

variable {a : W} {G h p : K[X][Y]} (c : LocalPlaneChartData f z b a G h) {d : Derivation K L L}
include c ν

theorem valuation_le_one_of_mem_gen (y : L) (hy : y ∈ gen W.toSubring {f, z}) : b.ring.valuation y ≤ 1 :=
  valuation_le_one_iff_mem.2 (mem_valuation_subring_of_mem_local_ring ν.tr (branch_ring_above b) (closure_le_localRing ν.tr (branch_ring_above b) c.generator_mem_ring (gen_pair_le_integral_closure c.mem hy)))

theorem clear (hx : x ∈ b.localizedCoordinateSubring f) :
    ∃ s ∈ gen W.toSubring {f, z}, b.ring.valuation s = 1 ∧ s * x ∈ gen W.toSubring {f, z} := by
  obtain ⟨s, h1, h2, h3⟩ := (mem_local_ring_iff_exists_denominator2 ν.tr (branch_ring_above b) c.generator_mem_ring).1 hx
  exact ⟨_, c.denom s h1, by rw [map_mul, c.hunit, h2, one_mul], mul_assoc _ s x ▸ c.denom _ h3⟩

theorem valuation_partialX_eq_one (n : b ∉ ν.N) : b.ring.valuation (aevalAeval f z (coeffDerivative5 G)) = 1 := by
  obtain ⟨P, e⟩ := (H.h.basisBounds K L W H.rat f ν.tr b.ring (branch_ring_above b) (branch_ring_not_symmetric b f)).2.1
  have l := closure_le_localRing ν.tr (branch_ring_above b) c.generator_mem_ring
  obtain ⟨f1, f2, hf1f2⟩ := sub_ev_mem_and_lt_one ν.tr c.generator_mem_ring e (l generator_mem_integral_closure)
  obtain ⟨hConstReduction, hProductReduction, hf12⟩ := sub_ev_mem_and_lt_one ν.tr c.generator_mem_ring e (l c.mem)
  have m := (place_val_le_one_and_ev_mem ν.tr e (l c.mem)).2
  have o : b.2.ord2 (b.1.reduce2 (z - algebraMap K L (P.ev z))) = 1 := by
    rw [residue_sub_eq_of_lt (a := ⟨_, m⟩) (a' := 0) (mem_component_of_mem_integral_closure ν.tr c.on c.mem) (branch_val_lt_one_iff.1 hf12).2
      (by simpa using (order_one_properties c.one).2.2)]
    simpa using c.one
  have z0 : z - algebraMap K L (P.ev z) ≠ 0 := fun i => (order_one_properties o).1 (i ▸ b.1.residue_zero)
  obtain ⟨s, s1, s2, hClearSpec⟩ := clear ν c (div_mem_local_ring_of_simple_zero ν c.on n e hConstReduction o hProductReduction f1 f2)
  exact partialX_val_one_of_factor c.eqn _ (valuation_le_one_of_mem_gen ν c) s1 hClearSpec (place_val_le_one_and_ev_mem ν.tr e (l generator_mem_integral_closure)).2 m s2 hf1f2 hf12 (by field_simp)

theorem eval_mem_component_ring (hV : V ∈ residualTranscendenceLocus W f) (hp : p ∈ bivariatePolynomialSubring W.toSubring) : aevalAeval f z p ∈ V.V :=
  mem_component_of_mem_integral_closure ν.tr hV (gen_pair_le_integral_closure c.mem (aeval_aeval_mem_gen hp))

theorem residue_derivation_chain_rule (hV : V ∈ residualTranscendenceLocus W f) {δ} (D : IsInducedResidueDerivation d x V δ) (hp : p ∈ bivariatePolynomialSubring W.toSubring) :
    δ (V.reduce2 (aevalAeval f z p)) = V.reduce2 (aevalAeval f z (coeffDerivative5 p)) * δ (V.reduce2 f) +
      V.reduce2 (aevalAeval f z (derivative p)) * δ (V.reduce2 z) := by
  obtain ⟨f1, f2⟩ := D.2 f hV.1
  obtain ⟨hConstReduction, hProductReduction⟩ := D.2 z (mem_component_of_mem_integral_closure ν.tr hV c.mem)
  have m1 := eval_mem_component_ring ν c hV (partial_x_mem hp)
  have hDerivMem := eval_mem_component_ring ν c hV (derivative_mem hp)
  rw [← (D.2 _ (eval_mem_component_ring ν c hV hp)).2, ← f2, ← hProductReduction, ← V.residue_mul2 m1 f1, ← V.residue_mul2 hDerivMem hConstReduction,
    ← V.residue_add2 (mul_mem m1 f1) (mul_mem hDerivMem hConstReduction), derivation_aeval_aeval2, add_div, mul_div_assoc, mul_div_assoc]

theorem residue_chain_rule_curve (hV : V ∈ residualTranscendenceLocus W f) {δ} (D : IsInducedResidueDerivation d x V δ) : V.reduce2 (aevalAeval f z (coeffDerivative5 G)) * δ (V.reduce2 f) +
    V.reduce2 (aevalAeval f z (derivative G)) * δ (V.reduce2 z) = 0 := by
  rw [← residue_derivation_chain_rule ν c hV D c.eqn.mem, aeval_aeval_relation_eq_zero c.eqn, V.residue_zero, map_zero]

variable (f z b) in
omit c ν in
def residueEval3 (p : K[X][Y]) : ResidueField W := b.2.ev (b.1.reduce2 (aevalAeval f z p))

theorem curveParamPoint_eq_zero_iff (hp : p ∈ bivariatePolynomialSubring W.toSubring) : residueEval3 f z b p = 0 ↔ b.ring.valuation (aevalAeval f z p) < 1 := by
  rw [residueEval3, b.2.ev_eq_zero_iff_lt_one (branch_residue_le_one ν.tr c.generator_mem_ring (gen_pair_le_integral_closure c.mem (aeval_aeval_mem_gen hp))), branch_val_lt_one_iff, and_iff_right (eval_mem_component_ring ν c c.on hp)]

theorem residue_eval_ne_zero_iff_valuation_eq_one (hp : p ∈ bivariatePolynomialSubring W.toSubring) : residueEval3 f z b p ≠ 0 ↔ b.ring.valuation (aevalAeval f z p) = 1 := by
  rw [Ne, curveParamPoint_eq_zero_iff ν c hp, not_lt, (valuation_le_one_of_mem_gen ν c _ (aeval_aeval_mem_gen hp)).ge_iff_eq]

theorem exists_tangent_slope (hd : d ≠ 0) (hb : b'.1 ∈ residualTranscendenceLocus W f) (e : b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f)
    (o : b'.2.ord2 (b'.1.reduce2 (f - algebraMap K L a)) = 1) : ∃ σ, (b'.2.ord2 (b'.1.reduce2 z) = 1 ↔ σ ≠ 0) ∧
    residueEval3 f z b (coeffDerivative5 G) + residueEval3 f z b (derivative G) * σ = 0 ∧ (residueEval3 f z b (derivative G) = 0 →
      residueEval3 f z b (coeffDerivative5 (coeffDerivative5 G)) + residueEval3 f z b (coeffDerivative5 (derivative G)) * σ +
        σ * (residueEval3 f z b (coeffDerivative5 (derivative G)) + residueEval3 f z b (derivative (derivative G)) * σ) = 0 ∧
      (residueEval3 f z b (coeffDerivative5 (derivative G)) + residueEval3 f z b (derivative (derivative G)) * σ ≠ 0 →
        b'.2.ord2 (b'.1.reduce2 (aevalAeval f z (derivative G))) = 1)) := by
  obtain ⟨δ, d1, D⟩ := exists_residue_derivation hd hb
  have r := mem_of_same_localRing ν.tr (branch_ring_above b) (branch_ring_above b') e c.generator_mem_ring
  have u : b'.2.1 (δ b'.2.u) = 1 := by
    rw [← (deriv_uniformizer_ne_zero_and_val_eq D.1 _ o).2, reduce_sub_algebraMap hb.1, map_sub, d1]; simp
  have le {y} (hy : b'.2.1 y ≤ 1) : b'.2.1 (δ y) ≤ 1 := (valuation_derivation_le_uniformizer δ _ hy).trans u.le
  have one {y} (hy : b'.2.1 y < 1) : b'.2.ord2 y = 1 ↔ b'.2.ev (δ y) ≠ 0 := by
    rw [order_one_iff_derivation_valuation_eq D.1 _ hy, u, Ne, b'.2.ev_eq_zero_iff_lt_one (le hy.le), not_lt, (le hy.le).ge_iff_eq]
  have reg {p} (hp : p ∈ bivariatePolynomialSubring W.toSubring) := branch_residue_le_one ν.tr r (gen_pair_le_integral_closure c.mem (aeval_aeval_mem_gen hp))
  have hEvalEq {p} (hp : p ∈ bivariatePolynomialSubring W.toSubring) : b'.2.ev (b'.1.reduce2 (aevalAeval f z p)) = residueEval3 f z b p :=
    (residue_ev_eq_of_local_ring_eq ν.tr c.generator_mem_ring e (c.eval_mem_local_ring ν.tr hp)).symm
  have hConstReduction := le (branch_residue_le_one ν.tr r c.mem)
  have mul {x y} (hx : b'.2.1 x ≤ 1) (hy : b'.2.1 y ≤ 1) : b'.2.1 (x * y) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hx hy
  have ch {p} (hp : p ∈ bivariatePolynomialSubring W.toSubring) : b'.2.ev (δ (b'.1.reduce2 (aevalAeval f z p))) =
      residueEval3 f z b (coeffDerivative5 p) + residueEval3 f z b (derivative p) * b'.2.ev (δ (b'.1.reduce2 z)) := by
    rw [residue_derivation_chain_rule ν c hb D hp, d1, mul_one, b'.2.ev_add (reg (partial_x_mem hp)) (mul (reg (derivative_mem hp)) hConstReduction),
      b'.2.ev_mul (reg (derivative_mem hp)) hConstReduction, hEvalEq (partial_x_mem hp), hEvalEq (derivative_mem hp)]
  have e0 : b'.2.ev 0 = 0 := b'.2.ev_eq_of_residue (by simp)
  have hEqnMem := partial_x_mem c.eqn.mem
  have hDerivEqn := derivative_mem c.eqn.mem
  refine ⟨b'.2.ev (δ (b'.1.reduce2 z)), one (branch_val_lt_one_iff.1 (val_lt_one_of_same_localRing ν.tr (branch_ring_above b) (branch_ring_above b') e
    (closure_le_localRing ν.tr (branch_ring_above b) c.generator_mem_ring c.mem) c.val_coordinate_lt_one)).2, ?_, fun hDerivTerm => ⟨?_, fun n => ?_⟩⟩
  · rw [← ch c.eqn.mem, aeval_aeval_relation_eq_zero c.eqn, b'.1.residue_zero, map_zero, e0]
  · have := congrArg (fun y => b'.2.ev (δ y)) (residue_chain_rule_curve ν c hb D)
    simp only [d1, mul_one, map_add, δ.leibniz, smul_eq_mul, map_zero, e0] at this
    rwa [b'.2.ev_add (le (reg hEqnMem)) (b'.2.1.map_add_le (mul (reg hDerivEqn) (le hConstReduction)) (mul hConstReduction (le (reg hDerivEqn)))),
      b'.2.ev_add (mul (reg hDerivEqn) (le hConstReduction)) (mul hConstReduction (le (reg hDerivEqn))), b'.2.ev_mul (reg hDerivEqn) (le hConstReduction),
      b'.2.ev_mul hConstReduction (le (reg hDerivEqn)), hEvalEq hDerivEqn, hDerivTerm, zero_mul, zero_add, ch hEqnMem, ch hDerivEqn, derivative_partialX_comm] at this
  · rwa [one ((b'.2.ev_eq_zero_iff_lt_one (reg hDerivEqn)).1 ((hEvalEq hDerivEqn).trans hDerivTerm)), ch hDerivEqn]

theorem valuation_derivative_eq_one2 (hd : d ≠ 0) (n : b ∉ ν.N) (o : b.2.ord2 (b.1.reduce2 (f - algebraMap K L a)) = 1) :
    b.ring.valuation (aevalAeval f z (derivative G)) = 1 := by
  obtain ⟨σ, -, k, -⟩ := exists_tangent_slope ν c hd c.on rfl o
  exact (residue_eval_ne_zero_iff_valuation_eq_one ν c (derivative_mem c.eqn.mem)).1 fun e => (residue_eval_ne_zero_iff_valuation_eq_one ν c (partial_x_mem c.eqn.mem)).2 (valuation_partialX_eq_one ν c n) (by
    simpa [e] using k)

theorem second_derivative_ne_zero (o : b.2.ord2 (b.1.reduce2 (f - algebraMap K L a)) = 1) (hDerivTerm : residueEval3 f z b (derivative G) = 0) :
    residueEval3 f z b (derivative (derivative G)) ≠ 0 := by
  have m := sub_mem c.mem (one_mem _)
  obtain ⟨u, hu, μ, hμ, r, hr, e⟩ := exists_division_mod_maximal_ideal ν a (mul_mem (mul_mem m c.mem) c.mem) fun b' hSubGtOne hSubEqOne => by
    have k := mem_ring_of_sub_lt_one hSubEqOne
    have hConstReduction := branch_residue_le_one ν.tr k c.mem
    have hProductReduction := branch_residue_le_one ν.tr k m
    rw [b'.1.residue_mul2 (mem_component_of_mem_integral_closure ν.tr hSubGtOne (mul_mem m c.mem)) (mem_component_of_mem_integral_closure ν.tr hSubGtOne c.mem),
      b'.1.residue_mul2 (mem_component_of_mem_integral_closure ν.tr hSubGtOne m) (mem_component_of_mem_integral_closure ν.tr hSubGtOne c.mem), map_mul, map_mul]
    by_cases i : b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f
    · rcases eq_or_ne b' b with rfl | ne
      · rw [(order_one_properties o).2.1, ← (order_one_properties c.one).2.1]
        exact mul_lt_of_lt_one_left (by simpa [zero_lt_iff] using (order_one_properties c.one).1)
          ((mul_le_of_le_one_left' hProductReduction).trans_lt (order_one_properties c.one).2.2)
      · exact (mul_le_of_le_one_left' (mul_le_one' hProductReduction hConstReduction)).trans_lt (c.two b' hSubGtOne ne i).1
    · rw [c.unit' hSubGtOne hSubEqOne i, mul_one, mul_one, b'.1.reduce_sub5 (mem_component_of_mem_integral_closure ν.tr hSubGtOne c.mem) (one_mem _), b'.1.reduce_one4]
      exact c.unit b' hSubGtOne hSubEqOne i
  have two : b.ring.valuation 2 = 1 := branch_val_eq_one_iff.2 ⟨ofNat_mem _ 2, by
    rw [← one_add_one_eq_two, b.1.residue_add2 (one_mem _) (one_mem _), b.1.reduce_one4, one_add_one_eq_two,
      ← map_ofNat (algebraMap (ResidueField W) _)]
    exact b.2.2.2 _ two_ne_zero⟩
  refine (residue_eval_ne_zero_iff_valuation_eq_one ν c (derivative_mem (derivative_mem c.eqn.mem))).2 (second_derivative_val_one_of_node c.eqn _ (valuation_le_one_of_mem_gen ν c) (c.denom _ m) (c.denom _ hu)
    (c.denom _ hr) a.2 μ.2 ?_ c.lt c.val_coordinate_lt_one ((valuation_algebra_map_lt_one_iff2 (branch_ring_above b)).2 hμ) (by linear_combination aevalAeval f z h * e)
    ((curveParamPoint_eq_zero_iff ν c (derivative_mem c.eqn.mem)).1 hDerivTerm))
  rw [map_mul, map_mul, two, c.hunit, Valuation.map_sub_swap, Valuation.map_one_sub_of_lt _ c.val_coordinate_lt_one, mul_one, mul_one]

theorem hessian_unit_and_marked_fiber (hd : d ≠ 0) (n : b ∈ ν.N) : b.ring.valuation (aevalAeval f z (hessianDet G)) = 1 ∧ ∀ b' : GoodReductionData L W,
    b'.1 ∈ residualTranscendenceLocus W f → b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f → b'.2.ord2 (b'.1.reduce2 (aevalAeval f z (derivative G))) = 1 ∧
      b'.2.ord2 (b'.1.reduce2 (f - algebraMap K L a)) = 1 ∧ b' ∈ ν.N := by
  obtain ⟨b₂, n₂, ne, e⟩ := ν.pair b n
  obtain ⟨l, o₂, o⟩ := c.two b₂ (ν.on _ n₂) ne e.symm
  obtain ⟨σ, s0, s1, s2⟩ := exists_tangent_slope ν c hd c.on rfl o
  obtain ⟨τ, t0, t1, t2⟩ := exists_tangent_slope ν c hd (ν.on _ n₂) e.symm o₂
  replace s0 := s0.1 c.one
  obtain rfl : τ = 0 := by_contra fun i => l.ne ((order_one_properties (t0.2 i)).2.1.trans (order_one_properties o₂).2.1.symm)
  have hDerivTerm : residueEval3 f z b (derivative G) = 0 := mul_right_cancel₀ s0 (by linear_combination s1 - t1)
  obtain ⟨s2, hClearSpec⟩ := s2 hDerivTerm
  obtain ⟨t2, hTwo⟩ := t2 hDerivTerm
  have hTrans := second_derivative_ne_zero ν c o hDerivTerm
  have hPartialZero : residueEval3 f z b (coeffDerivative5 (coeffDerivative5 G)) = 0 := by simpa using t2
  have k : residueEval3 f z b (coeffDerivative5 (derivative G)) + residueEval3 f z b (derivative (derivative G)) * σ = -residueEval3 f z b (coeffDerivative5 (derivative G)) :=
    mul_right_cancel₀ s0 (by linear_combination s2 - hPartialZero)
  have hPartialNe : residueEval3 f z b (coeffDerivative5 (derivative G)) ≠ 0 := fun i => mul_ne_zero hTrans s0 (by simpa [i] using k)
  refine ⟨?_, fun b' h1 h2 => ?_⟩
  · have u := (residue_eval_ne_zero_iff_valuation_eq_one ν c (partial_x_mem (derivative_mem c.eqn.mem))).1 hPartialNe
    have := small _ (valuation_le_one_of_mem_gen ν c) ((curveParamPoint_eq_zero_iff ν c (partial_x_mem (partial_x_mem c.eqn.mem))).1 hPartialZero) (derivative_mem (derivative_mem c.eqn.mem))
    rw [hessianDet, map_sub, map_mul, map_pow, Valuation.map_sub_eq_of_lt_right _ (by rwa [map_pow, u, one_pow]), map_pow, u,
      one_pow]
  · rcases (nodal_pair_unique ν c.on (ν.on _ n₂) e.symm ne.symm).2 b' h1 h2 with rfl | rfl
    · exact ⟨hClearSpec (k ▸ neg_ne_zero.2 hPartialNe), o, n⟩
    · exact ⟨hTwo (by simpa using hPartialNe), o₂, n₂⟩

end ArithmeticCore.Pipeline.LocalChartSelection
