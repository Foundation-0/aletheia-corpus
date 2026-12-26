/- Reading edition
Refines plane curve charts at non-generic valuation rings above a base valuation subring
to ensure goodness and invertibility of a prescribed differential ratio in the chart ring.
-/

import P.Arithmetic.C.ChartDifferentialOrders

noncomputable section
namespace ArithmeticCore.Pipeline.LocalChartSelection
open coordinateData.V IsLocalRing Polynomial IntermediateField Module PlaneChartConstruction
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]
  {W : ValuationSubring K} [H : ResidueFieldHypotheses W] {f x y z : L} {U U' : ValuationSubring L} {b b' : GoodReductionData L W} {V : ResidualTranscendentalValuation L W}
  {m : ℕ} {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q)

theorem IsLocalLogGenerator.valuation_div_derivation_eq_one {d : Derivation K L L} {C : Divisor3 K L} {O : Subring L} {l : L} (g : IsLocalLogGenerator ν d C O l) (hd : d ≠ 0)
    (hb : b.1 ∈ residualTranscendenceLocus W f) (e : b.localizedCoordinateSubring f = O) : b.1.V.valuation (l / d f) = 1 := by
  obtain ⟨δ, -, D⟩ := exists_residue_derivation hd hb
  exact b.1.reduce_ne_zero_iff.1 (g.closed b hb e f δ D).1

theorem IsLocalLogGenerator.is_subring_unit_div_pow {d : Derivation K L L} {C : Divisor3 K L} {l η : L} {k : ℕ} (g : IsLocalLogGenerator ν d C (b.localizedCoordinateSubring f) l) (hd : d ≠ 0)
    (hb : b.1 ∈ residualTranscendenceLocus W f) (hr : f ∈ b.ring) (hη : IsNormalizedDifferentialPower W d k (C + ∑ j, point2 (Q j)) f η) :
    IsSubringUnit (b.localizedCoordinateSubring f) (η / l ^ k) := by
  have hEtaNe : η ≠ 0 := fun i => by simpa [i] using hη.1 _ hb
  have n := div_ne_zero hEtaNe (pow_ne_zero k g.ne)
  have hSubGtOne (b' : GoodReductionData L W) (h1 : b'.1 ∈ residualTranscendenceLocus W f) (h2 : b'.localizedCoordinateSubring f = b.localizedCoordinateSubring f) : b'.1.V.valuation (η / l ^ k) = 1 := by
    rw [← div_div_div_cancel_right₀ (pow_ne_zero k (derivation_ne_zero_of_transcendental3 hd ν.tr)), ← div_pow, map_div₀, map_pow, hη.1 _ h1,
      g.valuation_div_derivation_eq_one ν hd h1 h2, one_pow, div_one]
  have hSubEqOne (P : Place2 K L) (e : localizedCoordinateSubring W f (compositeValuationSubring W P) = b.localizedCoordinateSubring f) : P.1 (η / l ^ k) = 1 := by
    rw [P.v_eq_sum_V n, order_div3 _ hEtaNe (pow_ne_zero k g.ne), ← zpow_natCast, P.order_zpow2, g.generic2 P e,
      hη.2 P (place_val_le_one_and_ev_mem ν.tr e (closure_le_localRing ν.tr (branch_ring_above b) hr generator_mem_integral_closure)).1, Finsupp.smul_apply, nsmul_eq_mul,
      mul_neg, sub_self, neg_zero, WithZero.exp_zero]
  have loc := H.h.locality K L W H.rat f ν.tr b.ring (branch_ring_above b) (branch_ring_not_symmetric b f)
  exact ⟨n, loc _ (fun b' h1 h2 => valuation_le_one_iff_mem.1 (hSubGtOne b' h1 h2).le) fun P e => (hSubEqOne P e).le,
    loc _ (fun b' h1 h2 => valuation_le_one_iff_mem.1 (by rw [map_inv₀, hSubGtOne b' h1 h2, inv_one])) fun P e => by
      rw [map_inv₀, hSubEqOne P e, inv_one]⟩

variable {a : W} {G h p : K[X][Y]} (c : LocalPlaneChartData f z b a G h) {d : Derivation K L L}
include c ν

theorem exists_chart_containing_finite_set {S : Set L} (hS : S.Finite) : ∃ h', LocalPlaneChartData f z b a G h' ∧
    ∀ x ∈ S, x ∈ b.localizedCoordinateSubring f → x ∈ gen W.toSubring {f, z, (aevalAeval f z h')⁻¹} := by
  have : ∃ s ∈ gen W.toSubring {f, z}, b.ring.valuation s = 1 ∧
      ∀ x ∈ S, x ∈ b.localizedCoordinateSubring f → s * x ∈ gen W.toSubring {f, z} := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨1, one_mem _, map_one _, by simp⟩
    | @insert y S _ _ ih =>
      obtain ⟨s, h1, h2, h3⟩ := ih
      by_cases i : y ∈ b.localizedCoordinateSubring f
      · obtain ⟨t, hSubGtOne, hSubEqOne, hTSpec⟩ := clear ν c i
        refine ⟨s * t, mul_mem h1 hSubGtOne, by rw [map_mul, h2, hSubEqOne, one_mul], ?_⟩
        rintro x (rfl | hx) j
        · exact mul_assoc s t x ▸ mul_mem h1 hTSpec
        · exact mul_right_comm s x t ▸ mul_mem (h3 x hx j) hSubGtOne
      · refine ⟨s, h1, h2, ?_⟩
        rintro x (rfl | hx) j
        exacts [(i j).elim, h3 x hx j]
  obtain ⟨s, h1, h2, h3⟩ := this
  obtain ⟨p, hp, rfl⟩ := exists_aeval_aeval_eq_of_mem_gen h1
  have c' : LocalPlaneChartData f z b a G (p * h) := ⟨c.toIsSeparatingUniformizer, c.eqn, mul_mem hp c.hmem,
    by rw [map_mul, map_mul, h2, c.hunit, one_mul], fun x hx => by
      rw [map_mul, mul_assoc]; exact mul_mem h1 (c.denom x hx)⟩
  refine ⟨_, c', fun x i j => ?_⟩
  have := mul_mem (mem_gen_of_mem (s := {f, z, (aevalAeval f z (p * h))⁻¹}) (x := (aevalAeval f z (p * h))⁻¹) (by simp))
    (gen_mono le_rfl (by simp [Set.insert_subset_iff]) (mul_mem (h3 x i j) (aeval_aeval_mem_gen c.hmem)))
  rwa [mul_right_comm _ x, ← map_mul, inv_mul_cancel_left₀ c'.aeval_aeval_denominator_ne_zero] at this

theorem exists_chart_preserving_unit (T : ν.HasSimpleMarkedFibersAndDivisor) (hd : d ≠ 0) {w : L} (hw : IsSubringUnit (b.localizedCoordinateSubring f) w) : ∃ h', LocalPlaneChartData f z b a G h' ∧
    (chart2 ν z b G h').Good W.toSubring Q ∧ IsSubringUnit ((chart2 ν z b G h').ring W.toSubring) w := by
  have (j : Fin m) : ∃ x, ν.points9 j ≠ b → x ∈ b.localizedCoordinateSubring f ∧ 1 < (Q j).1 x := by
    by_contra! i
    exact (i 0).1 (marked_eq_of_same_ring ν c.on (((H.h.basisBounds K L W H.rat f ν.tr b.ring (branch_ring_above b) (branch_ring_not_symmetric b f)).2.2.2 (Q j)
      fun x hx => (i x).2 hx).symm.trans (ν.centre j).symm))
  choose pole hp using this
  obtain ⟨h', c', k⟩ := exists_chart_containing_finite_set ν c (S := ({w, w⁻¹} ∪ (fun p => (aevalAeval f z p)⁻¹) '' {coeffDerivative5 G, derivative G, hessianDet G}) ∪
    (Set.range pole ∪ Set.range fun j => (z - algebraMap K L ((Q j).ev z)) / (f - algebraMap K L ((Q j).ev f))))
    (Set.toFinite _)
  have unit {p} (hp : p ∈ bivariatePolynomialSubring W.toSubring) (i : p ∈ ({coeffDerivative5 G, derivative G, hessianDet G} : Set K[X][Y]))
      (u : b.ring.valuation (aevalAeval f z p) = 1) :
      IsSubringUnit (gen W.toSubring {f, z, (aevalAeval f z h')⁻¹}) (aevalAeval f z p) :=
    ⟨fun e => by simp [e] at u, c'.integral_closure_le_gen_inv (gen_pair_le_integral_closure c.mem (aeval_aeval_mem_gen hp)),
      k _ (.inl (.inr ⟨p, i, rfl⟩)) (inv_mem_local_ring_of_valuation_eq_one ν.tr (branch_ring_above b) (c.eval_mem_local_ring ν.tr hp) u)⟩
  refine ⟨h', c', ⟨ν.tr, c.eqn.monic, c.eqn.degree, aeval_aeval_relation_eq_zero c.eqn, c.eqn.top,
    fun i j => ⟨mem_coeffRing_iff.1 c.eqn.mem i j, mem_coeffRing_iff.1 c'.hmem i j⟩, c'.aeval_aeval_denominator_ne_zero, ?_, fun j n => ?_, fun j e => ?_⟩,
    hw.1, k _ (by simp) hw.2.1, k _ (by simp) hw.2.2⟩
  · by_cases n : b ∈ ν.N
    · exact ⟨_, .inr (.inr rfl), unit (hessian_det_mem c.eqn.mem) (.inr (.inr rfl)) (hessian_unit_and_marked_fiber ν c hd n).1⟩
    · exact ⟨_, .inl rfl, unit (partial_x_mem c.eqn.mem) (.inl rfl) (valuation_partialX_eq_one ν c n)⟩
  · obtain ⟨h1, h2⟩ := hp j fun e => n ((chart_marked_eq_some_iff ν).2 e)
    by_contra! i
    refine h2.not_ge ((gen_le_iff (C := (Q j).1.valuationSubring.toSubring)).2 ⟨fun a _ => valuation_constant_le_one _ a, ?_⟩
      (k _ (.inr (.inl ⟨j, rfl⟩)) h1))
    rintro _ (rfl | rfl | rfl)
    exacts [i.1, ((mem_integral_closure_iff_valuation_bounds ν.tr).1 c.mem).1 _ i.1, (map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ i.2)]
  · have i := (chart_marked_eq_some_iff ν).1 e
    have n : b ∉ ν.N := i ▸ ν.off j
    obtain ⟨h1, h2, h3, h4⟩ := marked_place_properties ν T c.generator_mem_ring i
    obtain ⟨hSurvives, hSurvivesSpec, -⟩ := sub_ev_mem_and_lt_one ν.tr c.generator_mem_ring h1 (closure_le_localRing ν.tr (branch_ring_above b) c.generator_mem_ring c.mem)
    refine ⟨unit (derivative_mem c.eqn.mem) (.inr (.inl rfl)) (valuation_derivative_eq_one2 ν c hd n (order_reduce_sub_eq_one ν T (.inr ⟨j, i⟩) c.on c.lt)),
      fun y hy => place_val_le_one_and_ev_mem ν.tr h1 (c'.chart_ring_le_local_ring ν.tr (mem_gen_of_mem hy)), ?_⟩
    rw [GaussianRayAgreement.residualTerm, e]
    exact k _ (.inr (.inr ⟨j, rfl⟩)) (div_mem_local_ring_of_simple_zero ν c.on n h1 h2 h4 h3 hSurvives hSurvivesSpec)

omit c

theorem exists_chart_data_at_local_ring (T : ν.HasSimpleMarkedFibersAndDivisor) (hU : LiesOver3 W U) (s : ¬ HasTranscendentalResidue K U f) (hr : f ∈ U) :
    ∃ (b : GoodReductionData L W) (z : L) (a : W) (G h : K[X][Y]), LocalPlaneChartData f z b a G h ∧ b.localizedCoordinateSubring f = localizedCoordinateSubring W f U := by
  obtain ⟨b, hb, e⟩ := (H.h.basisBounds K L W H.rat f ν.tr U hU s).1
  obtain ⟨z, a, G, h, c⟩ := exists_local_plane_chart_data ν hb (mem_of_same_localRing ν.tr hU (branch_ring_above b) e.symm hr) fun b' n _ =>
    (T.1 b' (.inl n)).imp fun a i => ⟨(W.valuation_le_one_iff _).1 i.1.le, i.2⟩
  exact ⟨b, z, a, G, h, c, e⟩

theorem exists_good_chart_with_unit_ratio (T : ν.HasSimpleMarkedFibersAndDivisor) (hd : d ≠ 0) {C : Divisor3 K L} (hC : IsDerivationDivisor d C) {k : ℕ} {η : L}
    (hη : IsNormalizedDifferentialPower W d k (C + ∑ j, point2 (Q j)) f η) (hU : LiesOver3 W U) (s : ¬ HasTranscendentalResidue K U f) (hr : f ∈ U) :
    ∃ c : GaussianRayAgreement K L m, c.φ = f ∧ c.IsChartAtValuation W U ∧ c.Good W.toSubring Q ∧
      IsSubringUnit (c.ring W.toSubring) (η / c.chartRatio Q d ^ k) := by
  obtain ⟨b, z, a, G, h, c, e⟩ := exists_chart_data_at_local_ring ν T hU s hr
  obtain ⟨h', c', hSubGtOne, hSubEqOne⟩ := exists_chart_preserving_unit ν c T hd ((chart_differential_general ν c T hd hC).is_subring_unit_div_pow ν hd c.on c.generator_mem_ring hη)
  exact ⟨chart2 ν z b G h', rfl, ⟨c.mem, c'.integral_closure_le_gen_inv, fun _ i => mem_valuation_subring_of_mem_local_ring ν.tr hU (e ▸ c'.chart_ring_le_local_ring ν.tr i)⟩, hSubGtOne, hSubEqOne⟩

end ArithmeticCore.Pipeline.LocalChartSelection
