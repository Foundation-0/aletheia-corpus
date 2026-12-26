/- Reading edition
Defines integral plane equation and local plane chart data structures, constructs them at
branches satisfying simple nodal-parameter conditions, and shows the localized chart ring
traps the integral closure inside the local ring.
-/

import P.Arithmetic.N.NodalBranchCoordinatePairs
import P.Arithmetic.P.PartialXDerivativeCalculus

noncomputable section
namespace ArithmeticCore.Pipeline.PlaneChartConstruction
open coordinateData.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]
  {W : ValuationSubring K} [H : ResidueFieldHypotheses W] {f x y z : L} {U U' : ValuationSubring L} {b b' : GoodReductionData L W} {V : ResidualTranscendentalValuation L W}
  {m : ℕ} {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q)

theorem gen_pair_le_integral_closure (hz : z ∈ hScaleBound10 W.toSubring f) : gen W.toSubring {f, z} ≤ hScaleBound10 W.toSubring f :=
  gen_le_iff.2 ⟨fun _ => algebra_map_mem_integral_closure2, by rintro _ (rfl | rfl); exacts [generator_mem_integral_closure, hz]⟩

include ν in
theorem IsSeparatingUniformizer.exists_unit_conductor_element {a : W} (c : IsSeparatingUniformizer f z b a) : ∃ r ∈ gen W.toSubring {f, z}, b.ring.valuation r = 1 ∧
    ∀ x ∈ hScaleBound10 W.toSubring f, r * x ∈ gen W.toSubring {f, z} := by
  obtain ⟨s, h1, h2⟩ := H.h.finite K L W H.rat f ν.tr
  set A := gen W.toSubring {f, z}
  have AB : A ≤ hScaleBound10 W.toSubring f := gen_pair_le_integral_closure c.mem
  have hALe : A ≤ b.ring.toSubring := fun x hx => mem_valuation_subring_of_mem_local_ring ν.tr (branch_ring_above b) (closure_le_localRing ν.tr (branch_ring_above b) c.generator_mem_ring (AB hx))
  have sp (x) : x ∈ Submodule.span A (s : Set L) ↔ x ∈ hScaleBound10 W.toSubring f := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · induction h using Submodule.span_induction with
      | mem x h => exact h1 h
      | zero => exact zero_mem _
      | add _ _ _ _ h h' => exact add_mem h h'
      | smul a _ _ h => exact mul_mem (AB a.2) h
    · have := h2 x h
      clear h
      induction this using Submodule.span_induction with
      | mem x h => exact Submodule.subset_span h
      | zero => exact zero_mem _
      | add _ _ _ _ h h' => exact add_mem h h'
      | smul a _ _ h => exact Submodule.smul_mem _ (⟨a, gen_mono le_rfl (by simp) a.2⟩ : A) h
  let I : Ideal A := (maximalIdeal b.ring).comap (Subring.inclusion hALe)
  have hI (y : A) : y ∈ I ↔ b.ring.valuation (y : L) < 1 := b.ring.valuation_lt_one_iff ⟨y, hALe y.2⟩
  have mul {y x : L} (hy : y ∈ A) (l : b.ring.valuation y < 1) (hx : x ∈ hScaleBound10 W.toSubring f) :
      y * x ∈ I • Submodule.span A (s : Set L) := Submodule.smul_mem_smul ((hI ⟨y, hy⟩).2 l) ((sp x).2 hx)
  obtain ⟨r, hSubOneMem, hSmulLe⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := I) (N := 1)
    (N' := Submodule.span A (s : Set L)) ⟨s, rfl⟩ le_rfl fun x hx => by
      obtain ⟨c₀, μ, hμ, u, hu, v, hvSpec, r, hr, rfl⟩ := c.split ν ((sp x).1 hx)
      exact Submodule.add_mem_sup (Submodule.mem_one.2 ⟨⟨_, algebraMap_mem_gen c₀.2⟩, rfl⟩) (add_mem (add_mem
        (mul (sub_mem (mem_gen_of_mem (by simp)) (algebraMap_mem_gen a.2)) c.lt hu) (mul (mem_gen_of_mem (by simp)) c.val_coordinate_lt_one hvSpec))
        (mul (algebraMap_mem_gen μ.2) ((valuation_algebra_map_lt_one_iff2 (branch_ring_above b)).2 hμ) hr))
  refine ⟨r, r.2, by simpa using b.ring.valuation.map_eq_of_sub_lt (x := 1) (by simpa using (hI _).1 hSubOneMem),
    fun x hx => ?_⟩
  obtain ⟨y, e⟩ := Submodule.mem_one.1 (hSmulLe (Submodule.smul_mem_pointwise_smul x r _ ((sp x).2 hx)))
  exact (show (y : L) = r * x from e) ▸ y.2

theorem adjoin_pair_eq_top_of_conductor (hf : Transcendental K f) {r : L} (hrNeZero3 : r ≠ 0)
    (h : ∀ x ∈ hScaleBound10 W.toSubring f, r * x ∈ gen W.toSubring {f, z}) : K⟮f, z⟯ = ⊤ := by
  obtain ⟨-, ⟨V, hV⟩, -, -, -, -, -, k, -⟩ := H.h.closure K L W H.rat f hf
  have le : gen W.toSubring {f, z} ≤ K⟮f, z⟯.toSubring :=
    gen_le_iff.2 ⟨fun a _ => IntermediateField.algebraMap_mem _ a, subset_adjoin _ _⟩
  have (x) (hx : x ∈ V.V) : x ∈ K⟮f, z⟯ := by
    obtain ⟨s, h1, h2, h3⟩ := k V hV x hx
    have s0 : s ≠ 0 := fun e => by simp [e] at h2
    have : r * (s * x) / (r * s) ∈ K⟮f, z⟯ := div_mem (le (h _ h3)) (le (h _ h1))
    rwa [mul_div_mul_left _ _ hrNeZero3, mul_div_cancel_left₀ _ s0] at this
  exact eq_top_iff.2 fun x _ => (V.V.mem_or_inv_mem x).elim (this x) fun e => inv_mem_iff.1 (this _ e)

variable (f z) in
structure hasMonicRelation (R : Subring K) (G : K[X][Y]) : Prop where
  mem : G ∈ bivariatePolynomialSubring R
  monic : G.Monic
  degree : G.natDegree = finrank K⟮f⟯ L
  ker : ∀ p, aevalAeval f z p = 0 ↔ G ∣ p
  top : K⟮f, z⟯ = ⊤

theorem exists_defining_polynomial (hf : Transcendental K f) (hz : z ∈ hScaleBound10 W.toSubring f) (top : K⟮f, z⟯ = ⊤) :
    ∃ G, hasMonicRelation f z W.toSubring G := by
  have := finite_dimensional_over_parameter hf
  let ψ : K[X] →+* K⟮f⟯ := (aeval (AdjoinSimple.gen K f)).toRingHom
  have hψ (p) : (ψ p : L) = aeval f p := (aeval_algHom_apply K⟮f⟯.val _ p).symm
  have inj : Function.Injective ψ := fun p q e => transcendental_iff_injective.1 hf (by rw [← hψ, ← hψ, e])
  have int : IsIntegral K⟮f⟯ z := .of_finite _ _
  have val (p : K[X][Y]) : aevalAeval f z p = aeval z (p.map ψ) := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, ha, hb, Polynomial.map_add, map_add]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial, ← hψ]
  have key (i) : ∃ p : K[X], (∀ j, p.coeff j ∈ W) ∧ ψ p = (minpoly K⟮f⟯ z).coeff i := by
    obtain ⟨q, hqMem, hqEq⟩ := hz
    have le : gen W.toSubring {f} ≤ K⟮f⟯.toSubring :=
      gen_le_iff.2 ⟨fun a _ => IntermediateField.algebraMap_mem _ a, subset_adjoin _ _⟩
    let ι : gen W.toSubring {f} →+* K⟮f⟯ := Subring.inclusion le
    have d := Polynomial.map_dvd (algebraMap K⟮f⟯ L) (minpoly.dvd K⟮f⟯ z (p := q.map ι) (by
      rw [aeval_def, eval₂_map]; exact hqEq))
    rw [Polynomial.map_map] at d
    obtain ⟨y, e⟩ := (lifts_iff_coeff_lifts _).1 (integralClosure.mem_lifts_of_monic_of_dvd_map L hqMem
      ((minpoly.monic int).map _) d) i
    rw [coeff_map] at e
    obtain ⟨p, p1, p2⟩ := (H.h.closure K L W H.rat f hf).2.2.2.2.2.1 (y : L) y.2
    rw [HasPolynomialTrace, show (y : L) = _ from e, Algebra.trace_algebraMap, ← hψ, Subtype.coe_inj, nsmul_eq_mul] at p1
    have n0 : (finrank K⟮f⟯ L : K⟮f⟯) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
    refine ⟨C (finrank K⟮f⟯ L : K)⁻¹ * p, fun j => ?_, ?_⟩
    · rw [coeff_C_mul]
      exact mul_mem (by simpa using H.rat (finrank K⟮f⟯ L : ℚ)⁻¹) (p2 j)
    · rw [map_mul, ← p1]
      simp [ψ, n0]
  obtain ⟨G, e⟩ := (lifts_iff_coeff_lifts (f := ψ) _).2 fun i => (key i).imp fun _ h => h.2
  replace e : G.map ψ = minpoly K⟮f⟯ z := e
  have hGMonic : G.Monic := inj.monic_map_iff.2 (e ▸ minpoly.monic int)
  refine ⟨G, mem_coeffRing_iff.2 fun i j => ?_, hGMonic, ?_, fun p => ?_, top⟩
  · obtain ⟨p, p1, p2⟩ := key i
    rw [← e, coeff_map] at p2
    exact inj p2 ▸ p1 j
  · rw [← natDegree_map_eq_of_injective inj, e, ← Field.primitive_element_iff_minpoly_natDegree_eq,
      ← restrictScalars_eq_top_iff (K := K), adjoin_simple_adjoin_simple, top]
  · rw [val, ← map_dvd_map ψ inj hGMonic, e, minpoly.dvd_iff]

variable (f z b) in
structure LocalPlaneChartData (a : W) (G h : K[X][Y]) : Prop extends IsSeparatingUniformizer f z b a where
  eqn : hasMonicRelation f z W.toSubring G
  hmem : h ∈ bivariatePolynomialSubring W.toSubring
  hunit : b.ring.valuation (aevalAeval f z h) = 1
  denom : ∀ x ∈ hScaleBound10 W.toSubring f, aevalAeval f z h * x ∈ gen W.toSubring {f, z}

theorem exists_local_plane_chart_data (hb : b.1 ∈ residualTranscendenceLocus W f) (hr : f ∈ b.ring)
    (hN : ∀ b' ∈ ν.N, b'.localizedCoordinateSubring f = b.localizedCoordinateSubring f → ∃ a ∈ W, b'.2.ord2 (b'.1.reduce2 (f - algebraMap K L a)) = 1) :
    ∃ z a G h, LocalPlaneChartData f z b a G h := by
  obtain ⟨z, a, c⟩ := exists_separating_uniformizer ν hb hr hN
  obtain ⟨r, r1, r2, hrSpec⟩ := c.exists_unit_conductor_element ν
  obtain ⟨G, hG⟩ := exists_defining_polynomial ν.tr c.mem (adjoin_pair_eq_top_of_conductor ν.tr (fun e => by simp [e] at r2) hrSpec)
  obtain ⟨h, h1, rfl⟩ := exists_aeval_aeval_eq_of_mem_gen r1
  exact ⟨z, a, G, h, c, hG, h1, r2, hrSpec⟩

variable {a : W} {G h : K[X][Y]} (c : LocalPlaneChartData f z b a G h)
include c

theorem LocalPlaneChartData.aeval_aeval_denominator_ne_zero : aevalAeval f z h ≠ 0 := fun e => by simpa [e] using c.hunit

theorem LocalPlaneChartData.integral_closure_le_gen_inv : hScaleBound10 W.toSubring f ≤ gen W.toSubring {f, z, (aevalAeval f z h)⁻¹} := fun x hx => by
  have := mul_mem (mem_gen_of_mem (s := {f, z, (aevalAeval f z h)⁻¹}) (x := (aevalAeval f z h)⁻¹) (by simp))
    (gen_mono le_rfl (by simp [Set.insert_subset_iff]) (c.denom x hx))
  rwa [inv_mul_cancel_left₀ c.aeval_aeval_denominator_ne_zero] at this

theorem LocalPlaneChartData.eval_mem_local_ring (hf : Transcendental K f) {p : K[X][Y]} (hp : p ∈ bivariatePolynomialSubring W.toSubring) :
    aevalAeval f z p ∈ b.localizedCoordinateSubring f := closure_le_localRing hf (branch_ring_above b) c.generator_mem_ring (gen_pair_le_integral_closure c.mem (aeval_aeval_mem_gen hp))

theorem LocalPlaneChartData.chart_ring_le_local_ring (hf : Transcendental K f) : gen W.toSubring {f, z, (aevalAeval f z h)⁻¹} ≤ b.localizedCoordinateSubring f := by
  have l := closure_le_localRing hf (branch_ring_above b) c.generator_mem_ring
  refine gen_le_iff.2 ⟨fun _ e => l (algebra_map_mem_integral_closure2 e), ?_⟩
  rintro _ (rfl | rfl | rfl)
  exacts [l generator_mem_integral_closure, l c.mem, inv_mem_local_ring_of_valuation_eq_one hf (branch_ring_above b) (c.eval_mem_local_ring hf c.hmem) c.hunit]

end ArithmeticCore.Pipeline.PlaneChartConstruction
