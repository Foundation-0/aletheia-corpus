/- Reading edition
Develops the theory of parameter local rings above a base valuation subring, establishing
integral closure inclusions, unit-denominator localization, inversion invariance,
dominance equality criteria, parameter comparison, and pole existence for transcendental
elements.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

namespace ArithmeticCore.Pipeline.ParameterLocalRing
open coordinateData.V IsLocalRing Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U U' : ValuationSubring L}
  {f φ x : L}

theorem exists_common_denominator13 {ι : Type} (S : Submonoid L) (T : Finset ι) (O : ι → Subring L) (y : ι → L)
    (hS : ∀ i ∈ T, ∀ s ∈ S, s ∈ O i) (h : ∀ i ∈ T, ∃ s ∈ S, s * y i ∈ O i) : ∃ s ∈ S, ∀ i ∈ T, s * y i ∈ O i := by
  classical
  choose! t hMem165 ht using h
  refine ⟨∏ i ∈ T, t i, S.prod_mem hMem165, fun i hi => ?_⟩
  rw [← Finset.prod_erase_mul T t hi, mul_assoc]
  exact mul_mem (hS i hi _ (S.prod_mem fun j hj => hMem165 j (Finset.mem_of_mem_erase hj))) (ht i hi)

theorem exists_mul_is_integral_of_denom (S : Submonoid L) {C D : Subring L} (hS : ∀ s ∈ S, s ∈ C) (h : ∀ d ∈ D, ∃ s ∈ S, s * d ∈ C)
    (hx : IsIntegral D x) : ∃ s ∈ S, IsIntegral C (s * x) := by
  obtain ⟨p, pm, hpEval⟩ := hx
  set q := p.map (algebraMap D L) with hq
  have hqMonic : q.Monic := pm.map _
  obtain ⟨s, hsMem, hs⟩ := exists_common_denominator13 S (Finset.range q.natDegree) (fun _ => C) q.coeff (fun _ _ => hS)
    fun i _ => h _ (by rw [hq, coeff_map]; exact (p.coeff i).2)
  have hc : (↑(q.scaleRoots s).coeffs : Set L) ⊆ C := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_scaleRoots]
    rcases (le_natDegree_of_mem_supp n (support_scaleRoots_le q s hn)).lt_or_eq with l | e
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.sub_ne_zero_of_lt l)
      rw [hk, pow_succ, mul_comm, mul_assoc]
      exact mul_mem (pow_mem (hS s hsMem) _) (hs n (Finset.mem_range.2 l))
    · rw [e, hqMonic.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]; exact C.one_mem
  refine ⟨s, hsMem, (q.scaleRoots s).toSubring C hc, (monic_toSubring _ _ _).2 ((monic_scaleRoots_iff s).2 hqMonic), ?_⟩
  rw [← eval_map, show algebraMap C L = C.subtype from rfl, map_toSubring, scaleRoots_eval_mul, hq, eval_map, hpEval,
    mul_zero]

theorem isIntegral_of_le5 {C D : Subring L} (h : D ≤ C) (hx : IsIntegral D x) : IsIntegral C x :=
  hx.map_of_comp_eq (Subring.inclusion h) (RingHom.id L) rfl

theorem gen_singleton_le_integral_closure {R : Subring K} : gen R {φ} ≤ hScaleBound10 R φ := fun y h =>
  mem_integralClosureOfGenerator_iff.2 (isIntegral_algebraMap (x := (⟨y, h⟩ : gen R {φ})))

theorem generator_mem_integral_closure {R : Subring K} : φ ∈ hScaleBound10 R φ := gen_singleton_le_integral_closure (mem_gen_of_mem rfl)

theorem algebraMap_mem_integral_closure {R : Subring K} {a : K} (h : a ∈ R) : algebraMap K L a ∈ hScaleBound10 R φ :=
  gen_singleton_le_integral_closure (algebraMap_mem_gen h)

theorem mem_integral_closure_of_is_integral {R : Subring K} (h : IsIntegral (hScaleBound10 R φ) x) : x ∈ hScaleBound10 R φ :=
  mem_integralClosureOfGenerator_iff.2 (isIntegral_trans (A := integralClosure (gen R {φ}) L) x h)

theorem mem_valuation_subring_of_is_integral12 (h : IsIntegral U.toSubring x) : x ∈ U :=
  LocalSubring.mem_of_isMax_of_isIntegral U.isMax_toLocalSubring h

theorem integral_closure_le_valuation_subring (hU : LiesOver3 W U) (h : φ ∈ U) : hScaleBound10 W.toSubring φ ≤ U.toSubring := fun _ hy =>
  mem_valuation_subring_of_is_integral12 (isIntegral_of_le5 (gen_le_iff.2 ⟨fun a ha => (hU a).2 ha, Set.singleton_subset_iff.2 h⟩) (mem_integralClosureOfGenerator_iff.1 hy))

variable (W φ U) in
def den : Submonoid L where
  carrier := {s | s ∈ hScaleBound10 W.toSubring φ ∧ U.valuation s = 1}
  one_mem' := ⟨one_mem _, map_one _⟩
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, by rw [map_mul, h.2, h'.2, mul_one]⟩

def localizedSubring (S : Submonoid L) (C : Subring L) (h : ∀ s ∈ S, s ∈ C) : Subring L where
  carrier := {x | ∃ s ∈ S, s * x ∈ C}
  one_mem' := ⟨1, one_mem _, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by rw [mul_mul_mul_comm]; exact mul_mem b d⟩
  add_mem' := fun {x y} ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by
    rw [show s * t * (x + y) = t * (s * x) + s * (t * y) by ring]
    exact add_mem (mul_mem (h t c) b) (mul_mem (h s a) d)⟩
  neg_mem' := fun ⟨s, a, b⟩ => ⟨s, a, by rw [mul_neg]; exact neg_mem b⟩

theorem valuation_eq_one_of_mem_of_inv_mem2 (h0 : x ≠ 0) (h : x ∈ U) (h' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  rw [← U.valuation_le_one_iff] at h h'
  rw [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using h0)] at h'
  exact le_antisymm h h'

theorem swap (h : φ ∈ U) (h' : φ⁻¹ ∈ U) (hx : x ∈ hScaleBound10 W.toSubring φ⁻¹) :
    ∃ s ∈ den W U φ, s * x ∈ hScaleBound10 W.toSubring φ := by
  rcases eq_or_ne φ 0 with rfl | h0
  · exact ⟨1, one_mem _, by simpa using hx⟩
  have : gen W.toSubring {φ⁻¹} ≤ localizedSubring (den W U φ) _ fun _ a => a.1 :=
    gen_le_iff.2 ⟨fun a ha => ⟨1, one_mem _, by simpa using algebraMap_mem_integral_closure ha⟩, Set.singleton_subset_iff.2
      ⟨φ, ⟨generator_mem_integral_closure, valuation_eq_one_of_mem_of_inv_mem2 h0 h h'⟩, by simp [h0]⟩⟩
  exact (exists_mul_is_integral_of_denom (den W U φ) (fun _ a => a.1) (fun d hd => this hd) (mem_integralClosureOfGenerator_iff.1 hx)).imp
    fun s a => ⟨a.1, mem_integral_closure_of_is_integral a.2⟩

theorem local_ring_inv : localizedCoordinateSubring W f⁻¹ U = localizedCoordinateSubring W f U := by rw [localizedCoordinateSubring, localizedCoordinateSubring, inv_inv, Set.pair_comm]

theorem mem_approxClosure_iff (h : φ ∈ U) : x ∈ localizedCoordinateSubring W φ U ↔ ∃ s ∈ den W U φ, s * x ∈ hScaleBound10 W.toSubring φ := by
  refine ⟨fun hx => (Subring.closure_le (t := localizedSubring (den W U φ) _ fun _ a => a.1)).2 ?_ hx,
    fun ⟨s, a, b⟩ => Subring.subset_closure ⟨φ, .inl rfl, h, s, a.1, a.2, b⟩⟩
  rintro y ⟨ψ, rfl | rfl, h', s, a, b, c⟩
  · exact ⟨s, ⟨a, b⟩, c⟩
  obtain ⟨t, hMem165, ht⟩ := swap h h' a
  obtain ⟨r, hrMem, hr⟩ := swap h h' c
  refine ⟨r * (t * s), mul_mem hrMem ⟨ht, by rw [map_mul, hMem165.2, b, mul_one]⟩, ?_⟩
  rw [show r * (t * s) * y = t * (r * (s * y)) by ring]
  exact mul_mem hMem165.1 hr

theorem integral_closure_le_local_ring (h : φ ∈ U) : hScaleBound10 W.toSubring φ ≤ localizedCoordinateSubring W φ U := fun _ hx =>
  (mem_approxClosure_iff h).2 ⟨1, one_mem _, by simpa using hx⟩

variable (W f U) in
theorem exists_mem_or_inv_preserving_local_rings : ∃ φ ∈ U, φ ∈ ({f, f⁻¹} : Set L) ∧ ∀ T, localizedCoordinateSubring W f T = localizedCoordinateSubring W φ T :=
  (U.mem_or_inv_mem f).elim (fun h => ⟨f, h, .inl rfl, fun _ => rfl⟩) fun h =>
    ⟨f⁻¹, h, .inr rfl, fun _ => local_ring_inv.symm⟩

theorem algebra_map_mem_local_ring {a : K} (h : a ∈ W) : algebraMap K L a ∈ localizedCoordinateSubring W f U := by
  obtain ⟨φ, hφ, -, e⟩ := exists_mem_or_inv_preserving_local_rings W U f
  exact e U ▸ integral_closure_le_local_ring hφ (algebraMap_mem_integral_closure h)

theorem local_ring_le_valuation_subring (hU : LiesOver3 W U) : localizedCoordinateSubring W f U ≤ U.toSubring := fun x hx => by
  obtain ⟨φ, hφ, -, e⟩ := exists_mem_or_inv_preserving_local_rings W U f
  obtain ⟨s, a, b⟩ := (mem_approxClosure_iff hφ).1 (e U ▸ hx)
  have := (U.valuation_le_one_iff _).2 (integral_closure_le_valuation_subring hU hφ b)
  rwa [map_mul, a.2, one_mul, U.valuation_le_one_iff] at this

theorem inv_mem_local_ring_of_val_eq_one (hx : x ∈ localizedCoordinateSubring W f U) (h : U.valuation x = 1) : x⁻¹ ∈ localizedCoordinateSubring W f U := by
  obtain ⟨φ, hφ, -, e⟩ := exists_mem_or_inv_preserving_local_rings W U f
  obtain ⟨s, a, b⟩ := (mem_approxClosure_iff hφ).1 (e U ▸ hx)
  have x0 : x ≠ 0 := fun z => by simp [z] at h
  exact e U ▸ (mem_approxClosure_iff hφ).2 ⟨s * x, ⟨b, by rw [map_mul, a.2, h, mul_one]⟩, by simpa [x0] using a.1⟩

theorem mem_local_ring_of_is_integral (hx : IsIntegral (localizedCoordinateSubring W f U) x) : x ∈ localizedCoordinateSubring W f U := by
  obtain ⟨φ, hφ, -, e⟩ := exists_mem_or_inv_preserving_local_rings W U f
  rw [e U] at hx ⊢
  exact (mem_approxClosure_iff hφ).2 ((exists_mul_is_integral_of_denom (den W U φ) (fun _ a => a.1) (fun d hd => (mem_approxClosure_iff hφ).1 hd) hx).imp
    fun s a => ⟨a.1, mem_integral_closure_of_is_integral a.2⟩)

theorem val_lt_one_of_le_of_val_lt_one (hU : LiesOver3 W U) (h : ∀ y ∈ localizedCoordinateSubring W f U, y ∈ U') (hx : x ∈ localizedCoordinateSubring W f U) (h' : U'.valuation x < 1) :
    U.valuation x < 1 := lt_of_le_of_ne ((U.valuation_le_one_iff _).2 (local_ring_le_valuation_subring hU hx)) fun e =>
  h'.ne (valuation_eq_one_of_mem_of_inv_mem2 (fun z => by simp [z] at e) (h _ hx) (h _ (inv_mem_local_ring_of_val_eq_one hx e)))

theorem local_ring_eq_iff_dominates (hU : LiesOver3 W U) (hU' : LiesOver3 W U') : localizedCoordinateSubring W f U = localizedCoordinateSubring W f U' ↔
    ∀ x ∈ localizedCoordinateSubring W f U, x ∈ U' ∧ (U.valuation x < 1 → U'.valuation x < 1) := by
  refine ⟨fun e x hx => ⟨local_ring_le_valuation_subring hU' (e.le hx), val_lt_one_of_le_of_val_lt_one hU' (fun y hy => local_ring_le_valuation_subring hU (e.ge hy)) (e.le hx)⟩,
    fun h => ?_⟩
  obtain ⟨φ, hφ, -, e⟩ := exists_mem_or_inv_preserving_local_rings W U f
  rw [e] at h
  have hφ' := (h φ (integral_closure_le_local_ring hφ generator_mem_integral_closure)).1
  have : den W U φ = den W U' φ := Submonoid.ext fun s => and_congr_right fun hs => by
    rw [← ((U.valuation_le_one_iff _).2 (integral_closure_le_valuation_subring hU hφ hs)).not_lt_iff_eq,
      ← ((U'.valuation_le_one_iff _).2 (integral_closure_le_valuation_subring hU' hφ' hs)).not_lt_iff_eq]
    exact not_congr ⟨(h s (integral_closure_le_local_ring hφ hs)).2, val_lt_one_of_le_of_val_lt_one hU (fun y hy => (h y hy).1) (integral_closure_le_local_ring hφ hs)⟩
  ext y
  rw [e, e, mem_approxClosure_iff hφ, mem_approxClosure_iff hφ', this]

theorem local_ring_le_of_mem (hU : LiesOver3 W U) (h : φ ∈ localizedCoordinateSubring W f U) : localizedCoordinateSubring W φ U ≤ localizedCoordinateSubring W f U := fun y hy => by
  have : hScaleBound10 W.toSubring φ ≤ localizedCoordinateSubring W f U := fun z hz => mem_local_ring_of_is_integral (isIntegral_of_le5
    (gen_le_iff.2 ⟨fun _ => algebra_map_mem_local_ring, Set.singleton_subset_iff.2 h⟩) (mem_integralClosureOfGenerator_iff.1 hz))
  obtain ⟨s, a, b⟩ := (mem_approxClosure_iff (local_ring_le_valuation_subring hU h)).1 hy
  have s0 : s ≠ 0 := fun z => by simpa [z] using a.2
  simpa [s0] using mul_mem (inv_mem_local_ring_of_val_eq_one (this a.1) a.2) (this b)

theorem exists_scalar_sub_valuation_lt_one (hU : LiesOver3 W U) (hx : x ∈ U) (h : ¬ HasTranscendentalResidue K U x) :
    ∃ a ∈ W, U.valuation (x - algebraMap K L a) < 1 := by
  obtain ⟨a, ha⟩ := not_forall.1 fun c => h ⟨hx, c⟩
  refine ⟨a, (hU a).1 ?_, not_le.1 ha⟩
  simpa using U.sub_mem hx ((U.valuation_le_one_iff _).1 (not_le.1 ha).le)

theorem exists_mem_ne_zero_order {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F] {t : F}
    (h : Transcendental k t) : ∃ P : Place2 k F, ¬ P.1 t ≤ 1 := by
  obtain ⟨P, hP⟩ := exists_place_valuation_sub_constant_lt_one (k := k) (t := t⁻¹) (fun c => h (by simpa using c.inv)) 0
  have t0 : t ≠ 0 := fun e => h (e ▸ isAlgebraic_zero)
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (by simpa [zero_lt_iff] using t0)] at hP
  exact ⟨P, hP.not_ge⟩

end ArithmeticCore.Pipeline.ParameterLocalRing
