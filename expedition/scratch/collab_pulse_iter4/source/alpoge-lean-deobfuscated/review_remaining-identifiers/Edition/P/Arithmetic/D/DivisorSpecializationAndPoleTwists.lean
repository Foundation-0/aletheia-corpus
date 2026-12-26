/- Reading edition
Constructs specialization data for pole divisors, proves compatibility of reduced sections
after division by local factors, and combines specialization data using integer multiples.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.DivisorSpecialization
open coordinateData.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem neg_part_apply_eq_max {X : Type} (D : X →₀ ℤ) (P : X) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def]; rfl

theorem integral_mem_regular_subalgebra {U : ValuationSubring L} {φ x : L} (hφ : φ ∈ ({f, f⁻¹} : Set L)) (hPhiMem16 : φ ∈ U)
    (hx : x ∈ hScaleBound10 W.toSubring φ) : x ∈ localizedCoordinateSubring W f U :=
  Subring.subset_closure ⟨φ, hφ, hPhiMem16, 1, Subring.one_mem _, map_one _, by rwa [one_mul]⟩

theorem generator_mem_integral_closure (φ : L) : φ ∈ hScaleBound10 W.toSubring φ :=
  (integralClosure (gen W.toSubring {φ}) L).algebraMap_mem ⟨φ, mem_gen_of_mem rfl⟩

theorem algebra_map_mem_integral_closure3 (φ : L) {a : K} (ha : a ∈ W) : algebraMap K L a ∈ hScaleBound10 W.toSubring φ :=
  (integralClosure (gen W.toSubring {φ}) L).algebraMap_mem ⟨algebraMap K L a, algebraMap_mem_gen ha⟩

theorem generator_mem_regular_subalgebra {U : ValuationSubring L} (hfU : f ∈ U) : f ∈ localizedCoordinateSubring W f U :=
  integral_mem_regular_subalgebra (Set.mem_insert _ _) hfU (generator_mem_integral_closure f)

theorem algebra_map_mem_local_ring2 (U : ValuationSubring L) {a : K} (ha : a ∈ W) : algebraMap K L a ∈ localizedCoordinateSubring W f U := by
  rcases U.mem_or_inv_mem f with h | h
  · exact integral_mem_regular_subalgebra (Set.mem_insert _ _) h (algebra_map_mem_integral_closure3 f ha)
  · exact integral_mem_regular_subalgebra (Set.mem_insert_of_mem _ rfl) h (algebra_map_mem_integral_closure3 _ ha)

theorem residue_zpow_of_valuation_eq_one (V : ResidualTranscendentalValuation L W) {x : L} (hx : V.V.valuation x = 1) (n : ℤ) :
    V.reduce2 (x ^ n) = V.reduce2 x ^ n := by
  have hm : x ∈ V.V := (V.V.valuation_le_one_iff _).1 hx.le
  rcases n with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]; exact V.reduce_pow5 hm n
  · rw [zpow_negSucc, zpow_negSucc, V.reduce_inv3 (by rw [map_pow, hx, one_pow]), V.reduce_pow5 hm]

theorem eval_residue_eq_of_sub_lt_one (b : GoodReductionData L W) {y : L} (hy : y ∈ b.1.V) {a : K} (ha : a ∈ W)
    (hlt : b.2.1 (b.1.reduce2 (y - algebraMap K L a)) < 1) : b.2.ev (b.1.reduce2 y) = residue W ⟨a, ha⟩ := by
  apply Place2.ev_eq_of_residue
  rwa [b.1.reduce_sub5 hy ((b.1.above a).2 ha),
    show b.1.reduce2 (algebraMap K L a) = _ from b.1.reduce_algebraMap3 ⟨a, ha⟩] at hlt

variable [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] (h : HypFullPairWitness)
  (hW : ∀ q : ℚ, (q : K) ∈ W) (hf : Transcendental K f)

include h hW hf in
theorem exists_ne_zero2 (c : Preliminaries5 W f) {U : ValuationSubring L} (hU : LiesOver3 W U) (hm : ¬ HasTranscendentalResidue K U f) :
    c.t (localizedCoordinateSubring W f U) ≠ 0 := by
  obtain ⟨b, hb, hbl⟩ := (h.basisBounds K L W hW f hf U hU hm).1
  intro e
  have := c.unit b hb
  rw [hbl, e, map_zero] at this
  exact zero_ne_one this

include h hW hf in
theorem div_local_generator_mem_local_ring (c : Preliminaries5 W f) {x : L} (hx : x ∈ riemannRochSpace c.D) (hV : ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V)
    {U : ValuationSubring L} (hU : LiesOver3 W U) (hm : ¬ HasTranscendentalResidue K U f) : x / c.t (localizedCoordinateSubring W f U) ∈ localizedCoordinateSubring W f U := by
  have ht := exists_ne_zero2 h hW hf c hU hm
  refine h.locality K L W hW f hf U hU hm _ (fun b hb hbl => ?_) (fun Q hQ => ?_)
  · have hu := c.unit b hb
    rw [hbl] at hu
    have hi : (c.t (localizedCoordinateSubring W f U))⁻¹ ∈ b.1.V :=
      (b.1.V.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])
    rw [div_eq_mul_inv]
    exact mul_mem (hV _ hb) hi
  · have hg := c.generic2 Q
    rw [hQ] at hg
    by_cases x0 : x = 0
    · simp [x0]
    have hx' := (mem_riemann_roch_iff_neg_le_order x0).1 hx Q
    rw [← Place2.order_nonneg_iff_valuation_le_one2, div_eq_mul_inv, Place2.order_mul3 _ x0 (inv_ne_zero ht), ← zpow_neg_one, Place2.order_zpow2]
    linarith

include h hW hf in
theorem div_mem_and_residue_at_branch (c : Preliminaries5 W f) {x : L} (hx : x ∈ riemannRochSpace c.D) (hV : ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V)
    (b : GoodReductionData L W) (hb : b.1 ∈ residualTranscendenceLocus W f) :
    x / c.t (b.localizedCoordinateSubring f) ∈ localizedCoordinateSubring W f b.ring ∧ b.1.V.valuation (c.t (b.localizedCoordinateSubring f)) = 1 ∧
      b.1.reduce2 (x / c.t (b.localizedCoordinateSubring f)) = b.1.reduce2 x / b.1.reduce2 (c.t (b.localizedCoordinateSubring f)) := by
  have hB := (h.basic K L W hW).2.2.2.1 b
  exact ⟨div_local_generator_mem_local_ring h hW hf c hx hV hB.1 (hB.2 f).1, c.unit b hb, b.1.reduce_div (hV _ hb) (c.unit b hb)⟩

include h hW hf in
theorem compatible_section_of_residues (c : Preliminaries5 W f) {x : L} (hx : x ∈ riemannRochSpace c.D) (hV : ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) :
    c.IsCompatibleSection fun V => V.reduce2 x := by
  have := (h.basic K L W hW).1
  refine ⟨fun V hV' => ?_, fun b b' hb hb' hl => ?_⟩
  · have := ((h.basic K L W hW).2.2.1 V).1
    rw [mem_riemann_roch_iff_valuation_le]
    intro P
    obtain ⟨hy, hu, hr⟩ := div_mem_and_residue_at_branch h hW hf c hx hV ⟨V, P⟩ hV'
    have hB := (h.basic K L W hW).2.2.2.1 ⟨V, P⟩
    have hle := ((hB.2 _).2.1.1 ((h.valuationBounds K L W hW f hf _ hB.1).2.2.1 hy)).2
    rw [hr] at hle
    have hClosedEq : c.E V P = -P.ord2 (V.reduce2 (c.t (GoodReductionData.localizedCoordinateSubring ⟨V, P⟩ f))) := c.closed ⟨V, P⟩ hV'
    have t0 : V.reduce2 (c.t (GoodReductionData.localizedCoordinateSubring ⟨V, P⟩ f)) ≠ 0 := V.reduce_ne_zero_iff.2 hu
    rw [hClosedEq, ← P.v_eq_sum_V t0]
    calc P.1 (V.reduce2 x)
        = P.1 (V.reduce2 x / V.reduce2 (c.t (GoodReductionData.localizedCoordinateSubring ⟨V, P⟩ f))) * P.1 (V.reduce2 (c.t (GoodReductionData.localizedCoordinateSubring ⟨V, P⟩ f))) := by
          rw [← map_mul, div_mul_cancel₀ _ t0]
      _ ≤ _ := mul_le_of_le_one_left' hle
  · obtain ⟨hy, -, hr⟩ := div_mem_and_residue_at_branch h hW hf c hx hV b hb
    obtain ⟨-, -, hr'⟩ := div_mem_and_residue_at_branch h hW hf c hx hV b' hb'
    have hl' : localizedCoordinateSubring W f b.ring = localizedCoordinateSubring W f b'.ring := hl
    rw [← hr, ← hr', ← hl]
    have hB := (h.basic K L W hW).2.2.2.1 b
    have hB' := (h.basic K L W hW).2.2.2.1 b'
    have hValBounds := h.valuationBounds K L W hW f hf b.ring hB.1
    obtain ⟨a, ha, hlt⟩ := hValBounds.2.2.2.2.2.2.1 (hB.2 f).1 _ hy
    have hya : x / c.t (b.localizedCoordinateSubring f) - algebraMap K L a ∈ localizedCoordinateSubring W f b.ring :=
      Subring.sub_mem _ hy (algebra_map_mem_local_ring2 _ ha)
    have hlt' := ((hValBounds.2.2.2.2.2.2.2.1 b'.ring hB'.1).1 hl' _ hya).2 hlt
    have hy' : x / c.t (b.localizedCoordinateSubring f) ∈ b'.ring := ((hValBounds.2.2.2.2.2.2.2.1 b'.ring hB'.1).1 hl' _ hy).1
    have e1 := (hB.2 _).2.2.1 hlt
    have e2 := (hB'.2 _).2.2.1 hlt'
    rw [eval_residue_eq_of_sub_lt_one b ((hB.2 _).2.1.1 (hValBounds.2.2.1 hy)).1 ha e1.2, eval_residue_eq_of_sub_lt_one b' ((hB'.2 _).2.1.1 hy').1 ha e2.2]

include h hW hf in
theorem exists_pole_specialization_data : ∃ c : Preliminaries5 W f, (∀ O, c.t O = if f ∈ O then 1 else f) ∧ c.D = (principalDivisorOfFunction K f)⁻ ∧
    ∀ V ∈ residualTranscendenceLocus W f, c.E V = (principalDivisorOfFunction (ResidueField W) (V.reduce2 f))⁻ := by
  have := (h.basic K L W hW).1
  have hfNe : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  refine ⟨⟨fun O => if f ∈ O then 1 else f, (principalDivisorOfFunction K f)⁻, fun V => (principalDivisorOfFunction (ResidueField W) (V.reduce2 f))⁻,
    fun b hb => ?_, fun Q => ?_, fun b hb => ?_⟩, fun _ => rfl, rfl, fun _ _ => rfl⟩
  · have hb' : HasTranscendentalResidue K b.1.V f := hb
    try dsimp only
    split_ifs
    · exact map_one _
    · exact le_antisymm ((b.1.V.valuation_le_one_iff _).2 hb'.1) (by simpa using hb'.2 0)
  · have hs := (h.basic K L W hW).2.2.2.2 Q
    try dsimp only
    rw [neg_part_apply_eq_max, principal_divisor_apply]
    split_ifs with hfl
    · have h1 := ((hs.2 f).2.1.1 ((h.valuationBounds K L W hW f hf _ hs.1).2.2.1 hfl)).1
      have h2 := (Q.order_nonneg_iff_valuation_le_one2 f).2 h1
      rw [show Q.ord2 (1 : L) = 0 by simp [Place2.ord2]]
      omega
    · have : Q.ord2 f ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have hlt := (Q.order_pos_iff_valuation_lt_one hfNe).1 hc
        exact hfl (generator_mem_regular_subalgebra ((hs.2 f).2.1.2 ⟨hlt.le, by rw [(Q.ev_eq_zero_iff_lt_one hlt.le).2 hlt]; exact W.zero_mem⟩))
      omega
  · have hb' : HasTranscendentalResidue K b.1.V f := hb
    have := ((h.basic K L W hW).2.2.1 b.1).1
    have hB := (h.basic K L W hW).2.2.2.1 b
    have hValBounds := h.valuationBounds K L W hW f hf _ hB.1
    try dsimp only
    rw [neg_part_apply_eq_max, principal_divisor_apply]
    split_ifs with hfl
    · have h1 := ((hB.2 f).2.1.1 (hValBounds.2.2.1 hfl)).2
      have h2 := (b.2.order_nonneg_iff_valuation_le_one2 _).2 h1
      rw [b.1.reduce_one4, show b.2.ord2 (1 : b.1.residueField4) = 0 by simp [Place2.ord2]]
      omega
    · have : b.2.ord2 (b.1.reduce2 f) ≤ 0 := by
        by_contra hc
        replace hc := not_le.1 hc
        have hu : b.1.V.valuation f = 1 :=
          le_antisymm ((b.1.V.valuation_le_one_iff _).2 hb'.1) (by simpa using hb'.2 0)
        have hlt := (b.2.order_pos_iff_valuation_lt_one (b.1.reduce_ne_zero_iff.2 hu)).1 hc
        exact hfl (generator_mem_regular_subalgebra ((hB.2 f).2.1.2 ⟨hb'.1, hlt.le⟩))
      omega

include h hW hf in
theorem exists_specialization_data_add_zsmul (c c' : Preliminaries5 W f) (n : ℤ) : ∃ c'' : Preliminaries5 W f, (∀ O, c''.t O = c.t O * c'.t O ^ n) ∧
    c''.D = c.D + n • c'.D ∧ ∀ V, c''.E V = c.E V + n • c'.E V := by
  refine ⟨⟨fun O => c.t O * c'.t O ^ n, c.D + n • c'.D, fun V => c.E V + n • c'.E V, fun b hb => ?_,
    fun Q => ?_, fun b hb => ?_⟩, fun _ => rfl, rfl, fun _ => rfl⟩
  · simp only [map_mul, map_zpow₀, c.unit b hb, c'.unit b hb, one_zpow, one_mul]
  · have hs := (h.basic K L W hW).2.2.2.2 Q
    have t0 := exists_ne_zero2 h hW hf c hs.1 (hs.2 f).1
    have hCombined := exists_ne_zero2 h hW hf c' hs.1 (hs.2 f).1
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, c.generic2 Q, c'.generic2 Q]
    rw [Place2.order_mul3 _ t0 (zpow_ne_zero _ hCombined), Place2.order_zpow2]
    ring
  · have hu := c.unit b hb
    have hu' := c'.unit b hb
    have m1 := (b.1.V.valuation_le_one_iff _).1 hu.le
    have hPowMem : c'.t (b.localizedCoordinateSubring f) ^ n ∈ b.1.V :=
      (b.1.V.valuation_le_one_iff _).1 (by rw [map_zpow₀, hu', one_zpow])
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, c.closed b hb, c'.closed b hb]
    rw [b.1.residue_mul2 m1 hPowMem, residue_zpow_of_valuation_eq_one _ hu', Place2.order_mul3 _ (b.1.reduce_ne_zero_iff.2 hu)
      (zpow_ne_zero _ (b.1.reduce_ne_zero_iff.2 hu')), Place2.order_zpow2]
    ring

end DivisorSpecialization

theorem divisor_specialization_properties (h : HypFullPairWitness) : DivisorSpecializationProperties := by
  unfold DivisorSpecializationProperties ForallTranscendental ForallRationalValuation ForallCurveFields
  intro K L _ _ _ _ _ _ W hW f hf
  exact ⟨fun c => ⟨fun U hU hm => DivisorSpecialization.exists_ne_zero2 h hW hf c hU hm, fun x hx hV =>
    ⟨fun U hU hm => DivisorSpecialization.div_local_generator_mem_local_ring h hW hf c hx hV hU hm, DivisorSpecialization.compatible_section_of_residues h hW hf c hx hV⟩⟩,
    DivisorSpecialization.exists_pole_specialization_data h hW hf, fun c c' n => DivisorSpecialization.exists_specialization_data_add_zsmul h hW hf c c' n⟩

end ArithmeticCore.Pipeline
