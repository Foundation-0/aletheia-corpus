/- Reading edition
Proves order-one facts for places, uniqueness of nodal branch pairs, and constructs a
coordinate z adapted to a branch with splitting of integral elements into linear parts
plus small terms.
-/

import P.Arithmetic.A.ApproximationAndCoordinateSmallness

noncomputable section
namespace ArithmeticCore.Pipeline.PlaneChartConstruction
open coordinateData.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]
  {W : ValuationSubring K} [H : ResidueFieldHypotheses W] {f x y z : L} {U U' : ValuationSubring L} {b b' : GoodReductionData L W} {V : ResidualTranscendentalValuation L W}
  {m : ℕ} {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q)

theorem order_one_properties {k F : Type} [Field k] [Field F] [Algebra k F] {P : Place2 k F} {u : F} (h : P.ord2 u = 1) :
    u ≠ 0 ∧ P.1 u = WithZero.exp (-1) ∧ P.1 u < 1 := by
  have u0 : u ≠ 0 := by rintro rfl; simp [Place2.ord2] at h
  exact ⟨u0, by rw [P.v_eq_sum_V u0, h], (P.order_pos_iff_valuation_lt_one u0).1 (by omega)⟩

theorem val_div_uniformizer_le_one2 {k F : Type} [Field k] [Field F] [Algebra k F] {P : Place2 k F} {u x : F} (h : P.ord2 u = 1)
    (hx : P.1 x < 1) : P.1 (x / u) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  have := (P.order_pos_iff_valuation_lt_one x0).2 hx
  rw [map_div₀, P.v_eq_sum_V x0, (order_one_properties h).2.1, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_le_exp]
  omega

theorem residue_sub_eq_of_lt (hx : x ∈ b.1.V) {a a' : W} (h : b.2.1 (b.1.reduce2 (x - algebraMap K L a)) < 1)
    (h' : b.2.1 (b.1.reduce2 (x - algebraMap K L a')) < 1) :
    b.1.reduce2 (x - algebraMap K L a) = b.1.reduce2 (x - algebraMap K L a') := by
  rw [reduce_sub_algebraMap hx] at h h' ⊢
  rw [reduce_sub_algebraMap hx, residue_representative_unique _ h h']

theorem nodal_pair_unique (hb : b.1 ∈ residualTranscendenceLocus W f) (hb' : b'.1 ∈ residualTranscendenceLocus W f) (e : b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f) (ne : b ≠ b') :
    b ∈ ν.N ∧ ∀ b'' : GoodReductionData L W, b''.1 ∈ residualTranscendenceLocus W f → b.localizedCoordinateSubring f = b''.localizedCoordinateSubring f → b'' = b ∨ b'' = b' :=
  (H.h.exact K L W H.rat f m Q ν).2.1 b b' hb hb' e ne

variable (f b z) in
structure IsSeparatingUniformizer (a : W) : Prop where
  on : b.1 ∈ residualTranscendenceLocus W f
  mem : z ∈ hScaleBound10 W.toSubring f
  lt : b.ring.valuation (f - algebraMap K L a) < 1
  one : b.2.ord2 (b.1.reduce2 z) = 1
  two : ∀ b' : GoodReductionData L W, b'.1 ∈ residualTranscendenceLocus W f → b' ≠ b → b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f →
    b'.2.1 (b'.1.reduce2 z) < b'.2.1 (b'.1.reduce2 (f - algebraMap K L a)) ∧
      b'.2.ord2 (b'.1.reduce2 (f - algebraMap K L a)) = 1 ∧ b.2.ord2 (b.1.reduce2 (f - algebraMap K L a)) = 1
  unit : ∀ b' : GoodReductionData L W, b'.1 ∈ residualTranscendenceLocus W f → b'.ring.valuation (f - algebraMap K L a) < 1 → b.localizedCoordinateSubring f ≠ b'.localizedCoordinateSubring f →
    b'.2.1 (b'.1.reduce2 z - 1) < b'.2.1 (b'.1.reduce2 (f - algebraMap K L a))

theorem exists_separating_uniformizer (hb : b.1 ∈ residualTranscendenceLocus W f) (hr : f ∈ b.ring)
    (hN : ∀ b' ∈ ν.N, b'.localizedCoordinateSubring f = b.localizedCoordinateSubring f → ∃ a ∈ W, b'.2.ord2 (b'.1.reduce2 (f - algebraMap K L a)) = 1) :
    ∃ z a, IsSeparatingUniformizer f z b a := by
  obtain ⟨a, ha⟩ := exists_scalar_approximation hr
  have lt (b' : GoodReductionData L W) (e : b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f) := val_lt_one_of_same_localRing ν.tr (branch_ring_above b) (branch_ring_above b') e
    (closure_le_localRing ν.tr (branch_ring_above b) hr (f_sub_const_mem_closure a)) ha
  have hN' (b') (h : b' ∈ ν.N) (e : b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f) : b'.2.ord2 (b'.1.reduce2 (f - algebraMap K L a)) = 1 := by
    obtain ⟨a', m', h'⟩ := hN b' h e.symm
    rwa [residue_sub_eq_of_lt (ν.on b' h).1 (a' := ⟨a', m'⟩) (branch_val_lt_one_iff.1 (lt b' e)).2 (order_one_properties h').2.2]
  obtain ⟨z, hz, h⟩ := exists_integral_closure_approximation ν (branches_near_const_finite ν.tr a)
    (fun b' => if b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f then if b' = b then b'.2.u else 0 else 1)
    (fun b' => if b' = b then b'.2.1 b'.2.u else b'.2.1 (b'.1.reduce2 (f - algebraMap K L a))) (fun b' h1 _ => by
      constructor
      · split_ifs <;> simp [(valuation_uniformizer_lt_one _).le]
      · split_ifs <;> simp [uniformizer_ne_zero, reduce_f_sub_const_ne_zero h1]) fun b₁ _ b₂ _ _ e => by
      have z (b' : GoodReductionData L W) : b'.2.ev (if b' = b then b'.2.u else 0) = 0 := b'.2.ev_eq_of_residue (by
        split_ifs <;> simp [valuation_uniformizer_lt_one])
      have o (b' : GoodReductionData L W) : b'.2.ev 1 = 1 := b'.2.ev_eq_of_residue (by simp)
      rw [← e]
      by_cases c : b.localizedCoordinateSubring f = b₁.localizedCoordinateSubring f
      · rw [if_pos c, if_pos c, z, z]
      · rw [if_neg c, if_neg c, o, o]
  refine ⟨z, a, hb, hz, ha, ?_, fun b' h1 ne e => ⟨?_, hN' b' (nodal_pair_unique ν h1 hb e.symm ne).1 e,
    hN' b (nodal_pair_unique ν hb h1 e ne.symm).1 rfl⟩, fun b' h1 h2 ne => ?_⟩
  · have := h b ⟨hb, ha⟩ hb hr
    simp only [if_true] at this
    rw [Place2.ord2, b.2.1.map_eq_of_sub_lt this]
    exact b.2.uniformizer_spec.2.1
  · simpa [ne, e] using h b' ⟨h1, lt b' e⟩ h1 (mem_ring_of_sub_lt_one (lt b' e))
  · have : b' ≠ b := fun c => ne (c ▸ rfl)
    simpa [ne, this] using h b' ⟨h1, h2⟩ h1 (mem_ring_of_sub_lt_one h2)

variable {a : W} (c : IsSeparatingUniformizer f z b a)
include c

theorem IsSeparatingUniformizer.generator_mem_ring : f ∈ b.ring := mem_ring_of_sub_lt_one c.lt

theorem IsSeparatingUniformizer.val_coordinate_lt_one : b.ring.valuation z < 1 := branch_val_lt_one_iff.2 ⟨by
  by_contra h; exact (order_one_properties c.one).1 (b.1.reduce_of_not_mem3 h), (order_one_properties c.one).2.2⟩

theorem IsSeparatingUniformizer.unit' (h1 : b'.1 ∈ residualTranscendenceLocus W f) (h2 : b'.ring.valuation (f - algebraMap K L a) < 1)
    (ne : b.localizedCoordinateSubring f ≠ b'.localizedCoordinateSubring f) : b'.2.1 (b'.1.reduce2 z) = 1 := by
  simpa using b'.2.1.map_eq_of_sub_lt (x := 1) (by simpa using (c.unit b' h1 h2 ne).trans (branch_val_lt_one_iff.1 h2).2)

include ν

theorem IsSeparatingUniformizer.flat (hx : x ∈ hScaleBound10 W.toSubring f) : ∃ (c₀ c₁ : W) (x' : L),
    x = algebraMap K L c₀ + (f - algebraMap K L a) * algebraMap K L c₁ + x' ∧ b.ring.valuation x' < 1 ∧
      ∀ b' : GoodReductionData L W, b'.1 ∈ residualTranscendenceLocus W f → b' ≠ b → b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f →
        b'.2.1 (b'.1.reduce2 x') < b'.2.1 (b'.1.reduce2 (f - algebraMap K L a)) := by
  have hl := closure_le_localRing ν.tr (branch_ring_above b) c.generator_mem_ring
  obtain ⟨c₀, h₀⟩ := exists_scalar_approximation (mem_valuation_subring_of_mem_local_ring ν.tr (branch_ring_above b) (hl hx))
  have m₀ := sub_mem hx (algebra_map_mem_integral_closure2 (R := W.toSubring) c₀.2)
  by_cases h : ∃ b' : GoodReductionData L W, b'.1 ∈ residualTranscendenceLocus W f ∧ b' ≠ b ∧ b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f
  · obtain ⟨b', h1, ne, e⟩ := h
    have o := (c.two b' h1 ne e).2.1
    have l := branch_val_lt_one_iff.1 (val_lt_one_of_same_localRing ν.tr (branch_ring_above b) (branch_ring_above b') e (hl m₀) h₀)
    have mt := mem_component_of_mem_integral_closure ν.tr h1 (f_sub_const_mem_closure a)
    obtain ⟨c₁, e₁⟩ := residue_surjective
      (b'.2.ev (b'.1.reduce2 (x - algebraMap K L c₀) / b'.1.reduce2 (f - algebraMap K L a)))
    have m₁ := (b'.1.above _).2 c₁.2
    refine ⟨c₀, c₁, x - algebraMap K L c₀ - (f - algebraMap K L a) * algebraMap K L c₁, by ring, ?_,
      fun b'' h2 ne' e' => ?_⟩
    · refine b.ring.valuation.map_sub_lt h₀ ?_
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le c.lt (valuation_le_one_iff_mem.2 ((branch_ring_above b _).2 c₁.2))
    · obtain rfl := ((nodal_pair_unique ν c.on h1 e ne.symm).2 b'' h2 e').resolve_left ne'
      have := b''.2.valuation_sub_ev_lt_one (val_div_uniformizer_le_one2 o l.2)
      rw [← e₁, div_sub' (order_one_properties o).1, map_div₀, div_lt_one₀ (by simpa [zero_lt_iff] using (order_one_properties o).1)] at this
      rwa [b''.1.reduce_sub5 l.1 (mul_mem mt m₁), b''.1.residue_mul2 mt m₁, b''.1.reduce_algebraMap3]
  · exact ⟨c₀, 0, _, by simp, h₀, fun b' h1 h2 h3 => (h ⟨b', h1, h2, h3⟩).elim⟩

theorem IsSeparatingUniformizer.split (hx : x ∈ hScaleBound10 W.toSubring f) : ∃ c₀ μ : W, W.valuation (μ : K) < 1 ∧ ∃ u ∈ hScaleBound10 W.toSubring f,
    ∃ v ∈ hScaleBound10 W.toSubring f, ∃ r ∈ hScaleBound10 W.toSubring f,
      x = algebraMap K L c₀ + ((f - algebraMap K L a) * u + z * v + algebraMap K L μ * r) := by
  obtain ⟨c₀, c₁, x', e, h1, h2⟩ := c.flat ν hx
  have ht := f_sub_const_mem_closure (f := f) a
  have hx' : x' ∈ hScaleBound10 W.toSubring f := by
    have := sub_mem hx (add_mem (algebra_map_mem_integral_closure2 (R := W.toSubring) c₀.2) (mul_mem ht (algebra_map_mem_integral_closure2 c₁.2)))
    rwa [e, add_sub_cancel_left] at this
  have r₀ := val_div_uniformizer_le_one2 c.one (branch_val_lt_one_iff.1 h1).2
  set α : ∀ b' : GoodReductionData L W, b'.1.residueField4 := fun b' => if b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f ∧ b' ≠ b then
    algebraMap _ _ (b.2.ev (b.1.reduce2 x' / b.1.reduce2 z)) else if b'.ring.valuation (f - algebraMap K L a) < 1 then
      b'.1.reduce2 x' / b'.1.reduce2 z else 0 with hα
  obtain ⟨v, hvSpec, h⟩ := exists_integral_closure_approximation ν (branches_near_const_finite ν.tr a) α (fun b' => b'.2.1 (b'.1.reduce2 (f - algebraMap K L a)))
    (fun b' hSubGtOne hSubEqOne => ⟨by
      simp only [hα]
      split_ifs with one_le_I_two alpha_add_three_le_two_pow_I_two
      · exact valuation_constant_le_one _ _
      · by_cases e : b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f
        · obtain rfl : b' = b := by simpa [e] using one_le_I_two
          exact r₀
        · rw [map_div₀, c.unit' hSubGtOne alpha_add_three_le_two_pow_I_two e, div_one]; exact branch_residue_le_one ν.tr hSubEqOne hx'
      · simp, by simp [reduce_f_sub_const_ne_zero hSubGtOne]⟩) fun b₁ n₁ b₂ n₂ k e => by
      by_cases i : b.localizedCoordinateSubring f = b₁.localizedCoordinateSubring f
      · have (b' : GoodReductionData L W) (i : b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f) : b'.2.ev (α b') = b.2.ev (b.1.reduce2 x' / b.1.reduce2 z) := by
          rcases eq_or_ne b' b with rfl | ne
          · simp [hα, c.lt]
          · exact b'.2.ev_eq_of_residue (by simp [hα, i, ne])
        rw [this _ i, this _ (i.trans e)]
      · have i' : ¬ b.localizedCoordinateSubring f = b₂.localizedCoordinateSubring f := e ▸ i
        have l := closure_le_localRing ν.tr (branch_ring_above b₁) k ht
        simp only [hα, i, i', false_and, if_false]
        by_cases j : b₁.ring.valuation (f - algebraMap K L a) < 1
        · rw [if_pos j, if_pos (val_lt_one_of_same_localRing ν.tr (branch_ring_above b₁) (branch_ring_above b₂) e l j)]
          exact residue_ratio_eq_of_same ν.tr k e hx' c.mem (c.unit' (ν.on _ n₁) j i)
        · rw [if_neg j, if_neg fun j' => j (val_lt_one_of_same_localRing ν.tr (branch_ring_above b₂) (branch_ring_above b₁) e.symm
            (show _ ∈ b₂.localizedCoordinateSubring f from e ▸ l) j'), (b₁.2.ev_eq_zero_iff_lt_one (by simp)).2 (by simp),
            (b₂.2.ev_eq_zero_iff_lt_one (by simp)).2 (by simp)]
  obtain ⟨u, hu, μ, hμ, r, hr, e'⟩ := exists_division_mod_maximal_ideal ν a (sub_mem hx' (mul_mem c.mem hvSpec)) fun b' hSubGtOne hSubEqOne => by
    have k := mem_ring_of_sub_lt_one hSubEqOne
    have := h b' ⟨hSubGtOne, hSubEqOne⟩ hSubGtOne k
    rw [b'.1.reduce_sub5 (mem_component_of_mem_integral_closure ν.tr hSubGtOne hx') (mem_component_of_mem_integral_closure ν.tr hSubGtOne (mul_mem c.mem hvSpec)),
      b'.1.residue_mul2 (mem_component_of_mem_integral_closure ν.tr hSubGtOne c.mem) (mem_component_of_mem_integral_closure ν.tr hSubGtOne hvSpec)]
    by_cases i : b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f ∧ b' ≠ b
    · refine b'.2.1.map_sub_lt (h2 b' hSubGtOne i.2 i.1) ?_
      rw [map_mul]
      exact (mul_le_of_le_one_right' (branch_residue_le_one ν.tr k hvSpec)).trans_lt (c.two b' hSubGtOne i.2 i.1).1
    · simp only [hα, i, hSubEqOne, if_true, if_false] at this
      have z0 : b'.1.reduce2 z ≠ 0 := by
        by_cases e : b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f
        · obtain rfl : b' = b := by simpa [e] using i
          exact (order_one_properties c.one).1
        · exact fun z0 => by simpa [z0] using c.unit' hSubGtOne hSubEqOne e
      rw [b'.2.1.map_sub_swap, ← mul_div_cancel₀ (b'.1.reduce2 x') z0, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left' (branch_residue_le_one ν.tr k c.mem)).trans_lt this
  exact ⟨c₀, μ, hμ, u + algebraMap K L c₁, add_mem hu (algebra_map_mem_integral_closure2 c₁.2), v, hvSpec, r, hr, by
    linear_combination e + e'⟩

end ArithmeticCore.Pipeline.PlaneChartConstruction
