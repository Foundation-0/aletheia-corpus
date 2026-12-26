/- Reading edition
Studies translated and rescaled generators and bounds sums of residue field extension
degrees for separated centers by 2g − 2 plus the number of exceptional places.
-/

import P.Arithmetic.F.FlatnessOfScaledShifts

namespace ArithmeticCore.Pipeline.SemistableReduction3
open coordinateData.V IsLocalRing IntermediateField Module
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {x : L} {T : Finset K}
  {a t e e' : K}

theorem residue_mem_adjoin_scaled_generator (V : ResidualTranscendentalValuation L W) (h : HasTranscendentalResidue K V.V (baseChange3 x a e)) (m : baseChange3 x t e' ∈ V.V) :
    V.reduce2 (baseChange3 x t e') ∈ (ResidueField W)⟮V.reduce2 (baseChange3 x a e)⟯ := by
  obtain ⟨g1, g2⟩ := div_mem_of_labelSymmetry V.above h m
  rw [ratio_scalar_eq_affine x a t (scale_ne_zero_of_symmetric h) e', V.residue_add2 (mul_mem h.1 ((V.above _).2 g1)) ((V.above _).2 g2),
    V.residue_mul2 h.1 ((V.above _).2 g1), V.reduce_algebraMap3 ⟨_, g1⟩, V.reduce_algebraMap3 ⟨_, g2⟩]
  exact add_mem (mul_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)) (_root_.algebraMap_mem _ _)

theorem scaled_generator_change_center (x : L) (a t e : K) : baseChange3 x t e = baseChange3 x a e - algebraMap K L ((t - a) / e) := by
  simp only [baseChange3, map_div₀, map_sub]
  rw [← sub_div, sub_sub_sub_cancel_right]

theorem adjoin_scaled_generator_eq (he : e ≠ 0) : K⟮baseChange3 x a e⟯ = K⟮x⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
  · exact div_mem (sub_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)) (_root_.algebraMap_mem _ _)
  · have : baseChange3 x a e * algebraMap K L e + algebraMap K L a ∈ K⟮baseChange3 x a e⟯ :=
      add_mem (mul_mem (mem_adjoin_simple_self _ _) (_root_.algebraMap_mem _ _)) (_root_.algebraMap_mem _ _)
    have n : baseChange3 x a e * algebraMap K L e + algebraMap K L a = x := by
      rw [baseChange3, div_mul_cancel₀ _ ((map_ne_zero _).2 he), sub_add_cancel]
    rwa [n] at this

theorem valuation_le_of_div_mem (h : e / e' ∈ W) (he : e' ≠ 0) : W.valuation e ≤ W.valuation e' := by
  rwa [← W.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 he))] at h

variable [IsAlgClosed K] [hasGraphSizeBound K L]

omit [hasGraphSizeBound K L] in
theorem transcendental_scaled_generator (hx : Transcendental K x) (he : e ≠ 0) : Transcendental K (baseChange3 x a e) := transcendental_of_not_constant fun c hc => by
  refine hx ?_
  have : x = algebraMap K L (c * e + a) := by
    rw [map_add, map_mul, hc, baseChange3, div_mul_cancel₀ _ ((map_ne_zero _).2 he), sub_add_cancel]
  exact this ▸ isAlgebraic_algebraMap _

variable [CharZero K] (h : HypFiniteUnionOfResidualLoci) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem degree_mul_card_sub_one_le (V : ResidualTranscendentalValuation L W) (ha : a ∈ T) (hm : HasTranscendentalResidue K V.V (baseChange3 x a e)) (E : Finset K) (hE : E ⊆ T)
    (h1 : ∀ t ∈ E, (t - a) / e ∈ W) (h2 : ∀ t ∈ E, ∀ t' ∈ E, t ≠ t' → W.valuation e ≤ W.valuation (t - t'))
    (S : Finset (Place2 (ResidueField W) V.residueField4)) (hS : ∀ P, ¬ Flat x T (GoodReductionData.ring ⟨V, P⟩).toSubring → P ∈ S) :
    (finrank (ResidueField W)⟮V.reduce2 (baseChange3 x a e)⟯ V.residueField4 : ℤ) * (E.card - 1) ≤ 2 * V.g - 2 + S.card := by
  obtain ⟨basisData, i0, hBasicSpec, -⟩ := h.basic K L W hq
  have hSpecV := (hBasicSpec V).1
  have tr := ((hBasicSpec V).2.2.1 _).1 hm
  obtain ⟨_, H⟩ := h.fiberCardinality _ _ _ tr
  let ρ : E → ResidueField W := fun t => residue W ⟨_, h1 t t.2⟩
  have inj : Function.Injective ρ := fun t t' c => by_contra fun n => by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, W.valuation_lt_one_iff] at c
    change W.valuation ((t - a) / e - (t' - a) / e) < 1 at c
    rw [← sub_div, sub_sub_sub_cancel_right, map_div₀,
      div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (scale_ne_zero_of_symmetric hm)))] at c
    exact c.not_ge (h2 t t.2 t' t'.2 fun z => n (Subtype.ext z))
  obtain ⟨A, hA⟩ := exists_finset_poles_or_values tr (Finset.univ.image ρ)
  have k := (H _ A hA).1
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe] at k
  have sub : A ⊆ S := fun P hP => hS P <| by
    rcases lt_or_ge 1 (P.1 (V.reduce2 (baseChange3 x a e))) with c | c
    · exact not_flat_of_residue_ne_one h hq ⟨V, P⟩ ha (valuation_eq_one_of_labelSymmetry hm) c.ne'
    · obtain ⟨t, -, ht⟩ := Finset.mem_image.1 (((hA P).1 hP).resolve_left c.not_gt)
      have m := (V.above _).2 (h1 t t.2)
      refine not_flat_of_residue_ne_one h hq ⟨V, P⟩ (hE t.2) (e := e) ?_ (ne_of_lt ?_)
      · rw [scaled_generator_change_center x a]
        exact le_antisymm ((V.V.valuation_le_one_iff _).2 (sub_mem hm.1 m)) (hm.2 _)
      · change P.1 (V.reduce2 _) < 1
        rw [scaled_generator_change_center x a, V.reduce_sub5 hm.1 m, V.reduce_algebraMap3 ⟨_, h1 t t.2⟩]
        have := P.valuation_sub_ev_lt_one c
        rwa [← ht] at this
  have := Finset.card_le_card sub
  unfold ResidualTranscendentalValuation.g
  omega

theorem weightedComponent (V : ResidualTranscendentalValuation L W) (a : K → K) (D : Finset K) (hD : ∀ c ∈ D, c ∈ T ∧ a c ∈ T)
    (hm : ∀ c ∈ D, HasTranscendentalResidue K V.V (baseChange3 x (a c) (c - a c))) (h1 : ∀ c ∈ D, ∀ c' ∈ D, c ≠ c' →
      W.valuation (c - a c) ≤ W.valuation (c - c') ∨ W.valuation (c' - a c') ≤ W.valuation (c' - c))
    {c₀ : K} (h0 : c₀ ∈ D) (h2 : a c₀ ∉ D) (h3 : ∀ c ∈ D, W.valuation (c - a c) ≤ W.valuation (c - a c₀))
    (S : Finset (Place2 (ResidueField W) V.residueField4)) (hS : ∀ P, ¬ Flat x T (GoodReductionData.ring ⟨V, P⟩).toSubring → P ∈ S) :
    ∑ c ∈ D, (finrank (ResidueField W)⟮V.reduce2 (baseChange3 x (a c) (c - a c))⟯ V.residueField4 : ℤ) ≤ 2 * V.g - 2 + S.card := by
  have r : ∀ c ∈ D, W.valuation (c₀ - a c₀) ≤ W.valuation (c - a c) := fun c hc =>
    valuation_le_of_div_mem (div_mem_of_labelSymmetry V.above (hm c₀ h0) (hm c hc).1).1 (scale_ne_zero_of_symmetric (hm c hc))
  have k := degree_mul_card_sub_one_le h hq V (hD c₀ h0).2 (hm c₀ h0) (insert (a c₀) D)
    (Finset.insert_subset (hD c₀ h0).2 fun c hc => (hD c hc).1) (fun t ht => ?_) (fun t ht t' ht' n => ?_) S hS
  · rw [Finset.card_insert_of_notMem h2, Nat.cast_add_one, add_sub_cancel_right, mul_comm, ← nsmul_eq_mul,
      ← Finset.sum_const] at k
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun c hc => ?_)) k
    rw [le_antisymm (adjoin_simple_le_iff.2 (residue_mem_adjoin_scaled_generator V (hm c₀ h0) (hm c hc).1))
      (adjoin_simple_le_iff.2 (residue_mem_adjoin_scaled_generator V (hm c hc) (hm c₀ h0).1))]
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · simp
    · obtain ⟨g1, g2⟩ := div_mem_of_labelSymmetry V.above (hm t ht) (hm c₀ h0).1
      simpa only [← add_div, sub_add_sub_cancel] using add_mem g1 g2
  · rcases Finset.mem_insert.1 ht with rfl | ht <;> rcases Finset.mem_insert.1 ht' with rfl | ht'
    · exact (n rfl).elim
    · rw [W.valuation.map_sub_swap _ t']; exact (r _ ht').trans (h3 _ ht')
    · exact (r _ ht).trans (h3 _ ht)
    · rcases h1 t ht t' ht' n with c | c
      · exact (r _ ht).trans c
      · rw [W.valuation.map_sub_swap _ t']; exact (r _ ht').trans c

end ArithmeticCore.Pipeline.SemistableReduction3
