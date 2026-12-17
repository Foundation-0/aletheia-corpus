/- Reading edition
Studies when scaled shifts (x − t)/e are units in rings from residue places, proving
finiteness of non-flat places and criteria showing flatness holds away from poles and
exceptional values.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

namespace ArithmeticCore.Pipeline.SemistableReduction3
open coordinateData.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

def baseChange3 (x : L) (t e : K) : L := (x - algebraMap K L t) / algebraMap K L e

def Flat (x : L) (T : Finset K) (O : Subring L) : Prop := ∀ t ∈ T, ∃ e, IsSubringUnit O (baseChange3 x t e)

variable {x f y : L} {T : Finset K} {a t e e' : K}

theorem isSubringUnit_iff_valuation_eq_one {U : ValuationSubring L} : IsSubringUnit U.toSubring y ↔ U.valuation y = 1 := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    have a1 := (U.valuation_le_one_iff y).2 h1
    have a2 := (U.valuation_le_one_iff y⁻¹).2 h2
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h0))] at a2
    exact le_antisymm a1 a2
  · intro h
    exact ⟨fun z => by simp [z] at h, (U.valuation_le_one_iff y).1 h.le,
      (U.valuation_le_one_iff y⁻¹).1 (by simp [h])⟩

theorem isSubringUnit_mono {O O' : Subring L} (h : O ≤ O') (u : IsSubringUnit O y) : IsSubringUnit O' y := ⟨u.1, h u.2.1, h u.2.2⟩

theorem Flat.mono {O O' : Subring L} (h : O ≤ O') (u : Flat x T O) : Flat x T O' :=
  fun t ht => (u t ht).imp fun _ => isSubringUnit_mono h

theorem ne_zero_of_ratio_scalar_ne_zero (h : baseChange3 x t e ≠ 0) : x - algebraMap K L t ≠ 0 ∧ algebraMap K L e ≠ 0 := by
  simpa only [baseChange3, div_ne_zero_iff] using h

theorem ratio_scalar_eq_affine (x : L) (a t : K) (he : e ≠ 0) (e' : K) :
    baseChange3 x t e' = baseChange3 x a e * algebraMap K L (e / e') + algebraMap K L ((a - t) / e') := by
  have : algebraMap K L e ≠ 0 := (map_ne_zero _).2 he
  simp only [baseChange3, map_div₀, map_sub]
  rw [div_mul_div_cancel₀ this, ← add_div, sub_add_sub_cancel]

theorem unit_of_larger_ring_unit {U V : ValuationSubring L} (hU : LiesOver3 W U) (hV : LiesOver3 W V) (h : U.toSubring ≤ V.toSubring)
    (h1 : IsSubringUnit V.toSubring (baseChange3 x t e)) (h2 : IsSubringUnit U.toSubring (baseChange3 x t e')) :
    IsSubringUnit U.toSubring (baseChange3 x t e) := by
  obtain ⟨n1, hnSpec⟩ := ne_zero_of_ratio_scalar_ne_zero h1.1
  have hSecondSpec := (ne_zero_of_ratio_scalar_ne_zero h2.1).2
  have c1 : algebraMap K L (e' / e) = baseChange3 x t e * (baseChange3 x t e')⁻¹ := by
    simp only [baseChange3, map_div₀]; field_simp
  have c2 : algebraMap K L (e / e') = (baseChange3 x t e)⁻¹ * baseChange3 x t e' := by
    simp only [baseChange3, map_div₀]; field_simp
  have d1 : algebraMap K L (e' / e) ∈ U.toSubring := (hU _).2 ((hV _).1 (c1 ▸ mul_mem h1.2.1 (h h2.2.2)))
  have d2 : algebraMap K L (e / e') ∈ U.toSubring := (hU _).2 ((hV _).1 (c2 ▸ mul_mem h1.2.2 (h h2.2.1)))
  refine ⟨h1.1, ?_, ?_⟩
  · simpa only [c1, inv_mul_cancel_right₀ h2.1] using mul_mem d1 h2.2.1
  · simpa only [c2, mul_inv_cancel_right₀ h2.1] using mul_mem d2 h2.2.2

theorem valuation_eq_one_of_labelSymmetry {V : ValuationSubring L} (h : HasTranscendentalResidue K V y) : V.valuation y = 1 :=
  le_antisymm ((V.valuation_le_one_iff y).2 h.1) (by simpa using h.2 0)

theorem scale_ne_zero_of_symmetric {V : ValuationSubring L} (h : HasTranscendentalResidue K V (baseChange3 x a e)) : e ≠ 0 :=
  (map_ne_zero _).1 (ne_zero_of_ratio_scalar_ne_zero (isSubringUnit_iff_valuation_eq_one.2 (valuation_eq_one_of_labelSymmetry h)).1).2

theorem div_mem_of_labelSymmetry {V : ValuationSubring L} (hV : LiesOver3 W V) (h : HasTranscendentalResidue K V (baseChange3 x a e)) (m : baseChange3 x t e' ∈ V) :
    e / e' ∈ W ∧ (a - t) / e' ∈ W := by
  have e0 := scale_ne_zero_of_symmetric h
  have n : algebraMap K L e ≠ 0 := (map_ne_zero _).2 e0
  have k : baseChange3 x t e' = (baseChange3 x a e - algebraMap K L ((t - a) / e)) * algebraMap K L (e / e') := by
    simp only [baseChange3, map_div₀, map_sub]
    rw [← sub_div, div_mul_div_cancel₀ n, sub_sub_sub_cancel_right]
  have m1 : algebraMap K L (e / e') ∈ V := by
    rw [← V.valuation_le_one_iff] at m ⊢
    rw [k, map_mul] at m
    exact (le_mul_of_one_le_left' (h.2 _)).trans m
  refine ⟨(hV _).1 m1, (hV _).1 ?_⟩
  have := sub_mem m (mul_mem h.1 m1)
  rwa [ratio_scalar_eq_affine x a t e0 e', add_sub_cancel_left] at this

theorem algebraMap_mem_compare (U : ValuationSubring L) (ha : a ∈ W) : algebraMap K L a ∈ localizedCoordinateSubring W f U := by
  have k : ∀ φ : L, ∀ z ∈ gen W.toSubring {φ}, z ∈ hScaleBound10 W.toSubring φ := fun φ z hz =>
    mem_integralClosureOfGenerator_iff.2 (isIntegral_algebraMap (x := (⟨z, hz⟩ : gen W.toSubring {φ})))
  obtain ⟨φ, p1, p2⟩ : ∃ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U :=
    (U.mem_or_inv_mem f).elim (fun h => ⟨_, .inl rfl, h⟩) fun h => ⟨_, .inr rfl, h⟩
  exact Subring.subset_closure ⟨φ, p1, p2, 1, one_mem _, map_one _, by
    rw [one_mul]; exact k _ _ (algebraMap_mem_gen ha)⟩

variable [IsAlgClosed K] [hasGraphSizeBound K L]

omit [IsAlgClosed K] [hasGraphSizeBound K L] in
theorem valuation_eq_one5 (Q : Place2 K L) (h : ¬ (1 < Q.1 x ∨ Q.ev x ∈ T)) (ht : t ∈ T) (he : e ≠ 0) : Q.1 (baseChange3 x t e) = 1 := by
  rw [baseChange3, map_div₀, Q.2.2 e he, div_one]
  rw [not_or, not_lt] at h
  refine le_antisymm ((Q.1.map_sub _ _).trans (max_le h.1 (valuation_constant_le_one Q t))) (not_lt.1 fun c => h.2 ?_)
  rwa [Q.ev_eq_of_residue c]

theorem exists_finset_poles_or_values (hx : Transcendental K x) (T : Finset K) :
    ∃ A : Finset (Place2 K L), ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T := by
  have : {P : Place2 K L | 1 < P.1 x ∨ P.ev x ∈ T}.Finite :=
    (finite_evaluation_fibers hx (T.finite_toSet.insert 0)).subset fun P hP => hP.imp P.ev_eq_zero_of_one_lt id
  exact ⟨this.toFinset, fun P => this.mem_toFinset⟩

variable [CharZero K] (h : HypFiniteUnionOfResidualLoci) (hq : ∀ q : ℚ, (q : K) ∈ W)
include h hq

theorem ring_le_valuationSubring (b : GoodReductionData L W) : b.ring.toSubring ≤ b.1.V.toSubring := fun y hy =>
  ((((h.basic K L W hq).2.2.2.1 b).2 y).2.1.1 hy).1

theorem unit_iff_residue_val_eq_one (b : GoodReductionData L W) (hy : b.1.V.valuation y = 1) :
    IsSubringUnit b.ring.toSubring y ↔ b.2.1 (b.1.reduce2 y) = 1 := by
  obtain ⟨-, hYLeft, hYRight⟩ := ((h.basic K L W hq).2.2.2.1 b).2 y
  have m := (b.1.V.valuation_le_one_iff y).1 hy.le
  rw [isSubringUnit_iff_valuation_eq_one, eq_iff_le_not_lt, eq_iff_le_not_lt, hYRight, ValuationSubring.valuation_le_one_iff, hYLeft]
  simp only [m, true_and]

theorem exists_ratio_scalar_valuation_one (hx : Transcendental K x) (V : ResidualTranscendentalValuation L W) (t : K) : ∃ e, V.V.valuation (baseChange3 x t e) = 1 := by
  obtain ⟨e, he⟩ := ((h.basic K L W hq).2.2.1 V).2.1 (x - algebraMap K L t)
  refine ⟨e, ?_⟩
  rw [baseChange3, map_div₀, ← he, div_self ((map_ne_zero _).2 (sub_ne_zero.2 fun c => transcendental_iff_not_constant.1 hx ⟨t, c.symm⟩))]

theorem finite_nonflat_residue_places (hx : Transcendental K x) (T : Finset K) (V : ResidualTranscendentalValuation L W) :
    ∃ S : Finset (Place2 (ResidueField W) V.residueField4), ∀ P, P ∈ S ↔ ¬ Flat x T (GoodReductionData.ring ⟨V, P⟩).toSubring := by
  obtain ⟨hBasicFirst, -, hBasicForV, -⟩ := h.basic K L W hq
  have hVLeft := (hBasicForV V).1
  choose e he using exists_ratio_scalar_valuation_one h hq hx V
  have : {P : Place2 (ResidueField W) V.residueField4 | ¬ Flat x T (GoodReductionData.ring ⟨V, P⟩).toSubring}.Finite := by
    refine (T.finite_toSet.biUnion fun t _ => finite_valuation_ne_one3 (k := ResidueField W) (V.reduce_ne_zero_iff.2 (he t))).subset
      fun P hP => by_contra fun c => hP fun t ht => ⟨e t, (unit_iff_residue_val_eq_one h hq ⟨V, P⟩ (he t)).2 (by_contra fun n => c ?_)⟩
    exact Set.mem_biUnion ht n
  exact ⟨this.toFinset, fun P => this.mem_toFinset⟩

theorem not_flat_of_residue_ne_one (b : GoodReductionData L W) (ht : t ∈ T) (h1 : b.1.V.valuation (baseChange3 x t e) = 1)
    (h2 : b.2.1 (b.1.reduce2 (baseChange3 x t e)) ≠ 1) : ¬ Flat x T b.ring.toSubring := fun c => by
  obtain ⟨e', u⟩ := c t ht
  exact h2 ((unit_iff_residue_val_eq_one h hq b h1).1
    (unit_of_larger_ring_unit ((h.basic K L W hq).2.2.2.1 b).1 b.1.above (ring_le_valuationSubring h hq b) (isSubringUnit_iff_valuation_eq_one.2 h1) u))

theorem not_flat_of_pole_or_exceptional (hT : T.Nonempty) (Q : Place2 K L) (hQ : 1 < Q.1 x ∨ Q.ev x ∈ T) :
    ¬ Flat x T (compositeValuationSubring W Q).toSubring := fun c => by
  have k := ((h.basic K L W hq).2.2.2.2 Q).2
  have one : ∀ t ∈ T, Q.1 (x - algebraMap K L t) = 1 := fun t ht => by
    obtain ⟨e, u0, u1, hcSpec⟩ := c t ht
    have a1 := ((k _).2.1.1 u1).1
    have a2 := ((k _).2.1.1 hcSpec).1
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0))] at a2
    have := le_antisymm a1 a2
    rwa [baseChange3, map_div₀, Q.2.2 e ((map_ne_zero _).1 (ne_zero_of_ratio_scalar_ne_zero u0).2), div_one] at this
  obtain ⟨t, ht⟩ := hT
  have le : Q.1 x ≤ 1 := by
    simpa using (Q.1.map_add (x - algebraMap K L t) (algebraMap K L t)).trans (max_le (one t ht).le (valuation_constant_le_one Q t))
  exact (Q.valuation_sub_ev_lt_one le).ne (one _ (hQ.resolve_left le.not_gt))

theorem flat_of_flat_ring (hf : Transcendental K f) (b : GoodReductionData L W) (ha : a ∈ T) (hm : HasTranscendentalResidue K b.1.V (baseChange3 x a e))
    (ho : baseChange3 x a e ∈ b.localizedCoordinateSubring f ∨ (baseChange3 x a e)⁻¹ ∈ b.localizedCoordinateSubring f) (c : Flat x T b.ring.toSubring) : Flat x T (b.localizedCoordinateSubring f) := by
  have hb := ((h.basic K L W hq).2.2.2.1 b).1
  have k := (h.valuationBounds K L W hq f hf b.ring hb).2.2.2.1
  obtain ⟨e₀, u₀⟩ := c a ha
  have u := isSubringUnit_iff_valuation_eq_one.1 (unit_of_larger_ring_unit hb b.1.above (ring_le_valuationSubring h hq b) (isSubringUnit_iff_valuation_eq_one.2 (valuation_eq_one_of_labelSymmetry hm)) u₀)
  have z : baseChange3 x a e ∈ b.localizedCoordinateSubring f := ho.elim id fun i => by
    simpa only [inv_inv, GoodReductionData.localizedCoordinateSubring] using k _ i (by simp [u])
  intro t ht
  obtain ⟨e', u'⟩ := c t ht
  obtain ⟨g1, g2⟩ := div_mem_of_labelSymmetry b.1.above hm (ring_le_valuationSubring h hq b u'.2.1)
  have m : baseChange3 x t e' ∈ b.localizedCoordinateSubring f := by
    rw [ratio_scalar_eq_affine x a t (scale_ne_zero_of_symmetric hm) e']
    exact add_mem (mul_mem z (algebraMap_mem_compare _ g1)) (algebraMap_mem_compare _ g2)
  exact ⟨e', u'.1, m, k _ m (isSubringUnit_iff_valuation_eq_one.1 u')⟩

theorem flat_of_unique_cover (hx : Transcendental K x) (hf : Transcendental K f) (b : GoodReductionData L W)
    (h1 : ∀ b' : GoodReductionData L W, b'.1 ∈ residualTranscendenceLocus W f → b'.localizedCoordinateSubring f = b.localizedCoordinateSubring f → b' = b)
    (h2 : ∀ Q : Place2 K L, localizedCoordinateSubring W f (compositeValuationSubring W Q) = b.localizedCoordinateSubring f → ¬ (1 < Q.1 x ∨ Q.ev x ∈ T)) : Flat x T b.ring.toSubring := by
  obtain ⟨hb, hb'⟩ := (h.basic K L W hq).2.2.2.1 b
  refine Flat.mono (h.valuationBounds K L W hq f hf b.ring hb).2.2.1 fun t ht => ?_
  obtain ⟨e, he⟩ := exists_ratio_scalar_valuation_one h hq hx b.1 t
  have u := isSubringUnit_iff_valuation_eq_one.2 he
  have e0 : e ≠ 0 := (map_ne_zero _).1 (ne_zero_of_ratio_scalar_ne_zero u.1).2
  have k := h.locality K L W hq f hf b.ring hb (hb' f).1
  refine ⟨e, u.1, k _ (fun b' a1 a2 => ?_) fun Q a => ?_, k _ (fun b' a1 a2 => ?_) fun Q a => ?_⟩
  · rw [h1 b' a1 a2]; exact u.2.1
  · exact (valuation_eq_one5 Q (h2 Q a) ht e0).le
  · rw [h1 b' a1 a2]; exact u.2.2
  · rw [map_inv₀, valuation_eq_one5 Q (h2 Q a) ht e0, inv_one]

end ArithmeticCore.Pipeline.SemistableReduction3
