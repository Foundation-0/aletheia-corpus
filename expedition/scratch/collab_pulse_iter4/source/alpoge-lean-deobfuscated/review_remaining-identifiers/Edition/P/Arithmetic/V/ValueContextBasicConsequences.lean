/- Reading edition
Unpacks the standing reduction hypotheses into lemmas on branch and place valuation rings,
finiteness of components, integral closures and agreement of residues across a shared
local ring.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.PlaneChartConstruction
open coordinateData.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

class ResidueFieldHypotheses {K : Type} [Field K] (W : ValuationSubring K) : Prop where
  h : HypPrimitiveModel
  rat : ∀ q : ℚ, (q : K) ∈ W
  alg : IsAlgClosed (ResidueField W)
  char : CharZero (ResidueField W)

attribute [instance] ResidueFieldHypotheses.alg ResidueFieldHypotheses.char

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L]
  {W : ValuationSubring K}

theorem residue_field_hypotheses_of_rat_mem (L : Type) [Field L] [Algebra K L] [hasGraphSizeBound K L] (h : HypPrimitiveModel) (r : ∀ q : ℚ, (q : K) ∈ W) : ResidueFieldHypotheses W :=
  ⟨h, r, (h.basic K L W r).1, (h.basic K L W r).2.1⟩

theorem valuation_le_one_iff_mem {U : ValuationSubring L} {x : L} : U.valuation x ≤ 1 ↔ x ∈ U := U.valuation_le_one_iff x

theorem algebra_map_mem_integral_closure2 {R : Subring K} {f : L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ hScaleBound10 R f :=
  isIntegral_algebraMap (x := (⟨_, algebraMap_mem_gen h⟩ : gen R {f}))

theorem generator_mem_integral_closure {R : Subring K} {f : L} : f ∈ hScaleBound10 R f :=
  isIntegral_algebraMap (x := (⟨_, mem_gen_of_mem rfl⟩ : gen R {f}))

theorem valuation_algebra_map_lt_one_iff2 {U : ValuationSubring L} (h : LiesOver3 W U) {a : K} :
    U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have := h a⁻¹
  rw [← valuation_le_one_iff_mem, ← W.valuation_le_one_iff, map_inv₀, map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff]),
    inv_le_one₀ (by simpa [zero_lt_iff])] at this
  rw [← not_le, ← not_le, this]

variable [H : ResidueFieldHypotheses W] {f x y : L} {U U' : ValuationSubring L} {b b' : GoodReductionData L W} {V : ResidualTranscendentalValuation L W}

instance (V : ResidualTranscendentalValuation L W) : hasGraphSizeBound (ResidueField W) V.residueField4 := ((H.h.basic K L W H.rat).2.2.1 V).1

theorem transcendental_residue_of_label_symmetry (h : HasTranscendentalResidue K V.V x) : Transcendental (ResidueField W) (V.reduce2 x) :=
  (((H.h.basic K L W H.rat).2.2.1 V).2.2.1 x).1 h

theorem branch_ring_above (b : GoodReductionData L W) : LiesOver3 W b.ring := ((H.h.basic K L W H.rat).2.2.2.1 b).1

theorem branch_ring_not_symmetric (b : GoodReductionData L W) (x : L) : ¬ HasTranscendentalResidue K b.ring x := (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).1

theorem mem_ring_iff_mem_and_residue_le_one : x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.reduce2 x) ≤ 1 := (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).2.1

theorem branch_val_lt_one_iff : b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.reduce2 x) < 1 :=
  (((H.h.basic K L W H.rat).2.2.2.1 b).2 x).2.2

theorem branch_val_eq_one_iff : b.ring.valuation x = 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.reduce2 x) = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_le_one_iff_mem, mem_ring_iff_mem_and_residue_le_one, ← not_lt (a := b.ring.valuation x), branch_val_lt_one_iff,
    ← not_lt (a := b.2.1 _) (b := 1)]
  tauto

variable (W) in
theorem placeRing_above (Q : Place2 K L) : LiesOver3 W (compositeValuationSubring W Q) := ((H.h.basic K L W H.rat).2.2.2.2 Q).1

variable (W) in
theorem placeRing_not_symmetric (Q : Place2 K L) (x : L) : ¬ HasTranscendentalResidue K (compositeValuationSubring W Q) x := (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).1

theorem mem_placeRing_iff2 {Q : Place2 K L} : x ∈ compositeValuationSubring W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W :=
  (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).2.1

theorem placeRing_val_lt_one {Q : Place2 K L} (h : Q.1 x < 1) : (compositeValuationSubring W Q).valuation x < 1 :=
  (((H.h.basic K L W H.rat).2.2.2.2 Q).2 x).2.2.2 ⟨h.le, by simp [(Q.ev_eq_zero_iff_lt_one h.le).2 h]⟩

variable (hf : Transcendental K f)
include hf

theorem components_finite : (residualTranscendenceLocus W f).Finite := (H.h.closure K L W H.rat f hf).1

include H in
theorem mem_integral_closure_iff_bounded_at_places : x ∈ hScaleBound10 (⊤ : Subring K) f ↔ ∀ Q : Place2 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1 :=
  (H.h.closure K L W H.rat f hf).2.2.2.1 x

theorem mem_integral_closure_iff_valuation_bounds : x ∈ hScaleBound10 W.toSubring f ↔ (∀ Q : Place2 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) ∧ ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V := by
  rw [← mem_integral_closure_iff_bounded_at_places (W := W) hf]; exact (H.h.closure K L W H.rat f hf).2.2.2.2.1 x

theorem mem_component_of_mem_integral_closure (hV : V ∈ residualTranscendenceLocus W f) (h : x ∈ hScaleBound10 W.toSubring f) : x ∈ V.V := ((mem_integral_closure_iff_valuation_bounds hf).1 h).2 V hV

theorem mem_local_ring_iff_exists_denominator2 (hU : LiesOver3 W U) (h : f ∈ U) :
    x ∈ localizedCoordinateSubring W f U ↔ ∃ s ∈ hScaleBound10 W.toSubring f, U.valuation s = 1 ∧ s * x ∈ hScaleBound10 W.toSubring f :=
  (H.h.valuationBounds K L W H.rat f hf U hU).1 f (.inl rfl) h x

theorem closure_le_localRing (hU : LiesOver3 W U) (h : f ∈ U) : hScaleBound10 W.toSubring f ≤ localizedCoordinateSubring W f U := fun x hx =>
  (mem_local_ring_iff_exists_denominator2 hf hU h).2 ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩

theorem mem_valuation_subring_of_mem_local_ring (hU : LiesOver3 W U) (h : x ∈ localizedCoordinateSubring W f U) : x ∈ U := (H.h.valuationBounds K L W H.rat f hf U hU).2.2.1 h

theorem inv_mem_local_ring_of_valuation_eq_one (hU : LiesOver3 W U) (h : x ∈ localizedCoordinateSubring W f U) (h' : U.valuation x = 1) : x⁻¹ ∈ localizedCoordinateSubring W f U :=
  (H.h.valuationBounds K L W H.rat f hf U hU).2.2.2.1 x h h'

theorem local_ring_inv_eq (hU : LiesOver3 W U) : localizedCoordinateSubring W f⁻¹ U = localizedCoordinateSubring W f U := (H.h.valuationBounds K L W H.rat f hf U hU).2.1

theorem val_lt_one_of_same_localRing (hU : LiesOver3 W U) (hU' : LiesOver3 W U') (e : localizedCoordinateSubring W f U = localizedCoordinateSubring W f U') (h : x ∈ localizedCoordinateSubring W f U)
    (h' : U.valuation x < 1) : U'.valuation x < 1 :=
  ((((H.h.valuationBounds K L W H.rat f hf U hU).2.2.2.2.2.2.2.1 U' hU').1 e) x h).2 h'

theorem valuation_eq_one_of_local_ring_eq (hU : LiesOver3 W U) (hU' : LiesOver3 W U') (e : localizedCoordinateSubring W f U = localizedCoordinateSubring W f U') (h : x ∈ localizedCoordinateSubring W f U)
    (h' : U.valuation x = 1) : U'.valuation x = 1 :=
  (valuation_le_one_iff_mem.2 (mem_valuation_subring_of_mem_local_ring hf hU' (e ▸ h))).antisymm (not_lt.1 fun c => (val_lt_one_of_same_localRing hf hU' hU e.symm (e ▸ h) c).ne h')

theorem mem_of_same_localRing (hU : LiesOver3 W U) (hU' : LiesOver3 W U') (e : localizedCoordinateSubring W f U = localizedCoordinateSubring W f U') (h : f ∈ U) : f ∈ U' :=
  mem_valuation_subring_of_mem_local_ring hf hU' (e ▸ closure_le_localRing hf hU h generator_mem_integral_closure)

theorem branch_residue_le_one (h : f ∈ b.ring) (hx : x ∈ hScaleBound10 W.toSubring f) : b.2.1 (b.1.reduce2 x) ≤ 1 :=
  (mem_ring_iff_mem_and_residue_le_one.1 (mem_valuation_subring_of_mem_local_ring hf (branch_ring_above b) (closure_le_localRing hf (branch_ring_above b) h hx))).2

omit hf in
theorem reduce_sub_algebraMap (h : x ∈ V.V) (a : W) :
    V.reduce2 (x - algebraMap K L a) = V.reduce2 x - algebraMap _ _ (residue W a) := by
  rw [V.reduce_sub5 h ((V.above _).2 a.2), V.reduce_algebraMap3]

omit hf in
theorem exists_scalar_approximation (h : x ∈ b.ring) : ∃ a : W, b.ring.valuation (x - algebraMap K L a) < 1 := by
  obtain ⟨h1, h2⟩ := mem_ring_iff_mem_and_residue_le_one.1 h
  obtain ⟨a, e⟩ := residue_surjective (b.2.ev (b.1.reduce2 x))
  exact ⟨a, branch_val_lt_one_iff.2 ⟨sub_mem h1 ((b.1.above _).2 a.2), by rw [reduce_sub_algebraMap h1, e]; exact b.2.valuation_sub_ev_lt_one h2⟩⟩

theorem residue_ev_eq_of_local_ring_eq (h : f ∈ b.ring) (e : b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f) (hx : x ∈ b.localizedCoordinateSubring f) :
    b.2.ev (b.1.reduce2 x) = b'.2.ev (b'.1.reduce2 x) := by
  have m := mem_valuation_subring_of_mem_local_ring hf (branch_ring_above b) hx
  have m' := mem_valuation_subring_of_mem_local_ring hf (branch_ring_above b') (show x ∈ b'.localizedCoordinateSubring f from e ▸ hx)
  obtain ⟨a, ha⟩ := exists_scalar_approximation m
  have ha' := val_lt_one_of_same_localRing hf (branch_ring_above b) (branch_ring_above b') e
    (sub_mem hx (closure_le_localRing hf (branch_ring_above b) h (algebra_map_mem_integral_closure2 a.2))) ha
  have h1 := (branch_val_lt_one_iff.1 ha).2
  have h2 := (branch_val_lt_one_iff.1 ha').2
  rw [reduce_sub_algebraMap (mem_ring_iff_mem_and_residue_le_one.1 m).1] at h1
  rw [reduce_sub_algebraMap (mem_ring_iff_mem_and_residue_le_one.1 m').1] at h2
  rw [b.2.ev_eq_of_residue h1, b'.2.ev_eq_of_residue h2]

theorem residue_ratio_eq_of_same (h : f ∈ b.ring) (e : b.localizedCoordinateSubring f = b'.localizedCoordinateSubring f) (hx : x ∈ hScaleBound10 W.toSubring f) (hy : y ∈ hScaleBound10 W.toSubring f)
    (hu : b.2.1 (b.1.reduce2 y) = 1) : b.2.ev (b.1.reduce2 x / b.1.reduce2 y) = b'.2.ev (b'.1.reduce2 x / b'.1.reduce2 y) := by
  have x1 := closure_le_localRing hf (branch_ring_above b) h hx
  have hYVal := closure_le_localRing hf (branch_ring_above b) h hy
  have u1 := branch_val_eq_one_iff.2 ⟨(mem_ring_iff_mem_and_residue_le_one.1 (mem_valuation_subring_of_mem_local_ring hf (branch_ring_above b) hYVal)).1, hu⟩
  have hBranchVal := (branch_val_eq_one_iff.1 (valuation_eq_one_of_local_ring_eq hf (branch_ring_above b) (branch_ring_above b') e hYVal u1)).2
  rw [← b.1.reduce_div (mem_ring_iff_mem_and_residue_le_one.1 (mem_valuation_subring_of_mem_local_ring hf (branch_ring_above b) x1)).1 (b.1.reduce_ne_zero_iff.1 fun c => by simp [c] at hu),
    ← b'.1.reduce_div (mem_ring_iff_mem_and_residue_le_one.1 (mem_valuation_subring_of_mem_local_ring hf (branch_ring_above b') (show x ∈ b'.localizedCoordinateSubring f from e ▸ x1))).1
      (b'.1.reduce_ne_zero_iff.1 fun c => by simp [c] at hBranchVal), div_eq_mul_inv]
  exact residue_ev_eq_of_local_ring_eq hf h e (mul_mem x1 (inv_mem_local_ring_of_valuation_eq_one hf (branch_ring_above b) hYVal u1))

theorem exists_scalar_normalizing_integral_element (x0 : x ≠ 0) (hx : ∀ Q : Place2 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) : ∃ μ : K, μ ≠ 0 ∧
    (∃ V ∈ residualTranscendenceLocus W f, V.V.valuation x = V.V.valuation (algebraMap K L μ)) ∧
      x / algebraMap K L μ ∈ hScaleBound10 W.toSubring f := by
  choose a ha using fun V : ResidualTranscendentalValuation L W => ((H.h.basic K L W H.rat).2.2.1 V).2.1 x
  have a0 (V) : a V ≠ 0 := fun c => x0 (by simpa [c] using ha V)
  obtain ⟨V₀, h₀, hm⟩ := Set.exists_max_image _ (fun V => W.valuation (a V)) (components_finite (W := W) hf)
    (H.h.closure K L W H.rat f hf).2.1
  refine ⟨a V₀, a0 _, ⟨V₀, h₀, ha _⟩, (mem_integral_closure_iff_valuation_bounds hf).2 ⟨fun Q hQ => ?_, fun V hV => ?_⟩⟩
  · rw [map_div₀, Q.2.2 _ (a0 _), div_one]; exact hx Q hQ
  · rw [← valuation_le_one_iff_mem, map_div₀, ha, ← map_div₀, ← map_div₀, valuation_le_one_iff_mem, V.above, ← W.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hm V hV) zero_le

theorem lambda_lt_size (hx : x ∈ hScaleBound10 W.toSubring f) (h : ∀ V ∈ residualTranscendenceLocus W f, V.reduce2 x = 0) :
    ∃ μ : W, W.valuation (μ : K) < 1 ∧ ∃ r ∈ hScaleBound10 W.toSubring f, x = algebraMap K L μ * r := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact ⟨0, by simp, 0, zero_mem _, by simp⟩
  obtain ⟨μ, hMuMem, ⟨V, hV, e⟩, m⟩ := exists_scalar_normalizing_integral_element (W := W) hf x0 ((mem_integral_closure_iff_valuation_bounds hf).1 hx).1
  have := (valuation_algebra_map_lt_one_iff2 V.above).1 (e ▸ (V.reduce_eq_zero_iff2 (mem_component_of_mem_integral_closure hf hV hx)).1 (h V hV))
  exact ⟨⟨μ, (W.valuation_le_one_iff _).1 this.le⟩, this, _, m, (mul_div_cancel₀ _ (by simpa)).symm⟩

end ArithmeticCore.Pipeline.PlaneChartConstruction
