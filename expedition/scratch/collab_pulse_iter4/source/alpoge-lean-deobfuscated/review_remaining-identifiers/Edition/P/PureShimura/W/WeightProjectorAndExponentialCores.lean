/- Reading edition
Restates in the core context the existence of bounded p-adic weight projectors and the
conjugation and congruence bounds for exponentials of small nilpotents.
-/

import P.PureShimura.P.PadicNilpotentExponentialsAndWeights
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.NilpotentWeightDecomposition
open Matrix Finset PureShimura2.L CellAssignment ModularImageIndex
section
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] {v : Val K} {x y y' z h : Vec2 n K} {g g' : GL (Fin n) K} {c : ℕ}
  {i k : ℤ} {r r' b : ℝ}
omit [CharZero K]
end
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t g : padicGL n l} (d : SameWeightHeightLe L l c a β B δ w t)
  {y : Vec2 n ℚ_[l]}
theorem weight_projectors_core [PureShimuraBounds2.T.Sc] (intervalGrading : PureShimura2.PadicLevelBounds.T.GoodReductionBound2) (c : ℕ) : PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition c) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun C : ℕ => ∀ {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {a β : ℕ} {B : Prop} {δ w t : padicGL n l}
    (d : SameWeightHeightLe L l c a β B δ w t), ∃ π : ℤ → SquareMatrix n ℚ_[l], ∑ k ∈ Icc (-2) 2, π k = 1 ∧ ∀ k, RationalPeriodMap (padicVal l) (l ^ (C * β)) (π k) ∧ ∀ y,
      π k *ᵥ y ∈ wt L d.x k ∧ (d.e *ᵥ y = y → d.e *ᵥ π k *ᵥ y = π k *ᵥ y) ∧ ∀ i, y ∈ wt L d.h i → π k *ᵥ y ∈ wt L d.h i := by
  obtain ⟨C, intervalGrading⟩ := intervalGrading c
  refine ⟨C, fun {n L l _ a β B δ w t} d => ?_⟩
  have z := d.ty.1.isBounded_iff2.2.1
  choose π p1 p2 hStep16 using fun k => intervalGrading _ L _ _ _ d.ok.1 d.x (boundedWeights_mono z (by have := d.ok.1.1; omega)) (d.rowSchedule.1 _ (by simp)) {k}
  refine ⟨π, exists_scaled_trace_projection z fun i m y q => ?_, fun k => ⟨pow_mul' (l : ℝ) C β ▸ p2 k, fun y => ⟨weight_induction_of_bounded z (π k *ᵥ · ∈ _)
    (by simp) (fun x y p q => mulVec_add (π k) x y ▸ add_mem p q) (fun j _ y q => ?_) y, fun m => by
      rw [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (idempotent_commute_ad d)).eq, ← mulVec_mulVec, m],
    fun i => mulVec_mem_weightSpace_of_intertwine (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (sub_eq_zero.1 (by
      rw [← ad_bracket_eq_commutator, mem_weightSpace_iff2.1 d.ty.1.isBounded_iff2.2.2.1, Int.cast_zero, zero_smul, ad_zero]))).eq.symm⟩⟩⟩
  · rw [sum_mulVec, sum_eq_single i (fun k _ o => (hStep16 k i y q).2 o.symm) fun o => (o (mem_Icc.2 (by simpa using m))).elim,
      (hStep16 i i y q).1 rfl, one_mulVec]
  · by_cases o : j = k
    · rwa [(hStep16 k j y q).1 o, ← o]
    · rw [(hStep16 k j y q).2 o]; exact zero_mem _
theorem exp_congruence_core [PureShimuraBounds2.T.Sc] (hCompat69 : PureShimura2.PadicLevelBounds.T.NilpotentExpEstimates) (c : ℕ) : PureShimuraBounds2.T.ExponentVector (PureShimuraBounds2.T.Condition c) (PureShimuraBounds2.T.affineLineGrading 1) PureShimuraBounds2.T.Condition fun C : ℕ => ∀ {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {β : ℕ}, withinBounds L (padicVal l) c (l ^ β) →
    (∀ y g, ∀ k ∈ G L ℚ_[l], ExponentVector L y g → ExponentVector L (k⁻¹.1 *ᵥ y) (k⁻¹ * g * k)) ∧
    ∀ y g (j : ℕ), ExponentVector L y g → logT (padicVal l) (l ^ (C * β + j))⁻¹ y → g ∈ congruenceSubgroup3 L (padicVal l) (l ^ j)⁻¹ := by
  obtain ⟨C, hCompat69⟩ := hCompat69 c
  refine ⟨C, fun {n L l _ β} o => ⟨fun y g k m e => (hCompat69 _ L _ _ _ o).2.1 y g k⁻¹ e (mem_G_iff.1 (inv_mem m)).1, fun y g j e p => ?_⟩⟩
  have k : ∀ y g, ExponentVector L y g → logT (padicVal l) (l ^ (C * β + j))⁻¹ y → ExponentVector L (-y) g⁻¹ ∧ RationalPeriodMap (padicVal l) (l ^ j)⁻¹ (g.1 - 1) ∧ RationalPeriodMap (padicVal l) 1 g.1 :=
    fun y g e p => by
      obtain ⟨g, e', a, b⟩ := (hCompat69 _ L _ _ _ o).2.2 y e.1
      obtain rfl := exponent_unique e e'
      have := b _ (by positivity) ((inv_le_one_of_one_le₀ (integerLogHeight _)).trans (integerLogHeight β)) p
      rw [pow_add, mul_inv, ← pow_mul', mul_inv_cancel_left₀ (one_pos.trans_le (integerLogHeight _)).ne'] at this
      exact ⟨a, this, by simpa using (mono46 this (inv_le_one_of_one_le₀ (integerLogHeight j))).add entryBound_one⟩
  exact (mem_width_iff (by positivity)).2 ⟨mem_lieGroup_of_exponent e, ⟨(k y g e p).2.2, (k _ _ (k y g e p).1 (bounded_neg9 p)).2.2⟩, (k y g e p).2.1⟩
end PureShimura2.PadicLevelBounds.NilpotentWeightDecomposition
