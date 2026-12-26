/- Reading edition
Proves the embedding-domain correspondence statement from structural properties, using an
explicit factorial-type bound in the dimension n.
-/

import P.PureShimura.R.RootDataFixedRootsCounting
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.IntegralBoundedRelation
open Matrix Finset Instances3 ShiftedBaseIndex
open L (ad_mul_vec_antisymm ad_bracket_eq_commutator ad_smul ad_zero adLinear)
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T) {e : SquareMatrix n K} {s y : Vec2 n K} {i : ℤ}
  {k β : Fin R.m}
variable {R}
variable [CharZero K] (h : PointCountHypotheses R e)
include h
omit h
theorem embedding_domain_correspondence_holds [PureShimuraBounds2.T.Sc] (structProps : structureProperties) : PureShimura2.PadicLevelBounds.T.embeddingDomainCorrespondence := fun n => ⟨n * (2 * (n * n ^ 2).factorial * n), fun c hc L K _ _ T R e μ a d hdProp sl t z o ta a0 hFactorEq2 hEvalEq8 => by
  have := (structProps n n L L K T R e e e d d ⟨hdProp, hdProp, hdProp.1, rfl, fun a => (hdProp.2.2.1 _ (by rw [mulVec_mulVec, hdProp.1])).symm⟩ sl).2.2
  have h : PointCountHypotheses R e := ⟨hdProp, sl, ⟨this.1, fun k => (this.2 k).1⟩, fun k => (this.2 k).2.2⟩
  have id : e * e = e ∧ eᵀ * killingMatrix2 L K = killingMatrix2 L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0) :=
    ⟨hdProp.1, hdProp.2.1, fun a w => ⟨hdProp.2.2.1 a w, center2 hdProp w⟩⟩
  choose v _ q using (isBounded_iff2 R ta).1 hEvalEq8
  obtain ⟨x, hXSpec, u, ex, hUSpec, ⟨k, w, hCoordNeZero⟩, hTopAux⟩ := h.top t z o ta q
  have conjIndex2 : ∀ s ∈ T, ∀ (u : Fin R.m → ℤ), (∀ k, R.α k s = u k) → ∀ k, u (R.conjIndex2 k) = -u k := fun s t u q k =>
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← q, ← q, ((R.norm_charpoly_root_le s t).2 k).2])
  by_cases A : ∃ β, e *ᵥ R.z β = R.z β ∧ v β = 0 ∧ u β = 1
  · obtain ⟨β, b, exists_injective_family_of_distinct_fibers, b1⟩ := A
    have m := eventual_combined_estimate R ta (exists_injective_family_of_distinct_fibers ▸ q β)
    refine ⟨a, x, _, _, False, ⟨⟨id, ⟨hFactorEq2, b, b, h.coe_coeff_ne_zero (sub_mem hXSpec (h.preservesToralSplit_of_structure.1 x hXSpec)) fun k p => by rw [map_sub, h.alpha_mulVec_fixed p hXSpec, sub_self], a0,
      (R.consequence_of_common_and_shared β).1⟩, ⟨hEvalEq8, (isBounded_iff2 R hXSpec).2 fun k => ⟨_, (hUSpec k).1.trans (by norm_num), (hUSpec k).2⟩, w0 R ta hXSpec, m, m⟩,
      fun y i j p p1 p2 hyPos i0 => ?_, fun _ => eventual_combined_estimate R hXSpec (b1 ▸ (hUSpec β).2), False.elim⟩, ⟨ta, hXSpec, ⟨β, rfl⟩, ⟨β, rfl⟩, .inl ex⟩,
      ta, hFactorEq2, a0, hEvalEq8⟩, fun i y m _ => ⟨fun z => z ▸ m, fun l => mem_lowerFilt_of_weight_le l m⟩⟩
    obtain ⟨k, w, f⟩ := h.ex ta p p1 hyPos i0
    rw [f a ta i _ p1 (q k), f x hXSpec j _ p2 (hUSpec k).2]
    exact ⟨(hUSpec k).1, fun _ => hTopAux k w⟩
  have B : ∀ β, e *ᵥ R.z β = R.z β → v β = 0 → u β = 0 := fun β b exists_injective_family_of_distinct_fibers => by
    have : u β ≠ 1 := fun z => A ⟨β, b, exists_injective_family_of_distinct_fibers, z⟩
    have : -u β ≠ 1 := fun z => A ⟨_, (h.conjIndex2 β b).1, by rw [conjIndex2 a ta v q, exists_injective_family_of_distinct_fibers, neg_zero], (conjIndex2 x hXSpec u (fun k => (hUSpec k).2) β).trans z⟩
    have := abs_le.1 (hUSpec β).1
    omega
  obtain ⟨β, b, exists_injective_family_of_distinct_fibers⟩ := h.frameZeroSet w hXSpec hUSpec
  obtain ⟨g, tg, eg, hGSpec, hGCoordEq⟩ := h.mul hXSpec hUSpec
  have N : (0 : ℤ) < (n * n ^ 2).factorial := Int.natCast_pos.2 (Nat.factorial_pos _)
  have hGNeZero : g ≠ 0 := fun z => mul_ne_zero N.ne' hCoordNeZero (Int.cast_eq_zero.1 ((hGCoordEq k w).symm.trans (by rw [z, map_zero])))
  have b' := h.conjIndex2 β b
  have b1 : u (R.conjIndex2 β) = 0 := by rw [conjIndex2 x hXSpec u fun k => (hUSpec k).2, exists_injective_family_of_distinct_fibers, neg_zero]
  have hEFixesCoord : e *ᵥ R.c β = R.c β := monoElt hdProp b b'.1
  have z0 : ∀ k, e *ᵥ R.z k = R.z k → u k = 0 → R.z k ∈ wt L g 0 := fun k w z => eventual_combined_estimate R tg (by rw [hGCoordEq k w, z, mul_zero])
  replace hGSpec := CellAssignment.boundedWeights_mono hGSpec hc
  refine ⟨g, R.c β, _, _, True, ⟨⟨id, ⟨eg, b, b'.1, by rw [hEFixesCoord, sub_self, ad_zero, zero_mul], hGNeZero, (R.consequence_of_common_and_shared β).1⟩,
    ⟨hGSpec, b'.2.1, w0 R tg (coroot_mem R β), z0 β b exists_injective_family_of_distinct_fibers, z0 _ b'.1 b1⟩, fun y i j p p1 p2 hyPos i0 => ⟨?_, fun o => (o trivial).elim⟩,
    fun o => (o trivial).elim, fun _ => ⟨hEFixesCoord, eventual_combined_estimate R (coroot_mem R β) ((R.co β).2.1 ▸ alpha_coroot R β β), eventual_combined_estimate R (coroot_mem R β) (by
      rw [alpha_coroot, (EntrywiseAnalyticAt β β).2, (R.co β).2.1]), rfl, (n * n ^ 2).factorial, fun y i p p1 hyPos => or_iff_not_imp_left.2 fun i0 => ?_⟩⟩,
    ⟨tg, coroot_mem R β, ⟨β, rfl⟩, ⟨_, rfl⟩, .inr hEFixesCoord⟩, tg, eg, hGNeZero, hGSpec⟩, fun i y m p => ?_⟩
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 hyPos i0
    rw [f g tg i _ p1 (hGCoordEq k w)] at i0
    rw [f _ (coroot_mem R β) j _ p2 (alpha_coroot R β k)]
    exact b'.2.2 k (fun r => i0 (by rw [r, exists_injective_family_of_distinct_fibers, mul_zero])) fun r => i0 (by rw [r, b1, mul_zero])
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 hyPos i0
    rw [f g tg i _ p1 (hGCoordEq k w)] at i0 ⊢
    rw [abs_mul, abs_of_pos N, (hUSpec k).1.antisymm (Int.one_le_abs (right_ne_zero_of_mul i0)), mul_one]
  · have f : ∀ k, R.π k *ᵥ y ≠ 0 → v k = i := fun k o => by_contra fun z =>
      o (proj_mulVec_eq_zero_of_weight_ne R k ta m fun r => z (Int.cast_injective ((q k).symm.trans r)))
    exact ⟨fun z => mem_hom_iff_intertwines R _ (w0 R tg (R.dec y).1) fun k o => z0 k (h.mem_roots_map_of_eval_eq_zero p o) (B k (h.mem_roots_map_of_eval_eq_zero p o) ((f k o).trans z)),
      fun l => mem_hom_iff_intertwines R _ (mem_lowerFilt_of_weight_le le_rfl (w0 R tg (R.dec y).1)) fun k o => mem_lowerFilt_of_weight_le (mul_nonpos_of_nonneg_of_nonpos N.le
        (((f k o).trans_le l).eq_or_lt.elim (fun z => (B k (h.mem_roots_map_of_eval_eq_zero p o) z).le)
          (nonpos_of_mul_nonneg_right (hTopAux k (h.mem_roots_map_of_eval_eq_zero p o))))) (eventual_combined_estimate R tg (hGCoordEq k (h.mem_roots_map_of_eval_eq_zero p o)))⟩⟩
end PureShimura2.PadicLevelBounds.IntegralBoundedRelation
