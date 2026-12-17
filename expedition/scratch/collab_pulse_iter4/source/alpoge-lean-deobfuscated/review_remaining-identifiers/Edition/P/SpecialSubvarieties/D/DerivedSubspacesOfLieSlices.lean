/- Reading edition
Describes affine slices as images of linear embeddings and shows the derived span of a
compatible subspace remains compatible, with a decomposition and a faithfulness statement.
-/

import P.PureShimura.S.SubLieAlgebraPeriodDomainReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ShimuraComponentBounds.SubdomainRealization
open Matrix PureShimura2 PureShimura2.L PureShimura2.Lie PureShimura2.LT PureShimura2.LT.A
open NormedSpace (exp)
variable {m : ℕ} {D : Datum2} {L' : LieLattice2 m} {U : RationalSubspace D.n} {y : Vec2 D.n ℝ} {J' : Vec2 m ℝ}

theorem affine_slice_eq {Φ : Matrix (Fin D.n) (Fin m) ℝ} (h : y ∈ D.X) (inj : Function.Injective Φ.mulVec)
    (hr : ∀ x, Φ * ad L' ℝ x = ad D.L ℝ (Φ *ᵥ x) * Φ) (z : ad D.L ℝ (y - Φ *ᵥ J') * Φ = 0) (cn : ∀ x, ad L' ℝ x = 0 → x = 0)
    {V W : Submodule ℝ (Vec2 D.n ℝ)} (hMemV5 : ∀ x, x ∈ V ↔ ∃ u, Φ *ᵥ u = x) (l : V ≤ W) (m : y ∈ W) (b : ∀ x ∈ W, ∀ x' ∈ W, ad D.L ℝ x *ᵥ x' ∈ V) :
    J' ∈ periodPoints2 L' ∧ (fun x => Φ *ᵥ x + (y - Φ *ᵥ J')) '' hermitianDomain2 L' J' = {x ∈ D.X | x - y ∈ W} := by
  have p : ∀ u, Φ *ᵥ u + (y - Φ *ᵥ J') ∈ periodPoints2 D.L → u ∈ periodPoints2 L' := fun u i => pull {()} (R := fun _ => Φ) i (fun _ => hr)
    (fun _ => by rw [ad_add, Matrix.add_mul, z, add_zero, hr]) (fun x a => inj ((a _ (Finset.mem_singleton_self _)).trans
      (mulVec_zero _).symm)) cn
  have h₀ : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ h
  have h' := p J' (by rwa [add_sub_cancel])
  have hXEq : D.X = twistedBlock D.L y '' shiftedVertexProduct D.L y := (connectedComponentIn_eq h).trans (hermitianDomain_complexModel_eq_image h₀).1
  refine ⟨h', Set.Subset.antisymm ?_ fun x ⟨a, c⟩ => ?_⟩
  · rintro _ ⟨x, a, rfl⟩
    obtain ⟨b, c, rfl⟩ := (hermitianDomain_complexModel_eq_image h').1.le a
    obtain ⟨Y, -, d, -⟩ := cayley_eq_exp_ad h' c
    refine ⟨?_, l ((hMemV5 _).2 ⟨twistedBlock L' J' b - J', by rw [mulVec_sub]; beta_reduce; abel⟩)⟩
    have := exp_mulVec_of_eigenvector (show ad D.L ℝ (Φ *ᵥ Y) *ᵥ (y - Φ *ᵥ J') = (0 : ℝ) • _ by
      rw [ad_mul_vec_antisymm, mulVec_mulVec, z, zero_mulVec, neg_zero, zero_smul])
    rw [Real.exp_zero, one_smul, mulVec_sub, mulVec_mulVec, ← mul_exp_of_intertwine (hr Y), ← mulVec_mulVec, ← d] at this
    convert exp_ad_mem_hermitianDomain (Φ *ᵥ Y) h using 1
    exact (add_comm _ _).trans (eq_add_of_sub_eq this).symm
  obtain ⟨ψ, e⟩ := Φ.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have k : ∀ c ∈ shiftedVertexProduct D.L y ∩ V, Φ *ᵥ (ψ (twistedBlock D.L y c - y) + J') + (y - Φ *ᵥ J') = twistedBlock D.L y c := fun c i => by
    obtain ⟨u, t⟩ := (hMemV5 _).1 ((cayley_sub_mem_iff h₀ i.1 (fun u s v t => b u (l s) v (l t)) fun u s => b y m u (l s)).2 i.2)
    rw [mulVec_add, ← t, show ψ (Φ *ᵥ u) = u from LinearMap.congr_fun e u, t]
    abel
  obtain ⟨c', d, rfl⟩ := hXEq.le a
  have i := b y m _ (l (b y m _ ((cayley_sub_mem_iff h₀ d (fun u s v t => l (b u s v t)) fun u s => l (b y m u s)).1 c)))
  replace i : c' ∈ V := by
    have t : twistMatrix D.L y *ᵥ c' = -c' := d.1
    rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec] at t
    rw [show c' = -(ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ c') by linear_combination (norm := module) (2 : ℝ)⁻¹ • t]
    exact neg_mem i
  refine ⟨_, ((convex_cayleyDomain.inter V.convex).isPreconnected.image (fun c => ψ (twistedBlock D.L y c - y) + J') fun c i =>
    ((ψ.continuous_of_finiteDimensional.continuousAt.comp ((continuousAt_cayley2 i.1).sub continuousAt_const)).add
      continuousAt_const).continuousWithinAt).subset_connectedComponentIn ⟨0, ⟨(zero_mem_and_eq h₀).1, V.zero_mem⟩, ?_⟩
    (Set.image_subset_iff.2 fun c i => p _ ((k c i).symm ▸ connectedComponentIn_subset _ _ (hXEq.ge ⟨c, i.1, rfl⟩))) ⟨c', ⟨d, i⟩, rfl⟩, k c' ⟨d, i⟩⟩
  simp [← (zero_mem_and_eq h₀).2]
theorem ad_mem_reduceInteger_shift : ∀ x ∈ project2 U, ∀ x' ∈ project2 U, ad D.L ℝ x *ᵥ x' ∈ project2 (D.shiftDerivation U) :=
  bracket_mem_of_generators fun x a x' b => cast_mem_realSpan (Submodule.subset_span ⟨x, a, x', b, rfl⟩)
theorem degreeBlock_isLieSub (h : D.Sub U) : Lie.Sub D.L (degreeBlock U) := fun x a w b => (Submodule.span_le (p := (degreeBlock U).comap ((B D.L).flip w))).2
  (Set.forall_mem_image.2 fun u c => (Submodule.span_le (p := (degreeBlock U).comap (B D.L (permutationTags (countable_algebraicClosure_rat u))))).2 (Set.forall_mem_image.2 fun v d =>
    show B D.L (permutationTags (countable_algebraicClosure_rat u)) (permutationTags (countable_algebraicClosure_rat v)) ∈ degreeBlock U by rw [← ofReal_ad_mulVec, ad_cast_mulVec_cast]; exact Submodule.subset_span ⟨_, h u c v d, rfl⟩) b) a
variable (h : D.IsAdmissibleExtension U y)
include h
theorem shiftDerivation_le : D.shiftDerivation U ≤ U := Submodule.span_le.2 fun _ ⟨x, a, x', b, e⟩ => e ▸ h.2.1 x a x' b
theorem compatible_derived : D.TorsionMatrixCompatibility (D.shiftDerivation U) y := ⟨h.1, fun x a x' b => Submodule.subset_span ⟨x, shiftDerivation_le h a, x', shiftDerivation_le h b, rfl⟩,
  fun _ a => ad_mem_reduceInteger_shift y h.2.2 _ (cast_mem_realSpan (shiftDerivation_le h a))⟩
theorem exists_derived_decomposition {u} (m : u ∈ project2 U) : ∃ b ∈ project2 (D.shiftDerivation U), u - b ∈ project2 (U ⊓ D.lieCenter U) := by
  obtain ⟨b, i, j⟩ := exists_killing_orthogonal_projection _ (killing_nondegenerate_on_real_span (compatible_derived h)) u
  have k := sub_mem m (realSpan_le_realSpan_iff.2 (shiftDerivation_le h) i)
  exact ⟨b, i, realSpan_inf.ge ⟨k, mem_realSpan_centralizer_iff.2 fun x a => killing_nondegenerate_on_real_span (compatible_of_admissible h) _ (realSpan_isSub h.2.1 x a _ k) fun x' a' => by
    rw [killing_ad_mulVec_left, j _ (ad_mem_reduceInteger_shift x a x' a'), neg_zero]⟩⟩
theorem eq_zero_of_ad_kills_derived {w} (m : w ∈ project2 (D.shiftDerivation U)) (c : ∀ x ∈ project2 (D.shiftDerivation U), ad D.L ℝ w *ᵥ x = 0) : w = 0 := by
  have k : ∀ u ∈ project2 U, ad D.L ℝ u *ᵥ w = 0 := fun u a => by
    obtain ⟨b, i, j⟩ := exists_derived_decomposition h a
    rw [ad_mul_vec_antisymm, ← sub_add_cancel u b, mulVec_add, c b i, mem_realSpan_centralizer_iff.1 (realSpan_inf.le j).2 w (realSpan_le_realSpan_iff.2 (shiftDerivation_le h) m), add_zero, neg_zero]
  refine killing_nondegenerate_on_real_span (compatible_derived h) w m fun x a => (toBilin'_apply' _ _ _).symm.trans
    ((realSpan_le_iff (W := LinearMap.ker (toBilin' (killingMatrix2 D.L ℝ) w))).2 (fun v i => ?_) a)
  induction i using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨x, a, x', -, rfl⟩ := e
    rw [LinearMap.mem_ker, toBilin'_apply', ← ad_cast_mulVec_cast, ← neg_eq_zero, ← killing_ad_mulVec_left, k _ (cast_mem_realSpan a), zero_dotProduct]
  | zero => exact (show countable_algebraicClosure_rat 0 = 0 from funext fun _ => Rat.cast_zero) ▸ zero_mem _
  | add _ _ _ _ a b => exact ratCast_add _ _ ▸ add_mem a b
  | smul t v _ a => exact (show countable_algebraicClosure_rat (t • v) = (t : ℝ) • countable_algebraicClosure_rat v from funext fun _ => Rat.cast_mul _ _) ▸ Submodule.smul_mem _ _ a
end ShimuraComponentBounds.SubdomainRealization
