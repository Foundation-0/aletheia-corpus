/- Reading edition
Uses coefficient norm identities to prove finite rank and convergence of degree cutoffs, a
quantitative tail bound, and generation from vacuum vectors.
-/

import P.Hypersurfaces.L.LadderOperatorsAndPerturbationBounds
set_option autoImplicit false

namespace SmoothHypersurfaces2.OperatorModel.DegreeCutoff
open Filter Topology
open scoped InnerProductSpace
variable {ι V S : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {co : S →ₗ[ℂ] (ι → ℕ) → V} {c c' : ι → Module.End ℂ S} {π : ℕ → Module.End ℂ S}

omit [Fintype ι] [DecidableEq ι] in
theorem has_sum_coeff_norm_sq (h : ∀ u v, HasSum (fun α => ⟪co u α, co v α⟫_ℂ) ⟪u, v⟫_ℂ) (u : S) : HasSum (fun α => ‖co u α‖ ^ 2) (‖u‖ ^ 2) := by
  simpa only [inner_self_eq_norm_sq] using RCLike.hasSum_re ℂ (h u u)
omit [Fintype ι] in
theorem sub_single_add_single_of_ne_zero {β : ι → ℕ} {i : ι} (h : β i ≠ 0) : β - Pi.single i 1 + Pi.single i 1 = β := funext fun j => by
  by_cases e : j = i <;> simp [e]
  omega
theorem level2 (β : ι → ℕ) (i : ι) : ∑ j, (β + Pi.single i 1 : ι → ℕ) j = ∑ j, β j + 1 := by simp [Finset.sum_add_distrib]
variable (n : ∀ u, HasSum (fun α => ‖co u α‖ ^ 2) (‖u‖ ^ 2))
  (d : ∀ i u α, co (c i u) α = ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • co u (α + Pi.single i 1))
  (p : ∀ k u α, co (π k u) α = if ∑ i, α i < k then co u α else 0)
include n
omit [Fintype ι] [DecidableEq ι] in
theorem inj {u : S} (h : ∀ α, co u α = 0) : u = 0 := by
  have := n u
  simp only [h, norm_zero, zero_pow two_ne_zero] at this
  simpa using this.unique hasSum_zero
include p
omit [DecidableEq ι] in
theorem fin [FiniteDimensional ℂ V] (k : ℕ) : FiniteDimensional ℂ (LinearMap.range (π k)) := by
  have : Finite {α : ι → ℕ | ∑ i, α i < k} := (Set.Finite.pi' fun _ => Set.finite_Iio k).subset fun α h i =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt h
  refine FiniteDimensional.of_injective ((LinearMap.funLeft ℂ V (Subtype.val : {α : ι → ℕ | ∑ i, α i < k} → _)).comp
    (co.comp (LinearMap.range (π k)).subtype)) ((injective_iff_map_eq_zero _).2 ?_)
  rintro ⟨_, u, rfl⟩ h
  refine Subtype.ext (inj n fun α => ?_)
  by_cases l : ∑ i, α i < k
  · exact congrFun h ⟨α, l⟩
  · exact (p k u α).trans (ite_eq_right l)
include d
theorem cutoff_tail_bound (k : ℕ) (u : S) : k * ‖u - π k u‖ ^ 2 ≤ ∑ i, ‖c i u‖ ^ 2 := by
  have a : ∀ i, HasSum (fun α : ι → ℕ => α i * ‖co u α‖ ^ 2) (‖c i u‖ ^ 2) := fun i => by
    refine ((add_left_injective (Pi.single i 1 : ι → ℕ)).hasSum_iff fun α h => ?_).1 ?_
    · rw [not_not.1 fun z => h ⟨_, sub_single_add_single_of_ne_zero z⟩, Nat.cast_zero, zero_mul]
    · convert n (c i u) using 2 with α
      rw [d, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
      simp
  refine hasSum_le (fun α => ?_) ((n _).mul_left (k : ℝ)) (hasSum_sum fun i _ => a i)
  rw [← Finset.sum_mul, map_sub, Pi.sub_apply, p]
  split_ifs with l
  · rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity
  · rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.1 l) (sq_nonneg _)
theorem tendsto_cutoff (u : S) : Tendsto (fun k => π k u) atTop (𝓝 u) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_gt_atTop 0).mono fun k l => ?_)
    (Real.sqrt_zero ▸ (tendsto_const_div_atTop_nhds_zero_nat (∑ i, ‖c i u‖ ^ 2)).sqrt))
  rw [norm_sub_rev]
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀' (Nat.cast_pos.2 l)).2 (cutoff_tail_bound n d p k u))
theorem cutoff_mem_of_creation_invariant (e : ∀ i u α, co (c' i u) α = ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • co u (α - Pi.single i 1)) (W : Submodule ℂ S)
    (h0 : ∀ w, (∀ i, c i w = 0) → w ∈ W) (h1 : ∀ i, ∀ u ∈ W, c' i u ∈ W) (k : ℕ) (u : S) : π k u ∈ W := by
  have num : ∀ i w β, co (c' i (c i w)) β = (β i : ℂ) • co w β := fun i w β => by
    by_cases z : β i = 0
    · simp [e, z]
    have : ((β - Pi.single i 1 : ι → ℕ) i : ℝ) + 1 = β i := by
      rw [Pi.sub_apply, Pi.single_eq_same, Nat.cast_pred (Nat.pos_of_ne_zero z), sub_add_cancel]
    rw [e, d, smul_smul, sub_single_add_single_of_ne_zero z, this, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have L : ∀ (k : ℕ) w, (∀ β : ι → ℕ, ∑ i, β i ≠ k → co w β = 0) → w ∈ W := fun k => by
    induction k with
    | zero => exact fun w h => h0 w fun i => inj n fun β => by rw [d, h _ (by rw [level2]; omega), smul_zero]
    | succ k a =>
      intro w h
      have : ∑ i, c' i (c i w) - ((k + 1 : ℕ) : ℂ) • w = 0 := inj n fun β => by
        simp only [map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, num, ← Finset.sum_smul, ← Nat.cast_sum]
        by_cases z : ∑ i, β i = k + 1
        · rw [z, sub_self]
        · rw [h β z, smul_zero, smul_zero, sub_self]
      rw [← W.smul_mem_iff (Nat.cast_ne_zero.2 k.succ_ne_zero : ((k + 1 : ℕ) : ℂ) ≠ 0), ← sub_eq_zero.1 this]
      exact W.sum_mem fun i _ => h1 i _ (a _ fun β z => by rw [d, h _ (by rw [level2]; omega), smul_zero])
  induction k with
  | zero => exact inj n (fun α => (p 0 u α).trans (ite_eq_right (Nat.not_lt_zero _))) ▸ W.zero_mem
  | succ k a =>
    rw [← sub_add_cancel (π (k + 1) u) (π k u)]
    exact W.add_mem (L k _ fun β z => by rw [map_sub, Pi.sub_apply, p, p, if_congr (by omega : _ ↔ ∑ i, β i < k) rfl rfl, sub_self]) a

end SmoothHypersurfaces2.OperatorModel.DegreeCutoff

open SmoothHypersurfaces2.OperatorModel.DegreeCutoff in
theorem SmoothHypersurfaces2.OperatorModel.cutoff_properties_of_coefficients : SmoothHypersurfaces2.OperatorModel.CoordActionImpliesTopology := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ s o =>
  ⟨fin (DegreeCutoff.has_sum_coeff_norm_sq s.inner) o.cut, DegreeCutoff.tendsto_cutoff (DegreeCutoff.has_sum_coeff_norm_sq s.inner) o.down o.cut, cutoff_tail_bound (DegreeCutoff.has_sum_coeff_norm_sq s.inner) o.down o.cut, cutoff_mem_of_creation_invariant (DegreeCutoff.has_sum_coeff_norm_sq s.inner) o.down o.cut o.up⟩
