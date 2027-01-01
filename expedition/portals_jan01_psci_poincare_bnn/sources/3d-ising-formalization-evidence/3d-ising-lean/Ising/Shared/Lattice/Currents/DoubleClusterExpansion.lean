import Ising.Shared.Lattice.Currents.DoubleClusterDefs

/-!
# The double-cluster quotient: the two-replica expansion

Step 1 of the upstream proof of DOUBLE-CLUSTER-QUOTIENT-v1, in the bond-construction form. For
two replicas with minus sets `S`, `S'` and a bond set `ω ⊆ E`:

* `quickDoubleCluster_joint_eq`: the joint weight is
  `a^{|ω|} e^{-K|E|} exp (-K Σ_{e ∈ E} τ_x τ_y) ∏_{e ∈ ω} 1{σ agrees on e} 1{σ' agrees on e}` with
  `τ = σ σ'` and `a = e^{4K} - 1`.
* `quickDoubleCluster_sum_joint_bonds`: summing the joint weight over all `ω ⊆ E` gives the
  product of the two Boltzmann weights (the opening probabilities sum to `1`).
* `quickDoubleCluster_sum_joint`: for every test function `F`,
  `Σ_{σ, σ'} F(σ, σ') · joint(σ, σ', ω) = a^{|ω|} e^{-K|E|} Σ_{σ, τ} F(σ, σ τ) e^{-K Σ τ τ}`, the
  last sum over the pairs of configurations that are constant on the components of `ω`
  (identity (P1) of the upstream proof, with a test function).
-/

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- **The joint weight of the bond construction.** For `ω ⊆ E`, the joint weight of the replicas
`S`, `S'` and the bond set `ω` is `(e^{4K} - 1)^{|ω|} e^{-K|E|} exp (-K Σ_{e ∈ E} τ_x τ_y)` times
the indicator that both replicas agree across every bond of `ω`, where `τ = σ σ'`. -/
theorem quickDoubleCluster_joint_eq {E ω : Finset (Sym2 V)} (hω : ω ⊆ E) (K : ℝ)
    (S S' : Finset V) :
    quickDoubleCluster_joint E K S S' ω =
      (Real.exp (4 * K) - 1) ^ ω.card * Real.exp (-K * E.card) *
        Real.exp (-K * ∑ e ∈ E, pairSpin (symmDiff S S') e) *
        ∏ e ∈ ω, ((1 + pairSpin S e) / 2 * ((1 + pairSpin S' e) / 2)) := by
  have hsplit : ∀ f : Sym2 V → ℝ, ∏ e ∈ E, f e = (∏ e ∈ ω, f e) * ∏ e ∈ E \ ω, f e :=
    fun f ↦ by rw [mul_comm, Finset.prod_sdiff hω]
  have h1 : (∏ e ∈ ω, Real.exp (K * pairSpin S e) * Real.exp (K * pairSpin S' e)) *
      ∏ e ∈ ω, quickDoubleCluster_open K S S' e =
      (∏ e ∈ ω, Real.exp (-K) * Real.exp (-K * pairSpin (symmDiff S S') e)) *
        ((Real.exp (4 * K) - 1) ^ ω.card *
          ∏ e ∈ ω, ((1 + pairSpin S e) / 2 * ((1 + pairSpin S' e) / 2))) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [quickDoubleCluster_pairSpin_symmDiff, quickDoubleCluster_open]
    exact quickDoubleCluster_edge_open K (quickDoubleCluster_pairSpin_eq S e)
      (quickDoubleCluster_pairSpin_eq S' e)
  have h2 : (∏ e ∈ E \ ω, Real.exp (K * pairSpin S e) * Real.exp (K * pairSpin S' e)) *
      ∏ e ∈ E \ ω, (1 - quickDoubleCluster_open K S S' e) =
      ∏ e ∈ E \ ω, Real.exp (-K) * Real.exp (-K * pairSpin (symmDiff S S') e) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [quickDoubleCluster_pairSpin_symmDiff, quickDoubleCluster_open]
    exact quickDoubleCluster_edge_closed K (quickDoubleCluster_pairSpin_eq S e)
      (quickDoubleCluster_pairSpin_eq S' e)
  have h3 : ∏ e ∈ E, Real.exp (-K) * Real.exp (-K * pairSpin (symmDiff S S') e) =
      Real.exp (-K * E.card) * Real.exp (-K * ∑ e ∈ E, pairSpin (symmDiff S S') e) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_natCast_mul, ← Real.exp_sum,
      Finset.mul_sum, mul_comm (E.card : ℝ)]
  rw [quickDoubleCluster_joint, Real.exp_sum, Real.exp_sum, ← Finset.prod_mul_distrib,
    hsplit fun e ↦ Real.exp (K * pairSpin S e) * Real.exp (K * pairSpin S' e)]
  calc (∏ e ∈ ω, Real.exp (K * pairSpin S e) * Real.exp (K * pairSpin S' e)) *
        (∏ e ∈ E \ ω, Real.exp (K * pairSpin S e) * Real.exp (K * pairSpin S' e)) *
        ((∏ e ∈ ω, quickDoubleCluster_open K S S' e) *
          ∏ e ∈ E \ ω, (1 - quickDoubleCluster_open K S S' e))
      = ((∏ e ∈ ω, Real.exp (K * pairSpin S e) * Real.exp (K * pairSpin S' e)) *
          ∏ e ∈ ω, quickDoubleCluster_open K S S' e) *
        ((∏ e ∈ E \ ω, Real.exp (K * pairSpin S e) * Real.exp (K * pairSpin S' e)) *
          ∏ e ∈ E \ ω, (1 - quickDoubleCluster_open K S S' e)) := by ring
    _ = (∏ e ∈ E, Real.exp (-K) * Real.exp (-K * pairSpin (symmDiff S S') e)) *
        ((Real.exp (4 * K) - 1) ^ ω.card *
          ∏ e ∈ ω, ((1 + pairSpin S e) / 2 * ((1 + pairSpin S' e) / 2))) := by
        rw [h1, h2, hsplit fun e ↦ Real.exp (-K) * Real.exp (-K * pairSpin (symmDiff S S') e)]
        ring
    _ = _ := by
        rw [h3]
        ring

/-- If both replicas agree across every bond of `ω ⊆ E`, the joint weight is
`(e^{4K} - 1)^{|ω|} e^{-K|E|} exp (-K Σ_{e ∈ E} τ_x τ_y)`. -/
theorem quickDoubleCluster_joint_of_const {E ω : Finset (Sym2 V)} (hω : ω ⊆ E) (K : ℝ)
    {S S' : Finset V} (hS : ∀ e ∈ ω, pairSpin S e = 1) (hS' : ∀ e ∈ ω, pairSpin S' e = 1) :
    quickDoubleCluster_joint E K S S' ω =
      (Real.exp (4 * K) - 1) ^ ω.card * Real.exp (-K * E.card) *
        Real.exp (-K * ∑ e ∈ E, pairSpin (symmDiff S S') e) := by
  rw [quickDoubleCluster_joint_eq hω, Finset.prod_eq_one, mul_one]
  intro e he
  rw [hS e he, hS' e he]
  norm_num

/-- If the first replica disagrees across some bond of `ω ⊆ E`, the joint weight vanishes. -/
theorem quickDoubleCluster_joint_eq_zero_left {E ω : Finset (Sym2 V)} (hω : ω ⊆ E) (K : ℝ)
    {S : Finset V} (S' : Finset V) (hS : ¬ ∀ e ∈ ω, pairSpin S e = 1) :
    quickDoubleCluster_joint E K S S' ω = 0 := by
  push Not at hS
  obtain ⟨e, he, hne⟩ := hS
  rw [quickDoubleCluster_joint_eq hω, Finset.prod_eq_zero he, mul_zero]
  rw [(quickDoubleCluster_pairSpin_eq S e).resolve_left hne]
  norm_num

/-- If the second replica disagrees across some bond of `ω ⊆ E`, the joint weight vanishes. -/
theorem quickDoubleCluster_joint_eq_zero_right {E ω : Finset (Sym2 V)} (hω : ω ⊆ E) (K : ℝ)
    (S : Finset V) {S' : Finset V} (hS' : ¬ ∀ e ∈ ω, pairSpin S' e = 1) :
    quickDoubleCluster_joint E K S S' ω = 0 := by
  push Not at hS'
  obtain ⟨e, he, hne⟩ := hS'
  rw [quickDoubleCluster_joint_eq hω, Finset.prod_eq_zero he, mul_zero]
  rw [(quickDoubleCluster_pairSpin_eq S' e).resolve_left hne]
  norm_num

/-- The opening probabilities sum to `1`: summing the joint weight over all bond sets `ω ⊆ E`
gives the product of the Boltzmann weights of the two replicas. -/
theorem quickDoubleCluster_sum_joint_bonds (E : Finset (Sym2 V)) (K : ℝ) (S S' : Finset V) :
    ∑ ω ∈ E.powerset, quickDoubleCluster_joint E K S S' ω =
      Real.exp (∑ e ∈ E, K * pairSpin S e) * Real.exp (∑ e ∈ E, K * pairSpin S' e) := by
  have h := Finset.prod_add (fun e ↦ quickDoubleCluster_open K S S' e)
    (fun e ↦ 1 - quickDoubleCluster_open K S S' e) E
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  simp only [quickDoubleCluster_joint]
  rw [← Finset.mul_sum, ← h, mul_one]

/-- The product of two configurations that are constant on the components of `ω` is constant on
the components of `ω`. -/
theorem quickDoubleCluster_symmDiff_mem_const {Vs : Finset V} {ω : Finset (Sym2 V)}
    {S T : Finset V} (hS : S ∈ quickDoubleCluster_const Vs ω)
    (hT : T ∈ quickDoubleCluster_const Vs ω) : symmDiff S T ∈ quickDoubleCluster_const Vs ω := by
  rw [quickDoubleCluster_mem_const] at hS hT ⊢
  refine ⟨Finset.symmDiff_subset_union.trans (Finset.union_subset hS.1 hT.1), fun e he ↦ ?_⟩
  rw [quickDoubleCluster_pairSpin_symmDiff, hS.2 e he, hT.2 e he, mul_one]

/-- A sum over all configurations of a function that vanishes unless the configuration is
constant on the components of `ω` is a sum over `quickDoubleCluster_const Vs ω`. -/
theorem quickDoubleCluster_sum_powerset_eq_sum_const (Vs : Finset V) (ω : Finset (Sym2 V))
    (G : Finset V → ℝ) (h : ∀ S, (¬ ∀ e ∈ ω, pairSpin S e = 1) → G S = 0) :
    ∑ S ∈ Vs.powerset, G S = ∑ S ∈ quickDoubleCluster_const Vs ω, G S := by
  classical
  rw [quickDoubleCluster_const, Finset.sum_filter_of_ne]
  intro S _ hne
  by_contra hc
  exact hne (h S hc)

/-- **The two-replica expansion with a test function** (identity (P1) of the upstream proof).
For `ω ⊆ E` and every function `F` of the two replicas,
`Σ_{σ, σ'} F(σ, σ') joint(σ, σ', ω) = (e^{4K} - 1)^{|ω|} e^{-K|E|} Σ_{σ, τ} F(σ, σ τ)
exp (-K Σ_{e ∈ E} τ_x τ_y)`, where `σ` and `τ` range over the configurations on `Vs` that are
constant on the components of `ω`. -/
theorem quickDoubleCluster_sum_joint (Vs : Finset V) {E ω : Finset (Sym2 V)} (hω : ω ⊆ E)
    (K : ℝ) (F : Finset V → Finset V → ℝ) :
    ∑ S ∈ Vs.powerset, ∑ S' ∈ Vs.powerset, F S S' * quickDoubleCluster_joint E K S S' ω =
      (Real.exp (4 * K) - 1) ^ ω.card * Real.exp (-K * E.card) *
        ∑ S ∈ quickDoubleCluster_const Vs ω, ∑ T ∈ quickDoubleCluster_const Vs ω,
          F S (symmDiff S T) * Real.exp (-K * ∑ e ∈ E, pairSpin T e) := by
  have hinner : ∀ S : Finset V,
      ∑ S' ∈ Vs.powerset, F S S' * quickDoubleCluster_joint E K S S' ω =
        ∑ S' ∈ quickDoubleCluster_const Vs ω, F S S' * quickDoubleCluster_joint E K S S' ω :=
    fun S ↦ quickDoubleCluster_sum_powerset_eq_sum_const Vs ω _ fun S' hc ↦ by
      rw [quickDoubleCluster_joint_eq_zero_right hω K S hc, mul_zero]
  have houter : ∑ S ∈ Vs.powerset, ∑ S' ∈ quickDoubleCluster_const Vs ω,
      F S S' * quickDoubleCluster_joint E K S S' ω =
        ∑ S ∈ quickDoubleCluster_const Vs ω, ∑ S' ∈ quickDoubleCluster_const Vs ω,
          F S S' * quickDoubleCluster_joint E K S S' ω :=
    quickDoubleCluster_sum_powerset_eq_sum_const Vs ω _ fun S hc ↦
      Finset.sum_eq_zero fun S' _ ↦ by
        rw [quickDoubleCluster_joint_eq_zero_left hω K S' hc, mul_zero]
  rw [Finset.sum_congr rfl fun S _ ↦ hinner S, houter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun S' ↦ symmDiff S S') (fun T ↦ symmDiff S T)
    (fun S' hS' ↦ quickDoubleCluster_symmDiff_mem_const hS hS')
    (fun T hT ↦ quickDoubleCluster_symmDiff_mem_const hS hT)
    (fun S' _ ↦ symmDiff_symmDiff_cancel_left S S')
    (fun T _ ↦ symmDiff_symmDiff_cancel_left S T) fun S' hS' ↦ ?_
  rw [quickDoubleCluster_joint_of_const hω K (quickDoubleCluster_mem_const.mp hS).2
    (quickDoubleCluster_mem_const.mp hS').2, symmDiff_symmDiff_cancel_left]
  ring

end Ising3D
