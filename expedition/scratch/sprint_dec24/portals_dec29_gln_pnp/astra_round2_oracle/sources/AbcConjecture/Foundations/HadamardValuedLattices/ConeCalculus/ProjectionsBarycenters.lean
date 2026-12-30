module

public import AbcConjecture.Foundations.HadamardValuedLattices.ConeCalculus.Sum
public import AbcConjecture.Foundations.HadamardValuedLattices.CatInequalities

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AbcFoundations.HCone.ConeCalculus
open Hadamard

variable {X : Type*} [MetricSpace X] [HCone X] [Hadamard X]

theorem ip_proj_variance {K : Set X} (h : IsClosedConvexNonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    ip z (proj K z) = nrm (proj K z) ^ 2 ∧ ∀ u ∈ K, ip z u ≤ ip (proj K z) u := by
  have key : ∀ u ∈ K, nrm (proj K z) ^ 2 + ip z u ≤ ip z (proj K z) + ip (proj K z) u := fun u hu => by
    have := (proj_spec h z).2 u hu
    simp only [dist_sq_eq] at this
    linarith
  have h₀ := key _ (hs 0 _ (proj_mem h z))
  have h₂ := key _ (hs 2 _ (proj_mem h z))
  simp only [cone_inner_smul_right₂, cone_inner_self_eq_norm_sq, NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  exact ⟨by linarith, fun u hu => by linarith [key u hu]⟩

omit [Hadamard X] in
theorem sum_dist_sq {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1) (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      nrm u ^ 2 + ∑ i ∈ s, w i * nrm (x i) ^ 2 - 2 * ∑ i ∈ s, w i * ip (x i) u := by
  rw [← one_mul (nrm u ^ 2), ← h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [dist_sq_eq, cone_inner_symm]; ring

theorem ip_barycenter_variance [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * ip (x i) u ≤ ip (bary s w x) u) ∧
      ∑ i ∈ s, w i * ip (x i) (bary s w x) = nrm (bary s w x) ^ 2 := by
  have key : ∀ u, nrm (bary s w x) ^ 2 + ∑ i ∈ s, w i * ip (x i) u ≤
      ∑ i ∈ s, w i * ip (x i) (bary s w x) + ip (bary s w x) u := fun u => by
    have := bary_spec s w x h0 h1 u
    rw [sum_dist_sq s w x h1, sum_dist_sq s w x h1, dist_sq_eq, cone_inner_symm u] at this
    linarith
  have hsum : ∀ a : ℝ≥0, ∑ i ∈ s, w i * ip (x i) (a • bary s w x) = a * ∑ i ∈ s, w i * ip (x i) (bary s w x) :=
    fun a => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [cone_inner_smul_right₂]; ring
  have h₀ := key ((0 : ℝ≥0) • bary s w x)
  have h₂ := key ((2 : ℝ≥0) • bary s w x)
  rw [hsum, cone_inner_smul_right₂, cone_inner_self_eq_norm_sq] at h₀ h₂
  rw [NNReal.coe_zero] at h₀
  rw [NNReal.coe_ofNat] at h₂
  exact ⟨fun u => by linarith [key u], by linarith⟩

theorem busemann_smul_eq_ip (x n : X) : auxiliaryFunction₃ (fun t : ℝ≥0 => t • x) n = ip x n := by
  refine Tendsto.limUnder_eq ?_
  have h₁ : Tendsto (fun t : ℝ≥0 => ip x n - nrm n ^ 2 / 2 / (t : ℝ)) atTop (𝓝 (ip x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [sub_zero] at h₁
  refine h₁.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht.ne'
  simp only [dist_sq_eq, zero_smul', nrm_zero, cone_inner_zero_left₂, cone_inner_smul_right₂, cone_inner_symm n x]
  field_simp
  ring

end AbcFoundations.HCone.ConeCalculus
