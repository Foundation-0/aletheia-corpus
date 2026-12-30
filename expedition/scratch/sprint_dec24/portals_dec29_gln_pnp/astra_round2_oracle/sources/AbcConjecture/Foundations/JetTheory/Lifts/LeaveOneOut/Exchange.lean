module

public import AbcConjecture.Foundations.JetTheory.Lifts.LeaveOneOut.Fiber
public import AbcConjecture.Foundations.JetTheory.Lifts.LeaveOneOut.Collisions

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LeaveOne
open HCone Finset

variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.mass = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}

abbrev lab (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  loStep ϑ r (z (σ v)) v

omit [Fintype ι] in
theorem loFib_good (h : Function.Injective (ν ∘ σ)) (s : K) :
    loFib hM ν ϑ r z σ s = (ϑ • (cur hM h (lab ϑ r z σ)).fib (s, 1)).addConst (-(r * ϑ)) := dite_eq_left h
omit [Fintype ι] in
theorem loFib_bad (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : loFib hM ν ϑ r z σ s = 0 := dite_eq_right h
omit [Fintype ι] in
theorem leaveOneOutDegree_good (h : Function.Injective (ν ∘ σ)) : leaveOneOutDegree hM ν ϑ r z σ = ϑ ^ 2 * (cur hM h (lab ϑ r z σ)).dg :=
  dite_eq_left h
omit [Fintype ι] in
theorem leaveOneOutDegree_bad (h : ¬ Function.Injective (ν ∘ σ)) : leaveOneOutDegree hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem inner_leaveOneOutFiber (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    ip u (loFib hM ν ϑ r z σ s) = -(r * ϑ) * u.mean + ϑ * ip u ((cur hM h (lab ϑ r z σ)).fib (s, 1)) := by
  rw [loFib_good hM h, Fil.inner_addConst_right, coneInner_smul_right, add_comm]

omit [Fintype ι] in
theorem mean_loFib (h : Function.Injective (ν ∘ σ)) (s : K) :
    (loFib hM ν ϑ r z σ s).mean = -(r * ϑ) + ϑ * ∑ v, val (lab ϑ r z σ v) := by
  have : mass (M.Sub Unit) = 1 := hM
  rw [loFib_good hM h, Fil.mean_addConst, Fil.mean_smul, hnCurve_fib_mean, this, mul_one, add_comm]

omit [Fintype ι] in
theorem nrm_loFib_sq (h : Function.Injective (ν ∘ σ)) (s : K) : nrm (loFib hM ν ϑ r z σ s) ^ 2 =
    -(r * ϑ) * (loFib hM ν ϑ r z σ s).mean +
      ϑ * (-(r * ϑ) * ∑ v, val (lab ϑ r z σ v) + ϑ * nrm ((cur hM h (lab ϑ r z σ)).fib (s, 1)) ^ 2) := by
  rw [← coneInner_self, inner_leaveOneOutFiber hM h, coneInner_comm, inner_leaveOneOutFiber hM h, hnCurve_fib_mean, coneInner_self]

omit [Fintype ι] in
theorem inRange_loFib (σ : Fin (2 * r) → ι) (s : K) : InRange (loFib hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · rw [loFib_bad hM h]
    exact inRange_zero (by positivity)
  rw [loFib_good hM h]
  rcases eq_or_ne ϑ 0 with rfl | hϑ
  · simpa [HCone.zero_smul'] using inRange_zero (L := M.Sub Unit) le_rfl
  have pos : (0 : ℝ) < ϑ := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Fil.addConst_step, Fil.smul_step hϑ, sub_self, zero_div, hnCurve_fib_step_zero]
  · rw [Fil.addConst_step, Fil.smul_step hϑ, hnCurve_fib_step_of_lt]
    rw [lt_div_iff₀ pos]
    push_cast
    linarith

omit [Fintype ι] in
theorem nrm_loFib_le (σ : Fin (2 * r) → ι) (s : K) : nrm (loFib hM ν ϑ r z σ s) ≤ r * ϑ :=
  nrm_le_of_inRange hM (by positivity) (inRange_loFib hM σ s)

omit [Fintype ι] in
theorem nrm_sq_add_leaveOneOutDegree_le (h : Function.Injective (ν ∘ σ)) (s : K) :
    nrm (loFib hM ν ϑ r z σ s) ^ 2 + leaveOneOutDegree hM ν ϑ r z σ ≤ -(r * ϑ) * (loFib hM ν ϑ r z σ s).mean +
      ϑ * ∑ v, ip (Fil.ind (lab ϑ r z σ v)) (loFib hM ν ϑ r z σ (ν (σ v))) := by
  have := mul_le_mul_of_nonneg_left (hnCurve_norm_sq_add_degree_le hM h (lab ϑ r z σ) s) (sq_nonneg (ϑ : ℝ))
  simp only [nrm_loFib_sq hM h, leaveOneOutDegree_good hM h, inner_leaveOneOutFiber hM h, Fil.mean_ind, sum_add_distrib, ← mul_sum]
  simp only [Function.comp] at this ⊢
  linarith

omit [Fintype ι] in
theorem dist_loFib_update (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (loFib hM ν ϑ r z (Function.update σ v i) s) (loFib hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  rw [loFib_good hM h, loFib_good hM h', Fil.dist_addConst, HCone.dist_smul', mul_comm]
  refine mul_le_mul_of_nonneg_right (dist_hnCurve_fib_le_two hM h' _ h _ v (fun w hw => ?_) s) ϑ.2
  simp [lab, Function.update_of_ne hw]

open Classical in
def bad (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem inner_update_node_le (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    ip (Fil.ind U) (loFib hM ν ϑ r z (Function.update σ v i) s) - ip (Fil.ind U) (loFib hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * bad ν (Function.update σ v i) + r * ϑ * bad ν σ := by
  have hm : mass (M.Sub Unit) = 1 := hM
  have b₁ := (abs_le.1 ((abs_inner_ind_le hm U _).trans (nrm_loFib_le hM (ν := ν) (ϑ := ϑ) (z := z) σ s))).1
  have b₂ := (abs_le.1 ((abs_inner_ind_le hm U _).trans
    (nrm_loFib_le hM (ν := ν) (ϑ := ϑ) (z := z) (Function.update σ v i) s))).2
  have h₀ : (0 : ℝ) ≤ ϑ := ϑ.2
  have h₁ : (0 : ℝ) ≤ r * ϑ := by positivity
  by_cases h : Function.Injective (ν ∘ σ) <;> by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    simp only [bad, h, h', ite_true, ite_false, mul_zero, mul_one, add_zero]
  · exact (product_sub_product_le _ _ _).trans ((mul_le_of_le_one_left dist_nonneg (nrm_ind_le hm U)).trans
      (dist_loFib_update hM v i h h' s))
  · rw [loFib_bad hM h', coneInner_zero_right]; linarith
  · rw [loFib_bad hM h, coneInner_zero_right]; linarith
  · rw [loFib_bad hM h, loFib_bad hM h', coneInner_zero_right]; linarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem expect_bad (hν : Spread ν π) : (𝔼 σ : Fin (2 * r) → ι, bad ν σ) ≤ 2 * r ^ 2 * π := by
  refine (expect_collide hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem expect_node_le (hν : Spread ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (ip (Fil.ind (lab ϑ r z σ v)) (loFib hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, ip (Fil.ind (loStep ϑ r (z i) v)) (loFib hM ν ϑ r z σ (ν i)))) ≤ 2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have step : (𝔼 σ : Fin (2 * r) → ι, 𝔼 i,
      (ip (Fil.ind (loStep ϑ r (z i) v)) (loFib hM ν ϑ r z (Function.update σ v i) (ν i)) -
        ip (Fil.ind (loStep ϑ r (z i) v)) (loFib hM ν ϑ r z σ (ν i)))) ≤
      𝔼 σ : Fin (2 * r) → ι, 𝔼 i, (2 * ϑ + r * ϑ * bad ν (Function.update σ v i) + r * ϑ * bad ν σ) :=
    expect_le_expect fun σ _ => expect_le_expect fun i _ => inner_update_node_le hM v i _ _
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_update (bad ν) v] at step
  rw [expect_sub_distrib, ← expect_update _ v]
  simp only [lab, Function.update_self]
  have := mul_le_mul_of_nonneg_left (expect_bad (r := r) hν) (show (0 : ℝ) ≤ r * ϑ by positivity)
  linarith

def excess (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  nrm (loFib hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, ip (z i) (loFib hM ν ϑ r z σ (ν i))) + leaveOneOutDegree hM ν ϑ r z σ

omit [Nonempty ι] in
theorem excess_bad (h : ¬ Function.Injective (ν ∘ σ)) : excess hM ν ϑ r z σ = 0 := by
  simp [excess, loFib_bad hM h, leaveOneOutDegree_bad hM h, coneInner_zero_right, nrm_zero]

theorem excess_le (hϑ : 0 < ϑ) (hz : ∀ i, OnMesh (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    excess hM ν ϑ r z σ ≤ ϑ * ∑ v, (ip (Fil.ind (lab ϑ r z σ v)) (loFib hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, ip (Fil.ind (loStep ϑ r (z i) v)) (loFib hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · simp [excess_bad hM h, loFib_bad hM h, coneInner_zero_right]
  have key := nrm_sq_add_leaveOneOutDegree_le hM (ϑ := ϑ) (z := z) h 0
  have mesh : ∀ i, ip (z i) (loFib hM ν ϑ r z σ (ν i)) = -(r * ϑ) * (loFib hM ν ϑ r z σ 0).mean +
      ϑ * ∑ v, ip (Fil.ind (loStep ϑ r (z i) v)) (loFib hM ν ϑ r z σ (ν i)) := fun i => by
    rw [inner_eq_of_onMesh hϑ (hz i), mean_loFib hM h, mean_loFib hM h]
    rfl
  simp only [excess, mesh, expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_sum_comm,
    sum_sub_distrib]
  linarith

theorem expect_excess_le (hϑ : 0 < ϑ) (hν : Spread ν π) (hz : ∀ i, OnMesh (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, excess hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => excess_le hM hϑ hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  have := sum_le_card_nsmul univ _ _ fun v _ => expect_node_le hM (ϑ := ϑ) (r := r) (z := z) hν v
  refine (mul_le_mul_of_nonneg_left this ϑ.2).trans_eq ?_
  simp only [card_fin, nsmul_eq_mul, NNReal.val_eq_coe]
  push_cast
  ring

end AbcFoundations.JetTheory.LeaveOne
