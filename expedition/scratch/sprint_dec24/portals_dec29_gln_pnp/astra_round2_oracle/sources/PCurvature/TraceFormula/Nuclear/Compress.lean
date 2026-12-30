import PCurvature.TraceFormula.Dwork.Main
import PCurvature.TraceFormula.Nuclear.Euler
import PCurvature.TraceFormula.Nuclear.Extend

namespace PCurvatureTheory.Trace.Nuclear

open Filter Topology Real Finset
open scoped PowerSeries
open PowerSeries (coeff X)

noncomputable section

variable {K ι : Type*} [NormedField K] [Fintype ι] [DecidableEq ι] {q : Polynomial K} {θ η : ℝ} {u v : Module.End K (ι → K⟦X⟧)} {n : ℕ}

def vec (q : Polynomial K) (n : ℕ) (a : ι × Fin ((q.natDegree + 1) * n)) : ι → K⟦X⟧ := Pi.single a.1 (basis q a.2)

def covec (q : Polynomial K) (n : ℕ) (a : ι × Fin ((q.natDegree + 1) * n)) : (ι → K⟦X⟧) →ₗ[K] K := coord q a.2 ∘ₗ .proj a.1

def tr (q : Polynomial K) (n : ℕ) (u : Module.End K (ι → K⟦X⟧)) : K := ∑ a, covec q n a (u (vec q n a))

theorem sum_covec (hq : Unital q) (f : ι → K⟦X⟧) : ∑ a, covec q n a f • vec q n a = cut q n f := by
  funext i
  rw [cut_apply, hq.proj_eq_sum, sum_range, Fintype.sum_prod_type_right]
  simp [vec, covec, Pi.single_apply]

omit [Fintype ι] in
theorem vec_mem (hq : Unital q) (a) (i : ι) : vec q n a i ∈ poles q (a.2 / (q.natDegree + 1) + 1) := by
  rw [vec, Pi.single_apply]
  split_ifs
  exacts [hq.basis_mem (level_lt.1 (Nat.lt_succ_self _)), zero_mem _]

theorem tr_cut (hq : Unital q) : tr q n (u * cut q n * v) = tr q n (v * cut q n * u) := by
  simp only [tr, Module.End.mul_apply, ← sum_covec hq, map_sum, map_smul, smul_eq_mul]
  exact sum_comm.trans (sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_comm ..)

theorem tr_dwork (hq : Unital q) (Q a : ℕ) (g : Matrix ι ι K⟦X⟧) : tr q n (dwork Q a g) = ∑ i, cartierTrace q Q a (g i i) n := by
  refine (trace_congr (covec q n · ∘ₗ dwork Q a g)
    (fun b : ι × Fin ((q.natDegree + 1) * n) => coeff b.2 ∘ₗ .mulLeft K ((q : K⟦X⟧) ^ n) ∘ₗ .proj b.1 ∘ₗ dwork Q a g) (vec q n)
    (fun b => Pi.single b.1 (X ^ b.2.1 * (q : K⟦X⟧)⁻¹ ^ n)) fun f => (sum_covec hq _).trans ?_).trans ?_
  · funext i
    rw [cut_apply, proj_apply, numer, PowerSeries.trunc_apply, ← range_eq_Ico, sum_range, Fintype.sum_prod_type_right,
      ← Polynomial.coeToPowerSeries.ringHom_apply (φ := ∑ _ ∈ _, _), map_sum, mul_comm ((q : K⟦X⟧)⁻¹ ^ n), sum_mul]
    simp [Pi.single_apply, PowerSeries.monomial_eq_C_mul_X_pow, PowerSeries.smul_eq_C_mul, mul_assoc]
  · simp [Fintype.sum_prod_type, cartierTrace, sum_range, dwork_apply]

variable [IsUltrametricDist K]

omit [Fintype ι] in
theorem within_vec (hq : Unital q) {ε : ℝ} (hε : 0 ≤ ε) (a) (i : ι) :
    Within q ε (exp (ε * (a.2 / (q.natDegree + 1) + 1 : ℕ)) * 1) (vec q n a i) := by
  refine within_of_mem_poles hq hε (vec_mem hq a i) ?_
  rw [vec, Pi.single_apply]
  split_ifs
  exacts [hq.bd_basis _, bd_zero zero_le_one]

theorem vec_mem_rows (hq : Unital q) (a) : vec q n a ∈ rows q ι := mem_rows.2 fun i => ⟨1, one_pos, _, within_vec hq zero_le_one a i⟩

theorem tendsto_tail (hq : Unital q) (hu : Slope q θ u) (hv : Slope q η v) (h : θ * η < 1) :
    Tendsto (fun n => tr q n (u * v) - tr q n (u * cut q n * v)) atTop (𝓝 0) := by
  obtain ⟨ε, hε, ⟨C, hC⟩, D, hD⟩ := (positive.and ((rescale hv.pos hu.le).and hv.le)).exists
  have pos := mul_pos hv.pos hε
  have lt : θ * (η * ε) < ε := by nlinarith
  refine tendsto_of_decay (sub_pos.2 lt) |C * D * exp (η * ε)| fun n => ?_
  rw [tr, tr, ← sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a _ => ?_
  simp only [Module.End.mul_apply, ← map_sub]
  have := hC _ (v (vec q n a) - cut q n (v (vec q n a)))
    (fun i => within_sub_proj hq (hD _ _ (within_vec hq pos.le a) i) (mul_pos hu.pos pos).le lt.le n) a.1
  refine ((hq.within_iff_coord pos.le).1 this a.2).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_nonneg _)))
  rw [Nat.cast_succ, mul_add_one, exp_add, neg_mul (η * ε), exp_neg]
  field_simp

theorem tendsto_commutator (hq : Unital q) (hu : Slope q θ u) (hv : Slope q η v) (h : θ * η < 1) :
    Tendsto (fun n => tr q n (u * v) - tr q n (v * u)) atTop (𝓝 0) := by
  simpa [tr_cut (u := u) hq] using (tendsto_tail hq hu hv h).sub (tendsto_tail hq hv hu (by linarith))

end

end PCurvatureTheory.Trace.Nuclear
