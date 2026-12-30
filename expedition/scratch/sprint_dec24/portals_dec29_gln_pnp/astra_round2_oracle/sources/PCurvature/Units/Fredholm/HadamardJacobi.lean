import PCurvature.Units.Fredholm.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace PCurvatureTheory.Diag.Fredholm
open PowerSeries Finset IsUltrametricDist
variable {K I : Type*} [NormedField K] {ε a b : ℝ} {f g : K⟦X⟧}

theorem Below.nonneg (h : Below ε a f) : 0 ≤ a := by simpa using (norm_nonneg _).trans (h 0)

theorem below_C (hε : 0 ≤ ε) {x : K} (h : ‖x‖ ≤ a) : Below ε a (C x) := fun m => by
  have := (norm_nonneg _).trans h
  rcases m with _ | m
  · simpa
  · simp; positivity

theorem derivative_prod [DecidableEq I] (S : Finset I) (f : I → K⟦X⟧) :
    derivative (∏ i ∈ S, f i) = ∑ j ∈ S, ∏ i ∈ S, if i = j then derivative (f j) else f i := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, Derivation.leibniz, ih, sum_insert ha, add_comm, smul_sum]
    congr 1
    · rw [prod_insert ha, prod_ite_of_false fun i hi => ne_of_mem_of_not_mem hi ha]; simp [mul_comm]
    · exact sum_congr rfl fun j hj => by rw [prod_insert ha]; simp [(ne_of_mem_of_not_mem hj ha).symm]

theorem derivative_det [DecidableEq I] [Fintype I] (N : Matrix I I K⟦X⟧) :
    derivative N.det = ∑ j, N.adjugate.mulVec (fun i => derivative (N i j)) j := by
  simp only [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.det_apply, map_sum, Units.smul_def, map_zsmul,
    derivative_prod, smul_sum]
  refine sum_comm.trans (sum_congr rfl fun j _ => sum_congr rfl fun s _ => congrArg _ (prod_congr rfl fun i _ => ?_))
  by_cases h : i = j <;> simp [h]

variable [IsUltrametricDist K]

theorem Below.sum (hε : 0 ≤ ε) (ha : 0 ≤ a) (S : Finset I) {f : I → K⟦X⟧} (h : ∀ i, Below ε a (f i)) : Below ε a (∑ i ∈ S, f i) := fun m => by
  rw [map_sum]
  exact norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => h i m

theorem Below.mul (hε : 0 ≤ ε) (hf : Below ε a f) (hg : Below ε b g) : Below ε (a * b) (f * g) := fun m => by
  have := hf.nonneg
  have := hg.nonneg
  rw [coeff_mul]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => (norm_mul_le_of_le (hf _) (hg _)).trans_eq ?_
  rw [← mem_antidiagonal.1 hi]; ring

theorem Below.det [DecidableEq I] [Fintype I] (hε : 0 ≤ ε) {N : Matrix I I K⟦X⟧} {c : I → ℝ} (h : ∀ i j, Below ε (c j) (N i j)) :
    Below ε (∏ j, c j) N.det := by
  rw [Matrix.det_apply]
  refine .sum hε (prod_nonneg fun j _ => (h j j).nonneg) _ fun s => ?_
  have (S : Finset I) : Below ε (∏ j ∈ S, c j) (∏ j ∈ S, N (s j) j) := by
    induction S using Finset.induction with
    | empty => simpa using below_C hε (norm_one (α := K)).le
    | insert a S ha ih => simpa only [prod_insert ha] using (h _ _).mul hε ih
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with e | e <;> simpa [e, Below] using this univ

def actOn (S : Finset I) (A : I → I → K) (u : I → K) (i : I) : K := ∑ k ∈ S, A i k * u k

theorem exists_det_finite {A : I → I → K} {c : I → ℝ} (hA : ∀ i j, ‖A i j‖ ≤ c j) (S : Finset I) :
    ∃ D : K⟦X⟧, constantCoeff D = 1 ∧ derivative D = -(D * mk fun m => ∑ k ∈ S, (actOn S A)^[m] (A · k) k) ∧
      ∀ ε > 0, Below ε (∏ j ∈ S, max 1 (c j / ε)) D ∧ ∀ (u : I → K) (b : ℝ), (∀ i, ‖u i‖ ≤ b) → ∀ a ∈ S,
        Below ε ((∏ j ∈ S, max 1 (c j / ε)) * b) (D * mk fun m => (actOn S A)^[m] u a) := by
  classical
  let N : Matrix S S K⟦X⟧ := 1 - .of fun i j : S => X * C (A i j)
  have key (u : I → K) (a : S) : N.adjugate.mulVec (fun i => C (u i)) a = N.det * mk fun m => (actOn S A)^[m] u a := by
    have : N.mulVec (fun i => mk fun m => (actOn S A)^[m] u i) = fun i : S => C (u i) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      ext i (_ | m)
      · simp [Matrix.mulVec, dotProduct]
      · simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, map_sub, map_sum, coeff_mk, Matrix.of_apply, mul_assoc, coeff_succ_X_mul,
          coeff_C_mul, Function.iterate_succ_apply', coeff_succ_C, sub_eq_zero]
        exact (sum_coe_sort _ _).symm
    rw [← this, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  refine ⟨N.det, ?_, ?_, fun ε hε => ?_⟩
  · rw [RingHom.map_det, ← Matrix.det_one (n := S)]
    congr 1; ext i j; simp [N, Matrix.one_apply]
  · have (i j : S) : derivative (N i j) = -C (A i j) := by by_cases h : i = j <;> simp [N, h]
    simp only [derivative_det, this, ← Pi.neg_def, Matrix.mulVec_neg, Pi.neg_apply, fun j => key (A · j), sum_neg_distrib, ← mul_sum]
    congr 2; ext m
    simp only [map_sum, coeff_mk, ← sum_coe_sort S]
  have one (P : Prop) [Decidable P] (j) : Below ε (max 1 (c j / ε)) (if P then 1 else 0 : K⟦X⟧) := by
    split_ifs
    exacts [by simpa using below_C (x := (1 : K)) hε.le (a := max 1 (c j / ε)) (by simp), fun m => by simp; positivity]
  have hN (i j : S) : Below ε (max 1 (c j / ε)) (N i j) := fun m => by
    by_cases h : m = 1
    · have : ‖A i j‖ ≤ max 1 (c j / ε) * ε := (hA i j).trans ((div_le_iff₀ hε).1 (le_max_right _ _))
      by_cases e : i = j <;> simpa [N, h, e] using this
    · simpa [N, Matrix.one_apply, coeff_X, h] using one (i = j) j m
  rw [← prod_coe_sort]
  refine ⟨.det hε.le hN, fun u b hu a ha => ?_⟩
  have := (norm_nonneg _).trans (hu a)
  rw [← key u ⟨a, ha⟩]
  refine .sum hε.le (by positivity) _ fun k => .mul hε.le ?_ (below_C hε.le (hu k))
  simp only [Matrix.adjugate_apply]
  refine .det hε.le fun i j => ?_
  by_cases h : i = k
  · simpa [h, Pi.single_apply] using one (j = ⟨a, ha⟩) j
  · simpa [h] using hN i j

end PCurvatureTheory.Diag.Fredholm
