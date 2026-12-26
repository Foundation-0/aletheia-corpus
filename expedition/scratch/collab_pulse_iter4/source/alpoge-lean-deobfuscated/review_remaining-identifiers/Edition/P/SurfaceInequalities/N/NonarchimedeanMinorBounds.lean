/- Reading edition
Bounds determinants under nonarchimedean absolute values by row bounds, expands rank-one
row updates, and compares factorial and exponential sizes. Uses these to control suprema
of minors of line grading matrices.
-/

import P.SurfaceInequalities.P.PointCoordinatePrerequisites

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4 MvPolynomial
open scoped Classical


namespace PoleOrderBound

lemma abs_sum_le_of_forall_le3 {K ι : Type*} [Field K] (v : AbsoluteValue K ℝ) (hWitness : IsNonarchimedean v)
    (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ => by simpa using hB) ?_
  intro a s ha ih hf
  rw [Finset.sum_insert ha]
  exact (hWitness _ _).trans (sup_le (hf a (Finset.mem_insert_self a s))
    (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma abs_det_le_prod_row_bounds {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hWitness : IsNonarchimedean v)
    {q : ℕ} (P : Matrix (Fin q) (Fin q) K) (R : Fin q → ℝ) (hR : ∀ i, 0 ≤ R i)
    (hP : ∀ i j, v (P i j) ≤ R i) : v P.det ≤ ∏ i, R i := by
  rw [Matrix.det_apply]
  refine abs_sum_le_of_forall_le3 v hWitness _ _ (Finset.prod_nonneg fun i _ => hR i) fun σ _ => ?_
  rw [v.map_units_int_smul, v.map_prod]
  calc ∏ i, v (P (σ i) i) ≤ ∏ i, R (σ i) :=
        Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hP _ _)
    _ = ∏ i, R i := Equiv.prod_comp σ R

lemma det_add_rank_one_rows_eq {K : Type*} [Field K] {q : ℕ} (x y : Fin q → K) (S : Finset (Fin q)) :
    ∀ A : Matrix (Fin q) (Fin q) K,
      (Matrix.of fun i j => if i ∈ S then A i j + x i * y j else A i j).det =
        A.det + ∑ i ∈ S, x i * (A.updateRow i y).det := by
  refine Finset.induction_on S ?_ ?_
  · intro A
    simp only [Finset.sum_empty, add_zero]
    congr 1
  · intro k S hk ih A
    set A' := A.updateRow k (A k + x k • y) with hA'
    have h1 : (Matrix.of fun i j => if i ∈ insert k S then A i j + x i * y j else A i j) =
        Matrix.of fun i j => if i ∈ S then A' i j + x i * y j else A' i j := by
      ext i j
      by_cases hik : i = k
      · subst hik; simp [hA', hk]
      · simp [hA', hik]
    have h2 : A'.det = A.det + x k * (A.updateRow k y).det := by
      rw [hA', Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
    have h3 : ∀ i ∈ S, (A'.updateRow i y).det = (A.updateRow i y).det := by
      intro i hi
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      have : A'.updateRow i y = (A.updateRow i y).updateRow k
          ((A.updateRow i y) k + x k • (A.updateRow i y) i) := by
        rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm hik), hA',
          Matrix.updateRow_comm _ hik]
      rw [this, Matrix.det_updateRow_add_smul_self _ (Ne.symm hik)]
    rw [h1, ih A', h2, Finset.sum_insert hk, Finset.sum_congr rfl fun i hi => by rw [h3 i hi]]
    ring

lemma nonarch_det_add_rank_one_le {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hWitness : IsNonarchimedean v)
    {q : ℕ} (N : Matrix (Fin q) (Fin q) K) (x y : Fin q → K) {B : ℝ} (hB : 1 ≤ B)
    (hN : ∀ i j, v (N i j) ≤ 1) (hxy : ∀ i j, v (x i * y j) ≤ B) :
    v (Matrix.of fun i j => N i j + x i * y j).det ≤ B := by
  have h := det_add_rank_one_rows_eq x y Finset.univ N
  simp only [Finset.mem_univ, ite_true] at h
  rw [h]
  refine (hWitness _ _).trans (sup_le ?_ ?_)
  · calc v N.det ≤ ∏ _i : Fin q, (1 : ℝ) :=
          abs_det_le_prod_row_bounds v hWitness N _ (fun _ => zero_le_one) (fun i j => hN i j)
      _ = 1 := by simp
      _ ≤ B := hB
  · refine abs_sum_le_of_forall_le3 v hWitness _ _ (zero_le_one.trans hB) fun i _ => ?_
    rw [← Matrix.det_updateRow_smul]
    calc v (N.updateRow i (x i • y)).det ≤ ∏ a, (if a = i then B else 1) := by
          refine abs_det_le_prod_row_bounds v hWitness _ _ (fun a => by split_ifs <;> linarith) fun a j => ?_
          by_cases ha : a = i
          · subst ha; simpa using hxy a j
          · simpa [ha, Matrix.updateRow_ne ha] using hN a j
      _ = B := by simp

lemma factorial_mul_exp_pow_le_exp (q r : ℕ) (hq : q ≤ r) {η : ℝ} (hη : 0 ≤ η) :
    (q.factorial : ℝ) * Real.exp η ^ q ≤ Real.exp (r * (r + η)) := by
  have h1 : (q.factorial : ℝ) ≤ Real.exp (q * q) := by
    calc (q.factorial : ℝ) ≤ (q : ℝ) ^ q := by exact_mod_cast Nat.factorial_le_pow q
      _ ≤ Real.exp q ^ q :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (q : ℝ)]) q
      _ = Real.exp (q * q) := by rw [← Real.exp_nat_mul]
  have h2 : Real.exp η ^ q = Real.exp (q * η) := by rw [← Real.exp_nat_mul]
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hQNonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  calc (q.factorial : ℝ) * Real.exp η ^ q ≤ Real.exp (q * q) * Real.exp (q * η) := by
        rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (q * q + q * η) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (r * (r + η)) := Real.exp_le_exp.mpr (by nlinarith)

lemma factorial_mul_exp_le_of_le_one (q : ℕ) (hq : q ≤ 1) {η : ℝ} (hη : 0 ≤ η) :
    (q.factorial : ℝ) * Real.exp η ^ q ≤ Real.exp η := by
  interval_cases q
  · simpa using Real.one_le_exp hη
  · simp

variable {k : Type} [Field k] (v : AbsoluteValue k ℝ) {s r : ℕ} (b : Fin s → k)
  (u : Fin r → Fin s → k)

lemma one_le_sup_abs_det (n : ℕ) :
    1 ≤ ⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
      v (Matrix.of fun i j => dividedDifference4 b (u (σ.1 i)) (σ.2 j)).det := by
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)))
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove
    ((fun i => i.elim0, fun i => i.elim0) : (Fin 0 → Fin r) × (Fin 0 → Fin s × Fin s)))
  simp

lemma entry_le_iSup_minors (a : Fin r) (π : Fin s × Fin s) :
    v (dividedDifference4 b (u a) π) ≤ ⨆ (q : Fin (1 + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
      v (Matrix.of fun i j => dividedDifference4 b (u (σ.1 i)) (σ.2 j)).det := by
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove (⟨1, by norm_num⟩ : Fin (1 + 1)))
  refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove
    ((fun _ => a, fun _ => π) : (Fin 1 → Fin r) × (Fin 1 → Fin s × Fin s)))
  simp [Matrix.det_unique]

lemma iSup_minors_le_of_forall (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ q : ℕ, q ≤ n → ∀ σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s),
      v (Matrix.of fun i j => dividedDifference4 b (u (σ.1 i)) (σ.2 j)).det ≤ B) :
    (⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
      v (Matrix.of fun i j => dividedDifference4 b (u (σ.1 i)) (σ.2 j)).det) ≤ B :=
  Real.iSup_le (fun q => Real.iSup_le (fun σ => h q (Nat.lt_succ_iff.mp q.isLt) σ) hB) hB

lemma log_minor_le_of_det_le_exp (n : ℕ) {B : ℝ}
    (h : ∀ q : ℕ, q ≤ n → ∀ σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s),
      v (Matrix.of fun i j => dividedDifference4 b (u (σ.1 i)) (σ.2 j)).det ≤ Real.exp B) :
    logSupDividedDifferenceDet v b u n ≤ B := by
  unfold logSupDividedDifferenceDet
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (one_le_sup_abs_det v b u n))]
  exact iSup_minors_le_of_forall v b u n (Real.exp_pos B).le h

end PoleOrderBound

theorem minor_bound_facts_holds : PoleOrderBound := by
  intro v s r b u
  refine ⟨fun η hη hS => ?_, fun η hη hS => ?_, fun hWitness p hp hRest => ?_⟩
  · refine PoleOrderBound.log_minor_le_of_det_le_exp v b u r fun q hq σ => ?_
    calc v (Matrix.of fun i j => dividedDifference4 b (u (σ.1 i)) (σ.2 j)).det
        ≤ (Fintype.card (Fin q)).factorial • Real.exp η ^ Fintype.card (Fin q) :=
          Matrix.det_le fun i j => (hS (σ.1 i)).2 (σ.2 j)
      _ = (q.factorial : ℝ) * Real.exp η ^ q := by simp [nsmul_eq_mul]
      _ ≤ Real.exp (r * (r + η)) := PoleOrderBound.factorial_mul_exp_pow_le_exp q r hq hη
  · refine PoleOrderBound.log_minor_le_of_det_le_exp v b u 1 fun q hq σ => ?_
    calc v (Matrix.of fun i j => dividedDifference4 b (u (σ.1 i)) (σ.2 j)).det
        ≤ (Fintype.card (Fin q)).factorial • Real.exp η ^ Fintype.card (Fin q) :=
          Matrix.det_le fun i j => hS (σ.1 i) (σ.2 j)
      _ = (q.factorial : ℝ) * Real.exp η ^ q := by simp [nsmul_eq_mul]
      _ ≤ Real.exp η := PoleOrderBound.factorial_mul_exp_le_of_le_one q hq hη
  · obtain ⟨ρ, c, hρ, hc, hN⟩ := hRest.rank
    have hp1 : v (p : Qbar) ≤ 1 :=
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hWitness
    refine ⟨?_, fun a π => ?_⟩
    · have h1 := PoleOrderBound.one_le_sup_abs_det v b u 1
      refine PoleOrderBound.log_minor_le_of_det_le_exp v b u r fun q hq σ => ?_
      rw [logSupDividedDifferenceDet, Real.exp_log (lt_of_lt_of_le one_pos h1)]
      have hM : (Matrix.of fun i j => dividedDifference4 b (u (σ.1 i)) (σ.2 j)) = Matrix.of fun i j =>
          (dividedDifference4 b (u (σ.1 i)) (σ.2 j) - c (σ.2 j) * ρ (σ.1 i)) + ρ (σ.1 i) * c (σ.2 j) := by
        ext i j; simp only [Matrix.of_apply]; ring
      rw [hM]
      refine PoleOrderBound.nonarch_det_add_rank_one_le v hWitness _ _ _ h1 (fun i j => hN _ _) fun i j => ?_
      have he := PoleOrderBound.entry_le_iSup_minors v b u (σ.1 i) (σ.2 j)
      have hd := hN (σ.1 i) (σ.2 j)
      have hsum : ρ (σ.1 i) * c (σ.2 j) = dividedDifference4 b (u (σ.1 i)) (σ.2 j) +
          -(dividedDifference4 b (u (σ.1 i)) (σ.2 j) - c (σ.2 j) * ρ (σ.1 i)) := by ring
      rw [hsum]
      refine (hWitness _ _).trans (sup_le he ?_)
      rw [AbsoluteValue.map_neg]
      exact hd.trans h1
    · have hsum : (p : Qbar) * dividedDifference4 b (u a) π = c π * ((p : Qbar) * ρ a) +
          (p : Qbar) * (dividedDifference4 b (u a) π - c π * ρ a) := by ring
      rw [hsum]
      refine (hWitness _ _).trans (sup_le ?_ ?_)
      · rw [map_mul]
        exact (mul_le_mul (hc π) (hρ a) (v.nonneg _) zero_le_one).trans_eq (one_mul 1)
      · rw [map_mul]
        exact (mul_le_mul hp1 (hN a π) (v.nonneg _) zero_le_one).trans_eq (one_mul 1)

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
