import PCurvature.TraceFormula.OverconvergentSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand

namespace PCurvatureTheory.Trace.Series
open PowerSeries Finset Filter Topology
open scoped Polynomial

section Formal
variable {R : Type*} [CommRing R] {Q a : ℕ}

theorem stretch_eq (hQ : Q ≠ 0) (f : R⟦X⟧) : stretch Q f = PowerSeries.expand Q hQ f := by
  ext; rw [coeff_expand, stretch, coeff_mk]

theorem coe_expand (hQ : Q ≠ 0) (P : R[X]) : (Polynomial.expand R Q P : R⟦X⟧) = stretch Q (P : R⟦X⟧) := by
  ext; simp [stretch, Polynomial.coeff_expand (Nat.pos_of_ne_zero hQ)]

theorem cartier_stretch_mul (ha : a < Q) (P : R[X]) (f : R⟦X⟧) :
    cartier Q a ((Polynomial.expand R Q P : R⟦X⟧) * f) = (P : R⟦X⟧) * cartier Q a f := by
  induction P using Polynomial.induction_on' with
  | add P P' h h' => simp [add_mul, h, h']
  | monomial n c =>
    ext k
    have : n * Q ≤ Q * k + a ↔ n ≤ k := ⟨fun h => by by_contra! h'; nlinarith, fun h => by nlinarith⟩
    simp only [Polynomial.expand_monomial, Polynomial.coe_monomial, monomial_eq_C_mul_X_pow, mul_assoc, coeff_cartier, coeff_C_mul,
      coeff_X_pow_mul', this]
    split_ifs with h
    · rw [Nat.mul_sub, mul_comm n, Nat.sub_add_comm (Nat.mul_le_mul_left Q h)]
    · rfl

end Formal

variable {K : Type*} [NormedField K] {q s t : K[X]} {Q E M N : ℕ} {ε a b r : ℝ} {f : K⟦X⟧}

def Tail (N : ℕ) (b : ℝ) (f : K⟦X⟧) : Prop := ∀ k, N ≤ k → ‖coeff k f‖ ≤ b

theorem within_iff_tail : Within q ε b f ↔ ∀ n, Tail ((q.natDegree + 1) * n) (b * Real.exp (-ε) ^ n) ((q : K⟦X⟧) ^ n * f) := by
  simp only [Within, Tail, mul_comm (-ε), Real.exp_nat_mul]

theorem exists_defect (h : Stable q Q) : ∃ ρ < 1, Bd ρ ((q ^ Q - Polynomial.expand K Q q : K[X]) : K⟦X⟧) :=
  let ⟨k, hk⟩ := exists_bd_coeff (q ^ Q - Polynomial.expand K Q q)
  ⟨_, h.frob k, hk⟩

theorem eventually_defect (h : Stable q Q) (c : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Bd (Real.exp (-(c * ε))) ((q ^ Q - Polynomial.expand K Q q : K[X]) : K⟦X⟧) := by
  obtain ⟨ρ, hρ, h⟩ := exists_defect h
  have : Tendsto (fun ε => Real.exp (-(c * ε))) (𝓝 0) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact ((this.eventually_const_lt hρ).filter_mono nhdsWithin_le_nhds).mono fun _ e => h.mono e.le

theorem natDegree_defect : (q ^ Q - Polynomial.expand K Q q).natDegree ≤ (q.natDegree + 1) * Q :=
  (Polynomial.natDegree_sub_le ..).trans (by simp [Polynomial.natDegree_expand, mul_comm Q, add_mul])

variable [IsUltrametricDist K]

theorem Tail.mul (h : Tail N b f) (hs : Bd a (s : K⟦X⟧)) (hM : s.natDegree + N ≤ M) : Tail M (a * b) ((s : K⟦X⟧) * f) := fun k hk => by
  have h0 := mul_nonneg hs.nonneg ((norm_nonneg _).trans (h N le_rfl))
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun i hi => ?_
  rw [mem_antidiagonal] at hi
  by_cases hi : s.natDegree < i.1
  · simpa [Polynomial.coeff_eq_zero_of_natDegree_lt hi]
  · exact norm_mul_le_of_le (hs _) (h _ (by omega))

theorem tail_change (hr : Bd r ((t - s : K[X]) : K⟦X⟧)) (hE : (t - s).natDegree ≤ E)
    (h : ∀ n, Tail (E * n) (b * r ^ n) ((s : K⟦X⟧) ^ n * f)) (n : ℕ) : Tail (E * n) (b * r ^ n) ((t : K⟦X⟧) ^ n * f) := fun k hk => by
  rw [← add_sub_cancel s t, Polynomial.coe_add, add_pow, sum_mul, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty nonempty_range_add_one fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hi)
  have := (h i).mul (s := (t - s) ^ j) (a := r ^ j) (by rw [Polynomial.coe_pow]; exact hr.pow j)
    (by linarith [Polynomial.natDegree_pow_le_of_le j hE]) k le_rfl
  rw [Nat.add_sub_cancel_left, mul_right_comm, ← nsmul_eq_mul', map_nsmul, mul_assoc, mul_left_comm, ← Polynomial.coe_pow]
  refine (IsUltrametricDist.norm_nsmul_le _ _).trans (this.trans_eq ?_)
  ring

theorem within_cartier (h : Bd (Real.exp (-(Q * ε))) ((q ^ Q - Polynomial.expand K Q q : K[X]) : K⟦X⟧)) {a : ℕ} (ha : a < Q)
    (hf : Within q ε b f) : Within q (Q * ε) b (cartier Q a f) := within_iff_tail.2 fun n k hk => by
  rw [← Polynomial.coe_pow, ← cartier_stretch_mul ha, coeff_cartier, map_pow, Polynomial.coe_pow]
  refine tail_change (s := q ^ Q) (by simpa using h.neg) (Polynomial.natDegree_sub.trans_le natDegree_defect) (fun n => ?_) n _
    (by nlinarith)
  rw [Polynomial.coe_pow, ← pow_mul, mul_assoc, ← mul_neg, Real.exp_nat_mul, ← pow_mul]
  exact within_iff_tail.1 hf _

theorem within_stretch (hq : Unital q) (hQ : Q ≠ 0) (hε : 0 ≤ ε)
    (h : Bd (Real.exp (-(Q * ε))) ((q ^ Q - Polynomial.expand K Q q : K[X]) : K⟦X⟧)) (hf : Within q (Q * ε) b f) :
    Within q ε (b * Real.exp (Q * ε)) (stretch Q f) := fun n k hk => by
  have t := tail_change (b := b) (f := stretch Q f) h natDegree_defect (fun n k hk => by
    rw [coe_expand hQ, stretch_eq hQ, stretch_eq hQ, ← map_pow, ← map_mul, coeff_expand]
    split_ifs
    · exact within_iff_tail.1 hf n _ ((Nat.le_div_iff_mul_le (by omega)).2 (by linarith))
    · have := hf.nonneg
      rw [norm_zero]; positivity)
  obtain ⟨m, j, hj, rfl⟩ : ∃ m j, j < Q ∧ j + Q * m = n := ⟨_, _, Nat.mod_lt _ (by omega), Nat.mod_add_div ..⟩
  have := (t m).mul (s := q ^ j) (a := 1) (by simpa using hq.bd_pow j) (by rw [Polynomial.natDegree_pow]; nlinarith) k le_rfl
  rw [Polynomial.coe_pow, Polynomial.coe_pow, ← pow_mul, ← mul_assoc, ← pow_add, one_mul] at this
  refine this.trans ?_
  rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hf.nonneg
  have : (j : ℝ) < Q := mod_cast hj
  push_cast
  nlinarith

theorem stable_mul (h : Stable q Q) (h' : Stable q N) : Stable q (Q * N) where
  toUnital := h.toUnital
  one_lt := Nat.one_lt_mul_iff.2 (by have := h.one_lt; have := h'.one_lt; omega)
  small := by simpa using (mul_le_of_le_one_right (norm_nonneg _) h'.small.le).trans_lt h.small
  frob k := by
    obtain ⟨ρ, hρ, b⟩ := exists_defect h
    obtain ⟨σ, hσ, b'⟩ := exists_defect h'
    have hQ := h.one_lt.ne_bot
    rw [Polynomial.coe_sub, Polynomial.coe_pow, coe_expand hQ] at b
    refine (bd_coe.1 ((((b.pow_sub_pow (h.bd_pow Q) (h.bd.stretch Q) N).mono (le_max_left ρ σ)).add
      ((b'.stretch Q).mono (le_max_right ρ σ))).congr ?_) k).trans_lt (max_lt hρ hσ)
    simp [Polynomial.expand_mul, coe_expand hQ, stretch_eq hQ, pow_mul]

end PCurvatureTheory.Trace.Series
