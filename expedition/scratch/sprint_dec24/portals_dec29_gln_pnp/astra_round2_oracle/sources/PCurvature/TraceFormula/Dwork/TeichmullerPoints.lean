import PCurvature.TraceFormula.OverconvergentSeries.Main
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

namespace PCurvatureTheory.Trace.Series
open PowerSeries Finset Filter Topology
open scoped Polynomial

variable {K : Type*} [NormedField K] {q : K[X]} {Q M : ℕ} {ρ b : ℝ} {f g : K⟦X⟧} {α : K}

theorem exists_sum_roots [CharZero K] [IsAlgClosed K] (hM : 0 < M) : ∃ Z : Finset K, (∀ α, α ∈ Z ↔ α ^ (M + 1) = α) ∧
    ∀ (f : K⟦X⟧) (L : ℕ), 0 < L → ∑ α ∈ Z, (trunc (M * L) f).eval α = coeff 0 f + M * ∑ k ∈ range L, coeff (M * k) f := by
  classical
  have := NeZero.of_pos hM
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K M
  refine ⟨insert 0 ((range M).image (ζ ^ ·)), fun α => ?_, fun f L hL => ?_⟩
  · rw [mem_insert, pow_succ, mul_left_eq_self₀, or_comm]
    simp only [mem_image, mem_range]
    exact or_congr_left ⟨by rintro ⟨i, -, rfl⟩; rw [pow_right_comm, hζ.pow_eq_one, one_pow], hζ.eq_pow_of_pow_eq_one⟩
  rw [sum_insert (by simp [hζ.ne_zero hM.ne']), sum_image hζ.injOn_pow, ← Polynomial.coeff_zero_eq_eval_zero, coeff_trunc,
    ite_eq_left (by positivity), add_right_inj]
  simp only [← Polynomial.eval₂_id, eval₂_trunc_eq_sum_range, RingHom.id_apply]
  rw [sum_comm, mul_sum]
  refine (sum_of_injOn (M * ·) (mul_right_injective₀ hM.ne').injOn (fun k => by simp [hM]) (fun i hi h => ?_) fun k _ => ?_).symm
  · have : ζ ^ i ≠ 1 := fun e => by
      obtain ⟨k, rfl⟩ := hζ.dvd_of_pow_eq_one _ e
      exact h ⟨k, by simpa [hM] using hi, rfl⟩
    simp only [pow_right_comm ζ _ i]
    rw [← mul_sum, geom_sum_eq this, pow_right_comm, hζ.pow_eq_one]
    simp
  · simp only [pow_right_comm ζ _ (M * k)]
    simp [pow_mul, hζ.pow_eq_one]

variable [IsUltrametricDist K]

theorem bd_pow_pow (hf : Bd 1 f) (hg : Bd 1 g) (h : Bd ρ (f - g)) (hQ : ‖(Q : K)‖ ≤ ρ) (j : ℕ) :
    Bd (ρ ^ j) (f ^ Q ^ j - g ^ Q ^ j) := by
  induction j with
  | zero => simpa using hf.sub hg
  | succ j ih =>
    rw [pow_succ Q, pow_mul, pow_mul, ← geom_sum₂_mul, pow_succ']
    have hg' := hg.unit_pow (Q ^ j)
    refine Bd.mul (((Bd.sum (s := range Q) h.nonneg fun i _ =>
      ((h.pow_sub_pow hf hg _).pow_sub_pow (hf.unit_pow _) hg' i).mul_unit (hg'.unit_pow (Q - 1 - i))).add
        (((bd_C _).mono hQ).mul_unit (hg'.unit_pow (Q - 1)))).congr ?_) ih
    simp only [sub_mul, sum_sub_distrib, geom_sum₂_self, map_natCast, sub_add_cancel]

theorem exists_bd_pow (h : Stable q Q) : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ j, Bd (δ j) (((q ^ Q) ^ Q ^ j - Polynomial.expand K Q q ^ Q ^ j : K[X]) : K⟦X⟧) := by
  obtain ⟨ρ, hρ, b⟩ := exists_defect h
  simp only [Polynomial.coe_sub, Polynomial.coe_pow, coe_expand h.one_lt.ne_bot] at b ⊢
  exact ⟨_, tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (max_lt hρ h.small),
    bd_pow_pow (h.bd_pow Q) (h.bd.stretch Q) (b.mono (le_max_left ..)) (le_max_right ..)⟩

theorem tendsto_eval_pow (h : Stable q (M + 1)) (hα : ‖α‖ ≤ 1) (e : α ^ (M + 1) = α) (hu : ‖q.eval α‖ = 1) :
    Tendsto (fun j => q.eval α ^ (M * (M + 1) ^ j)) atTop (𝓝 1) := by
  obtain ⟨δ, hδ, b⟩ := exists_bd_pow h
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun j => ?_) hδ)
  have := (b j).norm_eval hα
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.expand_eval, e] at this
  rwa [← pow_mul, add_one_mul, pow_add, ← sub_one_mul, norm_mul, norm_pow, hu, one_pow, mul_one] at this

theorem tendsto_numer_zero (hq : Unital q) (hα : ‖α‖ ≤ 1) (hu : ‖q.eval α‖ ≠ 1) (hf : Over q f) :
    Tendsto (fun n => (numer q n f).eval α) atTop (𝓝 0) := by
  obtain ⟨ε, hε, b, w⟩ := hf
  obtain ⟨r, hr, h₁, h₂⟩ : ∃ r < 1, ‖q.eval α‖ ≤ r ∧ Real.exp (-ε) ≤ r :=
    ⟨_, max_lt ((hq.bd.norm_eval hα).lt_of_ne hu) (by simpa), le_max_left .., le_max_right ..⟩
  have h0 := (norm_nonneg _).trans h₁
  have := w.nonneg
  refine (tendsto_add_atTop_iff_nat 1).1 (squeeze_zero_norm (a := fun n => b * r ^ n) (fun n => ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hr).const_mul b))
  induction n with
  | zero => simpa using (hq.bd_numer w.bd 1).norm_eval hα
  | succ n ih =>
    rw [← sub_add_cancel (Polynomial.eval α _) (q.eval α * (numer q (n + 1) f).eval α)]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le ((norm_numer_succ hq hα hε.le w _).trans (by gcongr)) ((norm_mul_le_of_le h₁ ih).trans_eq (by ring)))

end PCurvatureTheory.Trace.Series
