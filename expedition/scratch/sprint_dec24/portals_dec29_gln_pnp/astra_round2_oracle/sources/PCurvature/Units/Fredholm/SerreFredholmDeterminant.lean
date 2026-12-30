import PCurvature.Units.Fredholm.ActionOnColumns
import PCurvature.Units.Fredholm.HadamardJacobi

namespace PCurvatureTheory.Diag.Fredholm
open Filter Topology PowerSeries
variable {K I : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] {A : I → I → K} {c : I → ℝ}

theorem exists_det (hc : Tendsto c cofinite (𝓝 0)) (hA : ∀ i j, ‖A i j‖ ≤ c j) :
    ∃ D : K⟦X⟧, constantCoeff D = 1 ∧ derivative D = -(D * mk fun m => ∑' k, (act A)^[m] (A · k) k) ∧
      ∀ ε > 0, ∃ C, Below ε C D ∧ ∀ (u : I → K) (b : ℝ), (∀ i, ‖u i‖ ≤ b) → ∀ a, Below ε (C * b) (D * mk fun m => (act A)^[m] u a) := by
  choose D D0 D' hD using exists_det_finite hA
  obtain ⟨a, a0, ha⟩ := exists_bound hc
  have le {u : I → K} {b} (hu : ∀ i, ‖u i‖ ≤ b) (S m i) : ‖(actOn S A)^[m] u i‖ ≤ a ^ m * b := by
    have := (norm_nonneg _).trans (hu i)
    induction m generalizing i with
    | zero => simpa using hu i
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => norm_mul_le_of_le ((hA i k).trans (ha k)) (ih k)
  have lim {u : I → K} {b} (hu : ∀ i, ‖u i‖ ≤ b) (m i) : Tendsto (fun S => (actOn S A)^[m] u i) atTop (𝓝 ((act A)^[m] u i)) := by
    induction m generalizing i with
    | zero => exact tendsto_const_nhds
    | succ m ih =>
      simp only [Function.iterate_succ_apply']
      exact tendsto_sum (by simpa using hc.mul_const (a ^ m * b)) (fun S k => norm_mul_le_of_le (hA i k) (le hu S m k)) fun k => (ih k).const_mul _
  have tr (m) := tendsto_sum (by simpa using hc.const_mul (a ^ m)) (fun S k => le (hA · k) S m k) fun k => lim (hA · k) m k
  have step (S m) := congrArg (coeff m) (D' S)
  simp only [coeff_derivative, map_neg, coeff_mul, coeff_mk] at step
  have ex (m) : ∃ d, Tendsto (fun S => coeff m (D S)) atTop (𝓝 d) := by
    induction m using Nat.strong_induction_on with | _ m ih => ?_
    rcases m with _ | m
    · exact ⟨1, by simp [D0]⟩
    · simp only [Nat.lt_succ_iff] at ih
      choose! d hd using ih
      exact ⟨_, ((tendsto_finsetSum (Finset.antidiagonal m) fun z hz => (hd z.1 (Finset.HasAntidiagonal.antidiagonal.fst_le hz)).mul (tr z.2)).neg.div_const _).congr
        fun S => (eq_div_of_mul_eq (Nat.cast_add_one_ne_zero m) (step S m)).symm⟩
  choose d hd using ex
  refine ⟨mk d, tendsto_nhds_unique (hd 0) (by simp [D0]), ?_, fun ε hε => ?_⟩
  · ext m
    simp only [coeff_derivative, map_neg, coeff_mul, coeff_mk]
    exact tendsto_nhds_unique (((hd _).mul_const _).congr (step · m)) (tendsto_finsetSum _ fun z _ => (hd z.1).mul (tr z.2)).neg
  obtain ⟨C, hC⟩ : ∃ C, Tendsto (fun S => ∏ j ∈ S, max 1 (c j / ε)) atTop (𝓝 C) :=
    ⟨_, hasProd_prod_of_ne_finset_one (L := .unconditional I) (f := fun j => max 1 (c j / ε)) (s := (eventually_cofinite.1 (hc.eventually_le_const hε)).toFinset)
      fun j hj => by simpa [div_le_one hε] using hj⟩
  refine ⟨C, fun m => ?_, fun u b hu i m => ?_⟩
  · simpa using le_of_tendsto_of_tendsto' (hd m).norm (hC.mul_const _) fun S => (hD S ε hε).1 m
  · simp only [coeff_mul, coeff_mk]
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun z _ => (hd z.1).mul (lim hu z.2 i)).norm ((hC.mul_const _).mul_const _) ?_
    filter_upwards [eventually_ge_atTop {i}] with S hS
    simpa only [coeff_mul, coeff_mk] using (hD S ε hε).2 u b hu i (by simpa using hS) m

end PCurvatureTheory.Diag.Fredholm
