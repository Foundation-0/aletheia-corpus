import Conjectures.RiveroTailOscillation.Process

/-!
# Rivero's tail-equivalence conjecture is false

For a real Lévy process `X` which drifts to `-∞`, put
`R(x) = P(∫₀^∞ e^(X_t) dt > e^x) / P(sup_{t>0} X_t > x)`. Rivero conjectured that `R(x)` converges
to a positive finite constant as `x → ∞`. We construct a Lévy process for which `R` has different
finite limits along `2 ^ (n ^ 2) - 1` and `2 ^ (n ^ 2) + 1`.

* `separated_limits` is the goal of the mission `rivero-tail-equivalence`, with the definitions
  `levy` and `ratio` of that mission.
* `separated_limits_nonarithmetic` gives in addition that `X 1` is not almost surely in a
  lattice `h ℤ`, for any real `h`.
* `ratio_not_convergent` gives a process with these properties for which `R(x)` has no finite limit
  as `x → ∞`.

## The process

It is simpler than the process of the written proof: a compound Poisson process of rate one,
without a Gaussian part and with a discrete jump law. A jump is `2 ^ (k ^ 2)` with probability
`2 ^ (-20) e^(-2 ^ (k ^ 2) / 2) / 2 ^ (k ^ 2)` for `k ≥ 1`, and `-32 √2` otherwise. The
waiting times make the law of the exponential functional free of atoms in `(0, ∞)`. The supremum
has no atoms at the points used at the offsets `-1` and `1`, since `√2` is irrational and the
positive jumps are even integers.

## Files

* `Model`: the product space of waiting times and labels, and the splitting of a sample at an index.
* `Moments`: exponential moments up to the first jump of label at least `n`.
* `Tail`: the limit theorem at the points `2 ^ (n ^ 2) + t`.
* `Functionals`: its application to the supremum and to the exponential functional.
* `Process`: the path, its independent and stationary increments, and the link to the functionals.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace RiveroTailOscillation

noncomputable section

/-- The ratio of the tail of the exponential functional at `e^x` and the tail of the supremum over
positive times at `x`. This is the definition of the mission `rivero-tail-equivalence`. -/
def ratio {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℝ → Ω → ℝ) (x : ℝ) : ℝ :=
  (μ {ω | ENNReal.ofReal (Real.exp x) <
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (X t ω))}).toReal /
  (μ {ω | ∃ t : ℝ, 0 < t ∧ x < X t ω}).toReal

lemma law_exceeds (x : ℝ) : law {ω | ∃ t : ℝ, 0 < t ∧ x < proc t ω} = tail supV x := by
  refine measure_congr ?_
  filter_upwards [ae_good] with ω hω
  exact propext (hω.exists_lt_proc_iff x)

lemma ratio_proc (x : ℝ) : ratio law proc x = (tail intV x).toReal / (tail supV x).toReal := by
  rw [ratio, law_exceeds]
  congr 2
  refine measure_congr ?_
  filter_upwards [ae_good] with ω hω
  refine propext (?_ : ex x < _ ↔ ex x < _)
  rw [hω.lintegral_proc]

/-- The limit of the ratio at an odd distance from the levels. -/
lemma tendsto_ratio {t : ℤ} (ht : Odd t) (h0 : profile supV t ≠ 0) :
    Tendsto (fun n ↦ ratio law proc (level n + t)) atTop
      (𝓝 ((profile intV t).toReal / (profile supV t).toReal)) := by
  have hI := (ENNReal.tendsto_toReal (isPathFunctional_intV.profile_ne_top t)).comp
    (tendsto_intV t)
  have hS := (ENNReal.tendsto_toReal (isPathFunctional_supV.profile_ne_top t)).comp
    (tendsto_supV ht)
  refine (hI.div hS (ENNReal.toReal_ne_zero.2
    ⟨h0, isPathFunctional_supV.profile_ne_top t⟩)).congr fun n ↦ ?_
  have hb : (big n).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨(big_pos n).ne', big_ne_top n⟩
  rw [ratio_proc]
  simp only [Pi.div_apply, Function.comp_apply, ENNReal.toReal_div]
  exact div_div_div_cancel_right₀ hb _ _

/-- The two limits, with the constants of the written theorem. -/
theorem separated_limits_proc : ∃ a b : ℝ, a < 13 ∧ 131 < b ∧
    Tendsto (fun n : ℕ => ratio law proc (2 ^ (n^2) - 1)) atTop (𝓝 a) ∧
    Tendsto (fun n : ℕ => ratio law proc (2 ^ (n^2) + 1)) atTop (𝓝 b) := by
  have p1 : 0 < profile supV 1 := (tail_supV_pos 1).trans_le (tail_le_profile _ _)
  have l1 := tendsto_ratio (t := -1) (by decide)
    (by push_cast; exact (zero_lt_one.trans_le one_le_profile_supV).ne')
  have l2 := tendsto_ratio (t := 1) (by decide) (by push_cast; exact p1.ne')
  push_cast at l1 l2
  refine ⟨_, _, ?_, ?_, l1.congr fun n ↦ by rw [level, sub_eq_add_neg], l2⟩
  · have h1 : (profile intV (-1)).toReal ≤ 9 := by
      simpa using ENNReal.toReal_mono (by simp) profile_intV_le
    have h2 : 1 ≤ (profile supV (-1)).toReal := by
      simpa using ENNReal.toReal_mono (isPathFunctional_supV.profile_ne_top _) one_le_profile_supV
    rw [div_lt_iff₀ (by linarith)]; linarith
  · have h1 : 1 / 27 ≤ (profile intV 1).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (isPathFunctional_intV.profile_ne_top _)).1 le_profile_intV
    have h2 : (profile supV 1).toReal ≤ 20 * (1 / 2) ^ 20 := by
      have h := ENNReal.toReal_mono (by simp [small, ENNReal.mul_eq_top]) profile_supV_le
      rwa [ENNReal.toReal_mul, small, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofNat] at h
    have h3 : 0 < (profile supV 1).toReal :=
      ENNReal.toReal_pos p1.ne' (isPathFunctional_supV.profile_ne_top _)
    rw [lt_div_iff₀ h3]
    norm_num at h1 h2 ⊢; linarith

/-- The process drifts to `-∞`. -/
theorem drift_proc : ∀ᵐ ω ∂law, Tendsto (fun t => proc t ω) atTop atBot := by
  filter_upwards [ae_good, ae_tendsto_walk] with ω h1 h2 using h1.tendsto_proc h2

/-- The process exceeds every level with positive probability. -/
theorem exceeds_proc (x : ℝ) : 0 < law {ω | ∃ t : ℝ, 0 < t ∧ x < proc t ω} := by
  rw [law_exceeds]; exact tail_supV_pos x

lemma prob_pos (k : ℕ) : 0 < prob k := by
  cases k with
  | zero =>
    refine tsub_pos_of_lt (tsum_big_le.trans_lt ?_)
    rw [small, ENNReal.ofReal_lt_one]; norm_num
  | succ k => exact big_pos (k + 1)

/-- Each jump value is a value of `proc 1` with positive probability. -/
lemma law_proc_one_pos (k : ℕ) : 0 < law {ω | proc 1 ω = jump k} := by
  set T : ℕ → Set (ℝ × ℕ) := fun i ↦ if i = 0 then Iic 1 ×ˢ {k} else Ioi 1 ×ˢ univ
  have hT : ∀ i ∈ ({0, 1} : Finset ℕ), MeasurableSet (T i) := fun i _ ↦ by
    simp only [T]; split_ifs
    · exact measurableSet_Iic.prod (measurableSet_singleton k)
    · exact measurableSet_Ioi.prod .univ
  have h := Measure.infinitePi_pi (fun _ : ℕ ↦ markLaw) hT
  have h1 : 0 < expMeasure 1 (Ioi 1) := by
    rw [expMeasure_Ioi zero_le_one]; exact ex_pos _
  have h2 : 0 < expMeasure 1 (Iic 1) := by
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, expMeasure_Ioi zero_le_one,
      tsub_pos_iff_lt, ← ex_zero, ex_lt]
    norm_num
  have h3 : 0 < law ((({0, 1} : Finset ℕ) : Set ℕ).pi T) := by
    rw [law, h, Finset.prod_pair zero_ne_one]
    simp only [T, ite_true, one_ne_zero, ite_false, markLaw, Measure.prod_prod,
      labelLaw_singleton, measure_univ, mul_one]
    exact ENNReal.mul_pos (ENNReal.mul_pos h2.ne' (prob_pos k).ne').ne' h1.ne'
  refine h3.trans_le (measure_mono_ae ?_)
  filter_upwards [ae_good] with ω hω hmem
  have m0 := hmem 0 (by simp)
  have m1 := hmem 1 (by simp)
  simp only [T, ite_true, one_ne_zero, ite_false, mem_prod, mem_Iic, mem_singleton_iff, mem_Ioi,
    mem_univ, and_true] at m0 m1
  have hp : proc 1 ω = walk 1 ω := by
    refine hω.proc_eq ?_ ?_
    · rw [time_succ, time_zero, zero_add]; exact m0.1
    · rw [time_succ, time_succ, time_zero, zero_add]; linarith [hω.pos 0]
  change proc 1 ω = jump k
  rw [hp, walk_succ, walk_zero, zero_add, m0.2]

/-- The value at time one is not almost surely in a lattice. -/
theorem nonarithmetic_proc (h : ℝ) : ¬ ∀ᵐ ω ∂law, ∃ m : ℤ, proc 1 ω = m * h := by
  intro hae
  have key : ∀ k, ∃ m : ℤ, jump k = m * h := fun k ↦ by
    by_contra hk
    refine (law_proc_one_pos k).ne' (measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae))
    change ¬ ∃ m : ℤ, proc 1 ω = m * h
    rwa [show proc 1 ω = jump k from hω]
  obtain ⟨a, ha⟩ := key 0
  obtain ⟨b, hb⟩ := key 1
  simp only [jump, level, drop] at ha hb
  norm_num at hb
  have hb0 : (b : ℝ) ≠ 0 := by rintro h0; rw [h0] at hb; norm_num at hb
  have e : ((b * 32 : ℤ) : ℝ) * √2 = ((-(2 * a) : ℤ) : ℝ) := by
    push_cast
    linear_combination (-(b : ℝ)) * ha + (a : ℝ) * hb
  have hb1 : b * 32 ≠ 0 := by
    have : b ≠ 0 := by exact_mod_cast hb0
    omega
  exact (irrational_sqrt_two.intCast_mul hb1).ne_int _ e

/-- **Failure of Rivero's tail-equivalence conjecture.** There is a real Lévy process, drifting to
`-∞` and exceeding every level with positive probability, whose tail ratio has a limit below `13`
along `2 ^ (n ^ 2) - 1` and a limit above `131` along `2 ^ (n ^ 2) + 1`. -/
theorem separated_limits :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure μ ∧ levy μ X ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t => X t ω) atTop atBot) ∧
      (∀ x : ℝ, 0 < μ {ω | ∃ t : ℝ, 0 < t ∧ x < X t ω}) ∧
      ∃ a b : ℝ, a < 13 ∧ 131 < b ∧
        Tendsto (fun n : ℕ => ratio μ X (2 ^ (n^2) - 1)) atTop (𝓝 a) ∧
        Tendsto (fun n : ℕ => ratio μ X (2 ^ (n^2) + 1)) atTop (𝓝 b) :=
  ⟨Sample, inferInstance, law, proc, inferInstance, levy_proc, drift_proc, exceeds_proc,
    separated_limits_proc⟩

/-- The same statement for a process whose value at time one is not almost surely in a lattice. -/
theorem separated_limits_nonarithmetic :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure μ ∧ levy μ X ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t => X t ω) atTop atBot) ∧
      (∀ x : ℝ, 0 < μ {ω | ∃ t : ℝ, 0 < t ∧ x < X t ω}) ∧
      (∀ h : ℝ, ¬ ∀ᵐ ω ∂μ, ∃ m : ℤ, X 1 ω = m * h) ∧
      ∃ a b : ℝ, a < 13 ∧ 131 < b ∧
        Tendsto (fun n : ℕ => ratio μ X (2 ^ (n^2) - 1)) atTop (𝓝 a) ∧
        Tendsto (fun n : ℕ => ratio μ X (2 ^ (n^2) + 1)) atTop (𝓝 b) :=
  ⟨Sample, inferInstance, law, proc, inferInstance, levy_proc, drift_proc, exceeds_proc,
    nonarithmetic_proc, separated_limits_proc⟩

/-- There is a real Lévy process, drifting to `-∞`, exceeding every level with positive probability
and not arithmetic at time one, for which the tail ratio `R(x)` has no finite limit as `x → ∞`. In
particular it does not converge to a positive constant. -/
theorem ratio_not_convergent :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure μ ∧ levy μ X ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t => X t ω) atTop atBot) ∧
      (∀ x : ℝ, 0 < μ {ω | ∃ t : ℝ, 0 < t ∧ x < X t ω}) ∧
      (∀ h : ℝ, ¬ ∀ᵐ ω ∂μ, ∃ m : ℤ, X 1 ω = m * h) ∧
      ∀ c : ℝ, ¬ Tendsto (ratio μ X) atTop (𝓝 c) := by
  obtain ⟨Ω, _, μ, X, h1, h2, h3, h4, h5, a, b, ha, hb, la, lb⟩ := separated_limits_nonarithmetic
  refine ⟨Ω, _, μ, X, h1, h2, h3, h4, h5, fun c hc ↦ ?_⟩
  have hl : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n ^ 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_pow_atTop two_ne_zero)
  have e1 := tendsto_nhds_unique la (hc.comp (tendsto_atTop_add_const_right _ (-1) hl))
  have e2 := tendsto_nhds_unique lb (hc.comp (tendsto_atTop_add_const_right _ 1 hl))
  linarith

end

end RiveroTailOscillation
