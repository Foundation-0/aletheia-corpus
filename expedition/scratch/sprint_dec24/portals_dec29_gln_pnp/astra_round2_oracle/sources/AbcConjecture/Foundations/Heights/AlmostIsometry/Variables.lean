module

public import AbcConjecture.Foundations.Heights.LimitSpace.FlatCones

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.AlmostIsometry
open Regime

variable {R : Regime} {τ : Type} [Fintype τ]

theorem below_smul {Y : IntVariableSeq} {N N' : ℕ → ℝ} (h : R.Below Y N) {u : IntegerSeq}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.Below (u • Y) N' := by
  refine IsNegligible₂.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω hω => ?_
  by_contra hle
  have hY : |(Y i ω : ℝ)| ≤ N i := not_lt.1 hle
  have hlt : N' i < |((u i * Y i ω : ℤ) : ℝ)| := hω
  rw [Int.cast_mul, abs_mul] at hlt
  exact absurd ((mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans hi) (not_le.2 hlt)

theorem negligible_pair_of_family {Z : IntVariableSeq} {V : τ → IntVariableSeq} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i)) (h : R.NearlyIndependent Z V)
    (β : τ) : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z i ω, V β i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map (V β i))) := by
  refine IsNegligible₂.mono h (fun _ => totalVariation_nonneg _ _) fun i => ?_
  have := totalVariation_map_le (UniformNameMeasure.map fun ω => (Z i ω, fun α => V α i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map fun ω α => V α i ω))
    (Prod.map id fun x => x β)
  rwa [Measure.map_map Measurable.of_discrete ((loc_measurable (l i)).prodMk (tuple_measurable (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (tuple_measurable (l' · i))] at this

theorem add_smul_member {Z : IntVariableSeq} {z} {V : τ → IntVariableSeq} (h : R.HasSize Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.NearlyIndependent Z V) (u : IntegerSeq) (β : τ) (hb : R.Below (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.HasSize (Z + u • V β) z ∧ R.NearlyIndependent (Z + u • V β) V :=
  hasSize_nearlyIndependent_add_small h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem hasSize_of_almostEq {Z Z' : IntVariableSeq} {z} (h : R.HasSize Z z) (l : ∀ i, Loc (Z' i)) (e : R.AlmostEqual Z Z') :
    R.HasSize Z' z :=
  Config.of_sameLaw h (fun _ => l) (sameLaw_of_forall_aeq h.1 (fun _ => l) fun _ => e)

theorem almostEq_add_left (V : IntVariableSeq) {Z Z' : IntVariableSeq} (e : R.AlmostEqual Z Z') : R.AlmostEqual (V + Z) (V + Z') :=
  IsNegligible₂.mono e (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (V i ω + ·) hc)

theorem config_swap {X Y : IntVariableSeq} {x y} (h : R.Config ![X, Y] ![x, y]) : R.Config ![Y, X] ![y, x] := by
  have := h.comp ⟨![1, 0], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem config_member {Z : IntVariableSeq} {z} {V : τ → IntVariableSeq} (h : R.HasSize Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.NearlyIndependent Z V) (β : τ) {v} (hv : R.HasSize (V β) v) : R.Config ![Z, V β] ![z, v] :=
  ShearDivision.config_pair h hv (hi.comp (h.1 ()) l fun _ _ x => x β)

theorem pow_mul_exp_le {u : IntegerSeq} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    filter_upwards [ih fun α hα => h α (by omega), h r r.lt_succ_self, tendsto_J.eventually_ge_atTop 1]
      with i h₁ h₂ hJ
    have h0 : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
    have h₃ : u i * Real.exp (z (r + 1) i) ≤ Real.exp (z r i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hJ
    rw [Pi.pow_apply, Int.cast_pow, abs_of_nonneg (by positivity)] at h₁ ⊢
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

theorem mult_nonneg (𝔭 : LimitPlaceIndex) (i : ℕ) : 0 ≤ 𝔭.mult i := by
  cases 𝔭 <;> simp [LimitPlaceIndex.mult]

noncomputable abbrev rung (R : Regime) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem one_le_P₀ {i : ℕ} (hJ : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i := (one_le_pow₀ hJ).trans (Nat.le_ceil _)

theorem one_le_step {i : ℕ} (hJ : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i :=
  one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_P₀ hJ)

theorem exp_towerStep {i : ℕ} (hJ : 1 ≤ R.J i) : Real.exp (rung R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (zero_lt_one.trans_le (one_le_step hJ))

theorem tendsto_towerStepHeight_div : Tendsto (fun i => rung R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have hlog : Tendsto (fun i => 14 * (Real.log (R.J i) / R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_J (R := R))).const_mul 14
  refine squeeze_zero' ?_ ?_ hlog
  · filter_upwards [tendsto_J.eventually_ge_atTop 1] with i hJ
    exact div_nonneg (Real.log_nonneg (one_le_step hJ)) (zero_le_one.trans hJ)
  · filter_upwards [tendsto_J.eventually_ge_atTop 2] with i hJ
    have hJ1 : 1 ≤ R.J i := one_le_two.trans hJ
    have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans (one_le_pow₀ (n := 10) hJ1))
      have h1 := one_le_pow₀ (n := 10) hJ1
      rw [P₀]
      linarith
    have hle : 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i ^ 14 :=
      calc 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i * R.J i ^ 2 * (R.J i * R.J i ^ 10) := by
            gcongr
            exact hP.trans (by gcongr)
        _ = R.J i ^ 14 := by ring
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans hJ1)
    refine (Real.log_le_log (zero_lt_one.trans_le (one_le_step hJ1)) hle).trans_eq ?_
    rw [Real.log_pow]
    norm_num

theorem isSize_add_mul_towerStep {z : ℕ → ℝ} (h : R.IsSize z) (k : ℕ) : R.IsSize fun i => z i + k * rung R i := by
  refine (isSize_of_tendsto ?_ h.sz_nonneg.2 ?_).1
  · filter_upwards [h.1, tendsto_J.eventually_ge_atTop 1] with i hi hJ
    exact hi.trans (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (Real.log_nonneg (one_le_step hJ))))
  · simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using h.tendsto.add (tendsto_towerStepHeight_div.const_mul (k : ℝ))

variable {P : ℕ → ℕ}

theorem admissible_of_mem_window (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) : (LimitPlaceIndex.fin P).IsAdmissiblePlace R := by
  refine ⟨?_, ⟨11, ?_⟩, fun u hu => by cases hu⟩
  · filter_upwards [hP, tendsto_J.eventually_ge_atTop 1] with i hi hJ using (R.prime_and_bounds_of_mem_window hi hJ).1.two_le
  · filter_upwards [hP, tendsto_J.eventually_ge_atTop 2] with i hi hJ
    have hexp : R.J i ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
    calc |((cst (LimitPlaceIndex.fin P).u i : ℤ) : ℝ)| = P i := by simp [LimitPlaceIndex.u]
      _ ≤ 2 * R.J i ^ 10 := (R.prime_and_bounds_of_mem_window hi (one_le_two.trans hJ)).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by gcongr; exact hJ.trans hexp
      _ = Real.exp (11 * R.J i) := by rw [← pow_succ', ← Real.exp_nat_mul]; norm_num

theorem mul_pow_le_exp (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) {z : ℕ → ℝ} (hz : R.IsSize z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, tendsto_J.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_J).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)] with i hi hz hJ hlog
  obtain ⟨hprime, -, hup, -⟩ := R.prime_and_bounds_of_mem_window hi (one_le_two.trans hJ)
  have hpos : 0 < R.J i := two_pos.trans_le hJ
  refine ⟨Nat.one_le_pow _ _ hprime.pos, ?_⟩
  calc R.J i * (P i ^ r : ℕ) = R.J i * (P i : ℝ) ^ r := by rw [Nat.cast_pow]
    _ ≤ R.J i * (R.J i * R.J i ^ 10) ^ r := by gcongr; exact hup.trans (by gcongr)
    _ = R.J i ^ (11 * r + 1) := by ring
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by rw [Real.exp_nat_mul, Real.exp_log hpos]
    _ ≤ Real.exp (Real.log (R.J i) ^ 2) := by
      rw [sq]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlog (Real.log_nonneg (one_le_two.trans hJ)))
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hz

def quot (Q : ℕ → ℕ) (X X₂ : IntVariableSeq) : IntVariableSeq := fun i ω => (X₂ i ω - X i ω) / Q i

theorem loc_quot (Q : ℕ → ℕ) {X X₂ : IntVariableSeq} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (quot Q X X₂ i) :=
  ((l i).pair (l₂ i)).comp fun c => (c.2 - c.1) / (Q i : ℤ)

theorem almostEq_add_smul_quot {Q : ℕ → ℕ} {X X₂ : IntVariableSeq} (h : R.Congr Q X X₂) : R.AlmostEqual X₂ (X + cst Q • quot Q X X₂) := by
  refine IsNegligible₂.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω hc => hω ?_
  change X₂ i ω = X i ω + Q i * ((X₂ i ω - X i ω) / Q i)
  rw [Int.mul_ediv_cancel' hc.dvd, add_sub_cancel]

theorem below_quot (Q : ℕ → ℕ) {X X₂ : IntVariableSeq} {z} (h : R.HasSize X z) (h₂ : R.HasSize X₂ z) {N : ℕ → ℝ}
    (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) : R.Below (quot Q X X₂) N := by
  refine IsNegligible₂.mono' (IsNegligible₂.add h.below h₂.below) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => ?_)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
  have hq : |(quot Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ) - X i ω| := by
    exact_mod_cast Int.abs_ediv_le_abs (X₂ i ω - X i ω) (Q i)
  have hlt : N i < |(quot Q X X₂ i ω : ℝ)| := hω
  linarith [abs_sub (X₂ i ω : ℝ) (X i ω), hc.1, hc.2]

end AbcFoundations.Heights.AlmostIsometry
