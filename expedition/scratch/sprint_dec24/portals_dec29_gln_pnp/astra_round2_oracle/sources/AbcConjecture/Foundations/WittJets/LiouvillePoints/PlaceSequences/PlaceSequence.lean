module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.OrderClasses
import AbcConjecture.Foundations.Heights.TripleIsometry.Places

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.TwistBlocks
open Regime
variable {R : Regime}

theorem le_of_forall_add_mul {x y : ℝ} (K : ℝ) (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ≥0 => y + ε * K) (𝓝[>] 0) (𝓝 y) :=
    ((by fun_prop : Continuous fun ε : ℝ≥0 => y + ε * K).tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with ε pos le
  exact h ε pos le

theorem le_of_rate {f g : ℕ → ℝ} {s t : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [hf.eventually_lt hg h, ShearDivision.eventually_J_pos] with i hi hJ
  exact ((div_lt_div_iff_of_pos_right hJ).1 hi).le

theorem isSize_of_rate {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.IsSize f :=
  (isSize_of_tendsto (le_of_rate ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_J)
    hf h0) h2 hf).1

theorem below_of_small {Y : IntVariableSeq} (hY : R.Small Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.Below Y fun i => Real.exp (f i) / R.J i := by
  refine IsNegligible₂.mono' (hY (s / 2) (half_pos h0)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [le_of_rate (TripleIsometry.tendsto_rate (s / 2) 1) hf (half_lt_self h0), ShearDivision.eventually_J_pos] with i hi hJ
  refine measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  rw [le_div_iff₀ hJ, ← Real.exp_log hJ, ← Real.exp_add, Real.exp_log hJ]
  exact Real.exp_le_exp.2 (by linarith)

theorem hasSize_add_small {Z Y : IntVariableSeq} {z} (hZ : R.HasSize Z z) (hz : 0 < R.sz z) (hY : ∀ i, Loc (Y i))
    (hi : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z i ω, Y i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map (Y i))))
    (hb : R.Small Y) : R.HasSize (Z + Y) z := by
  have ind : R.NearlyIndependent Z fun _ : Unit => Y := by
    refine hi.mono (fun _ => totalVariation_nonneg _ _) fun i => ?_
    have := totalVariation_map_le (UniformNameMeasure.map fun ω => (Z i ω, Y i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map (Y i)))
      (Prod.map id fun y (_ : Unit) => y)
    rwa [Measure.map_map Measurable.of_discrete ((loc_measurable (hZ.1 () i)).prodMk (loc_measurable (hY i))),
      ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
      Measure.map_map Measurable.of_discrete (loc_measurable (hY i))] at this
  refine (hasSize_nearlyIndependent_add_small hZ (fun _ => hY) ind (fun _ y => y ()) ⟨1, ?_⟩).1
  simpa only [one_mul] using below_of_small hb (hZ.2.1 ()).tendsto hz

theorem exists_inf {s : ℝ} (hs : 0 < s) : ∃ u, (LimitPlaceIndex.inf u).IsAdmissiblePlace R ∧ (LimitPlaceIndex.inf u).depth R = s := by
  let u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have low : ∀ i, Real.exp (s * R.J i) ≤ u i := fun i => Nat.le_ceil _
  have up : ∀ᶠ i in (R.U : Filter ℕ), (u i : ℝ) ≤ Real.exp (s * R.J i + 1 * Real.log (R.J i)) := by
    filter_upwards [tendsto_J.eventually_ge_atTop 2] with i hJ
    have one : 1 ≤ Real.exp (s * R.J i) := Real.one_le_exp (by positivity)
    have ceil : (u i : ℝ) < Real.exp (s * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    rw [one_mul, Real.exp_add, Real.exp_log (by positivity)]
    nlinarith
  have depth : (LimitPlaceIndex.inf u).depth R = s := by
    refine Regime.lim_eq
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (TripleIsometry.tendsto_rate s 0) (TripleIsometry.tendsto_rate s 1) ?_ ?_)
    · filter_upwards [ShearDivision.eventually_J_pos] with i hJ
      refine div_le_div_of_nonneg_right ?_ hJ.le
      rw [zero_mul, add_zero]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (low i))).2 (low i)
    · filter_upwards [up, ShearDivision.eventually_J_pos] with i hi hJ
      exact div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le (low i))).2 hi) hJ.le
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => depth ▸ hs⟩, depth⟩
  · filter_upwards [ShearDivision.eventually_J_pos] with i hJ
    exact Nat.lt_ceil.2 (by simpa using mul_pos hs hJ)
  · filter_upwards [up, ShearDivision.eventually_J_pos] with i hi hJ
    rw [Int.cast_natCast, Nat.abs_cast]
    refine hi.trans (Real.exp_le_exp.2 ?_)
    linarith [Real.log_le_self hJ.le]

noncomputable def rung (R : Regime) (𝔭 : LimitPlaceIndex) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : LimitPlaceIndex} {z : ℕ → ℝ}

theorem rung_zero_eq : rung R 𝔭 z 0 = z := by
  funext i
  simp [rung]

private theorem tendsto_step (h𝔭 : 𝔭.IsAdmissiblePlace R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := by
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero, LimitPlaceIndex.depth] using
    h𝔭.2.1.tendsto_log.1.add (TripleIsometry.tendsto_log_div.const_mul k)

theorem tendsto_loweredSize_div (h𝔭 : 𝔭.IsAdmissiblePlace R) (hz : R.IsSize z) (α : ℕ) :
    Tendsto (fun i => rung R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.sz z - α * 𝔭.depth R)) := by
  simpa only [rung, sub_div, mul_div_assoc] using hz.tendsto.sub ((tendsto_step h𝔭 5).const_mul (α : ℝ))

variable {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c)

theorem ladder (hn : 0 < R.n) (h𝔭 : 𝔭.IsAdmissiblePlace R) (hd : 0 < 𝔭.depth R) (hz : R.IsSize z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.sz z) : W.toLimData.Ladder 𝔭 Set.univ ρ (rung R 𝔭 z) := by
  have above : ∀ α ≤ ρ, 𝔭.depth R < R.sz z - α * 𝔭.depth R := fun α hα => by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hα) hd.le
    linarith
  have size : ∀ α ≤ ρ, R.IsSize (rung R 𝔭 z α) := fun α hα =>
    isSize_of_rate (tendsto_loweredSize_div h𝔭 hz α) (hd.trans (above α hα))
      ((sub_le_self _ (by positivity)).trans_lt hz.sz_nonneg.2)
  refine ⟨fun α hα => ⟨trivial, size α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.step_of_sizes hn h𝔭 hd (size α hα.le) (size _ hα) ?_ (Eventually.of_forall fun i => le_of_eq ?_)
    · simpa only [one_mul] using le_of_rate (tendsto_step h𝔭 1) (tendsto_loweredSize_div h𝔭 hz _) (above (α + 1) hα)
    · simp only [rung]
      push_cast
      ring
  · filter_upwards [TripleIsometry.mult_le h𝔭, h𝔭.1, tendsto_J.eventually_ge_atTop 1] with i hm hu hJ
    have e : rung R 𝔭 z α i = Real.log (R.J i ^ 5 * 𝔭.u i) + rung R 𝔭 z (α + 1) i := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      simp only [rung]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_log (by positivity)]
    calc R.J i * 𝔭.mult i * _ ≤ R.J i * 𝔭.u i * _ := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_self_pow₀ hJ (by norm_num)

end AbcFoundations.Heights.TwistBlocks
