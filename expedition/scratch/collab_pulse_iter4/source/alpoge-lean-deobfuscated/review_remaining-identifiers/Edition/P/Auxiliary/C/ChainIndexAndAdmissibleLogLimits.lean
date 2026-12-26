/- Reading edition
Proves limit comparison lemmas for sequences divided by J along the ultrafilter, an
arbitrarily small error elimination lemma, and that the chain index z minus α(log u + 5
log J) yields forward chains.
-/

module

public import P.Auxiliary.T.TopWeightsAndBusemannConditions
import P.Auxiliary.C.CongruenceLevelBound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels.ExpBounds
open GrowthScale
variable {R : GrowthScale}

theorem le_of_forall_small_nnreal_error {x y : ℝ} (K : ℝ)
    (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  refine ge_of_tendsto (f := fun ε : ℝ≥0 => y + ε * K) (x := 𝓝[>] 0) ?_ ?_
  · simpa using (tendsto_const_nhds.add ((NNReal.continuous_coe.tendsto 0).mul_const K)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using h ε hε.1 hε.2

theorem eventually_le_of_div_J_limits {f g : ℕ → ℝ} {s t : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [tendsto_scale_atTop.eventually_gt_atTop 0,
    (hg.sub hf).eventually (lt_mem_nhds (sub_pos.2 h))] with i hIndexJ hi
  rw [← sub_div] at hi
  linarith [(div_pos_iff_of_pos_right hIndexJ).1 hi]

theorem admissible_of_div_J_limit {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.AdmissibleLogWidth f := by
  have hm : Tendsto (fun i => R.logSquaredScale i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto tendsto_scale_atTop).tendsto_div_nhds_zero
  exact (admissible_of_tendsto_div_scale (eventually_le_of_div_J_limits hm hf h0) h2 hf).1

theorem small_below_exp_div_J {Y : IntegerProcess} (hY : R.Small2 Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.ImportedBelow Y fun i => Real.exp (f i) / R.J i := by
  refine (hY (s / 2) (by positivity)).mono' (Eventually.of_forall fun i => measureReal_nonneg) ?_
  filter_upwards [eventually_le_of_div_J_limits (ScaleAsymptotics.tendsto_linear_log_div_J (s / 2) 1) hf (by linarith),
    tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hIndexJ
  have hle : Real.exp (s / 2 * R.J i) ≤ Real.exp (f i) / R.J i := calc
    _ = Real.exp (s / 2 * R.J i + Real.log (R.J i)) / R.J i := by
      rw [Real.exp_add, Real.exp_log hIndexJ, mul_div_cancel_right₀ _ hIndexJ.ne']
    _ ≤ _ := by gcongr; linarith
  exact measureReal_mono fun ω hω => lt_of_le_of_lt hle hω

theorem boxLaw_add_small {Z Y : IntegerProcess} {z} (hDataZ : R.BoxLaw Z z) (hz : 0 < R.budget z)
    (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i))))
    (hb : R.Small2 Y) : R.BoxLaw (Z + Y) z := by
  have hs : R.AdmissibleLogWidth z := hDataZ.2.1 ()
  have hn : R.ApproxIndependent Z fun _ : Unit => Y := by
    refine hi.mono (fun i => total_variation_nonneg _ _) fun i => ?_
    have mZ := measurable_of_local (hDataZ.1 () i)
    have hYAux := measurable_of_local (hY i)
    have hMeasConstFun : Measurable fun y : ℤ => fun _ : Unit => y := by fun_prop
    have := MeasurableSingletonClass.toDiscreteMeasurableSpace (α := ℤ × ℤ)
    have := MeasurableSingletonClass.toDiscreteMeasurableSpace (α := ℤ × (Unit → ℤ))
    convert total_variation_map_le _ _ (Prod.map id fun y : ℤ => fun _ : Unit => y) using 2
    · rw [Measure.map_map (measurable_id.prodMap hMeasConstFun) (mZ.prodMk hYAux)]; rfl
    · rw [← Measure.map_prod_map _ _ measurable_id hMeasConstFun, Measure.map_id, Measure.map_map hMeasConstFun hYAux]; rfl
    all_goals infer_instance
  exact (box_indep_add_small_shift hDataZ (fun _ => hY) hn (fun _ v => v ())
    ⟨1, by simpa using small_below_exp_div_J hb hs.tendsto_pairing hz⟩).1

theorem exists_inf_depth_eq {s : ℝ} (hs : 0 < s) : ∃ u, (Place2.inf u).withinBounds R ∧ (Place2.inf u).depth R = s := by
  set u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ 1 < (u i : ℝ) ∧ s * R.J i ≤ Real.log (u i) ∧
      Real.log (u i) ≤ s * R.J i + Real.log 2 := by
    filter_upwards [tendsto_scale_atTop.eventually_ge_atTop 1] with i hi
    have h1 : 1 < Real.exp (s * R.J i) := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
    have hu : Real.exp (s * R.J i) ≤ u i := Nat.le_ceil _
    have hu' : (u i : ℝ) ≤ 2 * Real.exp (s * R.J i) := by
      linarith [Nat.ceil_lt_add_one (Real.exp_pos (s * R.J i)).le]
    refine ⟨hi, by linarith, (Real.le_log_iff_exp_le (by linarith)).2 hu, ?_⟩
    calc Real.log (u i) ≤ Real.log (2 * Real.exp (s * R.J i)) := Real.log_le_log (by linarith) hu'
      _ = _ := by rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
  have hTendstoAdd := (tendsto_const_nhds (x := s)).add
    ((tendsto_const_nhds (x := Real.log 2)).div_atTop (tendsto_scale_atTop (R := R)))
  rw [add_zero] at hTendstoAdd
  have ht : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTendstoAdd ?_ ?_ <;>
      filter_upwards [hb] with i ⟨hIndexJ, _, h2, h3⟩
    · exact (le_div_iff₀ (by linarith)).2 h2
    · rw [div_le_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]; linarith
  have hd : (Place2.inf u).depth R = s := GrowthScale.ultralimit_eq_of_tendsto ht
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => (by rw [hd]; exact hs)⟩, hd⟩ <;>
    filter_upwards [hb] with i ⟨hIndexJ, h1, _, h3⟩
  · exact_mod_cast h1
  · simp only [constantLift, Int.cast_natCast, Nat.abs_cast]
    change (u i : ℝ) ≤ _
    rw [← Real.exp_log (by linarith : (0 : ℝ) < u i)]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9])

noncomputable def chainIndex (R : GrowthScale) (𝔭 : Place2) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : Place2} {z : ℕ → ℝ}

theorem chainIndex_zero : chainIndex R 𝔭 z 0 = z := by
  funext i; simp [chainIndex]

private theorem tendsto_log_add_mul_log_div_scale (hWithinBounds3 : 𝔭.withinBounds R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ)
    (𝓝 (𝔭.depth R)) := by
  have := hWithinBounds3.2.1.tendsto_log_div.1.add ((ScaleAsymptotics.tendsto_log_J_div_J2 (R := R)).const_mul k)
  rw [mul_zero, add_zero] at this
  exact this.congr fun i => by ring

theorem tendsto_scale_shift_div_J (hWithinBounds3 : 𝔭.withinBounds R) (hz : R.AdmissibleLogWidth z) (α : ℕ) :
    Tendsto (fun i => chainIndex R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.budget z - α * 𝔭.depth R)) :=
  (hz.tendsto_pairing.sub ((tendsto_log_add_mul_log_div_scale hWithinBounds3 5).const_mul (α : ℝ))).congr fun i => by simp only [chainIndex]; ring

variable {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)

theorem chain_property_of_depth_lt (hn : 0 < R.n) (hWithinBounds3 : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) (hz : R.AdmissibleLogWidth z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.budget z) : W.toHeightModel.ForwardChain 𝔭 Set.univ ρ (chainIndex R 𝔭 z) := by
  have hle : ∀ α ≤ ρ, (α : ℝ) * 𝔭.depth R ≤ ρ * 𝔭.depth R := fun α hα => by gcongr
  have hsize : ∀ α ≤ ρ, R.AdmissibleLogWidth (chainIndex R 𝔭 z α) := fun α hα =>
    admissible_of_div_J_limit (tendsto_scale_shift_div_J hWithinBounds3 hz α) (by linarith [hle α hα])
      (by linarith [hz.budget_mem_Ico.2, mul_nonneg (Nat.cast_nonneg α) hd.le])
  have hShiftAddLog : ∀ α i, chainIndex R 𝔭 z α i =
      chainIndex R 𝔭 z (α + 1) i + (Real.log (𝔭.u i) + 5 * Real.log (R.J i)) :=
    fun α i => by simp only [chainIndex]; push_cast; ring
  refine ⟨fun α hα => ⟨trivial, hsize α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.forwardStep_of_withinBounds hn hWithinBounds3 hd (hsize α hα.le) (hsize _ hα) ?_
      (Eventually.of_forall fun i => le_of_eq (by rw [hShiftAddLog α i, add_assoc]))
    refine (eventually_le_of_div_J_limits (tendsto_log_add_mul_log_div_scale hWithinBounds3 1) (tendsto_scale_shift_div_J hWithinBounds3 hz (α + 1)) ?_).mono
      fun i h => by linarith
    have := hle (α + 1) hα
    push_cast at this ⊢; linarith
  · filter_upwards [ScaleAsymptotics.eventually_le_modulus hWithinBounds3, tendsto_scale_atTop.eventually_ge_atTop 1, hWithinBounds3.1]
      with i hm hIndexJ hu
    have hu0 : (0 : ℝ) < 𝔭.u i := by exact_mod_cast (by omega : 0 < 𝔭.u i)
    have h5 : Real.exp (5 * Real.log (R.J i)) = R.J i ^ 5 := by
      rw [show (5 : ℝ) * _ = ((5 : ℕ) : ℝ) * Real.log (R.J i) by norm_num, ← Real.log_pow,
        Real.exp_log (by positivity)]
    rw [hShiftAddLog α, Real.exp_add, Real.exp_add, Real.exp_log hu0, h5]
    have hm' : R.J i * 𝔭.convolveMatrix i ≤ R.J i ^ 5 * 𝔭.u i := calc
      R.J i * 𝔭.convolveMatrix i ≤ R.J i * 𝔭.u i := mul_le_mul_of_nonneg_left hm (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ hIndexJ (by norm_num)) hu0.le
    calc _ ≤ R.J i ^ 5 * 𝔭.u i * Real.exp (chainIndex R 𝔭 z (α + 1) i) :=
          mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le
      _ = _ := by ring

end AuxiliaryTheory.GrowthScaleModels.ExpBounds
