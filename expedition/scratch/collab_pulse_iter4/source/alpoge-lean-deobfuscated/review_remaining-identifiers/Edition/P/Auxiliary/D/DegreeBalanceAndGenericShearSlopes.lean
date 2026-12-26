/- Reading edition
Uses exponential degree balance and interlacing weights to derive generic finite-place
Busemann slope bounds for a coordinate modified by a multiple of another.
-/

module

public import P.Auxiliary.P.PrimeWeightedPairingLowerBounds

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels
namespace ScaledLimitSetup
variable {R : GrowthScale} {S : AdmissibleModelData R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {P : ℕ → ℕ}

def DegreeBalance (R : GrowthScale) (w w' : ℕ → ℝ) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)

theorem DegreeBalance.width_params_exist {w w' : ℕ → ℝ} (h : DegreeBalance R w w') {u : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), u i ≤ 2 * R.P₀ i) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  filter_upwards [h, hu, GrowthScale.tendsto_scale_atTop.eventually_ge_atTop 1] with i hi hu hIndexJ
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi
  calc R.J i * u i ≤ R.J i * (2 * R.P₀ i) := by gcongr
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by gcongr; exact le_self_pow₀ hIndexJ two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

theorem DegreeBalance.eventually_add_log_J_le {w w' : ℕ → ℝ} (h : DegreeBalance R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  have hIndexJ := GrowthScale.tendsto_scale_atTop (R := R).eventually_ge_atTop 1
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ 2 * R.P₀ i := hIndexJ.mono fun i hi => by
    have ceil : R.J i ^ 10 ≤ R.P₀ i := Nat.le_ceil _
    linarith [one_le_pow₀ (n := 10) hi]
  filter_upwards [h.width_params_exist one, hIndexJ] with i hi hIndexJ
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith), mul_comm, ← mul_one (R.J i)]

omit [DecidableEq σ] in
theorem DegreeBalance.coordinate2 (h : DegreeBalance R (z α) (z γ)) (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.primeWindow i) : R.BoxLaw (Z α + asIntegerSequence P • Z γ) (z α) := by
  refine hDataZ.level_add_smul hNonzero (h.width_params_exist ?_)
  filter_upwards [hP, GrowthScale.tendsto_scale_atTop.eventually_ge_atTop 1] with i hi hIndexJ
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (R.prime_and_bounds_of_mem_primeWindow hi hIndexJ).2.2.2

def truncationError (S : AdmissibleModelData R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.truncate2 a z₀) + √(2 * m / k)

theorem tendsto_truncation_error_zero (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => truncationError S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have tail := (tendsto_const_nhds (x := z₀)).dist ((S.tendsto_truncate2 z₀).comp tendsto_natCast_atTop_atTop)
  have root := (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).sqrt
  simpa only [truncationError, Function.comp, dist_self, Real.sqrt_zero, add_zero] using tail.add root

theorem generic_shear_slope_lower_bound (hn : 0 < R.n) (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ) (hDegreeBalance : DegreeBalance R (z α) (z γ))
    (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.ForGenericSequence fun P =>
    norm2 (S.K Z w) ^ 2 - 6 * truncationError S (S.K Z w) (weightedLevelMass R.n S.κ (fun j => w (α, j)) - weightedLevelMass R.n S.κ fun j => w (γ, j)) k a *
      norm2 (S.K Z w) ≤
    S.heightModel.busemannSlope (.fin P) (S.K (Function.update Z α (Z α + asIntegerSequence P • Z γ)) w) (S.heightModel.ν (.fin P) (S.K Z w)) := by
  let N : Fin k → ℤ := fun v => -((v : ℕ) + 1)
  have neg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have inj : Function.Injective N := fun v v' e => Fin.ext (by simp only [N] at e; omega)
  have pos : 0 < k := by omega
  obtain ⟨F⟩ := S.exists_shearSupportWitness hDataZ hNonzero hDegreeBalance.eventually_add_log_J_le w inj a
  obtain ⟨x₀, y₀, hy₀, e₀, -, upper, hBase⟩ := S.coprime_combination_bound hn F hDataZ hNonzero pos inj hw 0 1 (GrowthScale.exponential_bound_const 0)
    (GrowthScale.exponential_bound_const 1) (.of_forall fun _ => ⟨one_ne_zero, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    ⟨_, by simpa using hDataZ.coordinate2 α⟩
  rw [one_smul, zero_smul, add_zero, Function.update_eq_self] at hBase
  refine ((pairing_lower_bound_limit F hk neg hy₀ (e₀.mono fun _ => And.left)).and2 GrowthScale.eventually_mem_prime_range).mono
    fun P ⟨hPFirst, joinShiftedUnit⟩ => ?_
  have hP := GrowthScale.withinBounds_of_mem_prime_range joinShiftedUnit
  have size := hDegreeBalance.coordinate2 hDataZ hNonzero joinShiftedUnit
  obtain ⟨x, y, hy, e, -, -, hBoundOne⟩ := S.coprime_combination_bound hn F hDataZ hNonzero pos inj hw (asIntegerSequence P) 1 hP.2.1 (GrowthScale.exponential_bound_const 1)
    (.of_forall fun i => ⟨one_ne_zero, isCoprime_one_right, fun v =>
      ((mul_one (N v)).trans_lt ((neg v).trans_le (Int.natCast_nonneg (P i)))).ne'⟩) ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at hBoundOne
  have weightedColumnBlocks := HeightModel.BoxLawsWithUniformResidues.of_joint_box_law hDataZ
  have hk' : (0 : ℝ) < k := by exact_mod_cast pos
  refine S.heightModel.pairing_lower_bound_perturb hP (S.heightModel.norm_combination_eq weightedColumnBlocks (weightedColumnBlocks.update_add_smul hNonzero ⟨_, size⟩) w) ?_ hBase hBoundOne
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.norm_truncate_le a _) ?_
  · rw [GramCone.normOf_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    exact upper
  · rw [S.heightModel.busemann_smul _ _ _ _ hP, GramCone.normOf_smul, NNReal.coe_inv, NNReal.coe_natCast]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (hPFirst x y hy (e.mono fun _ => And.left)) (inv_pos.2 hk').le)
    ring

theorem generic_finite_shear_of_balance (hn : 0 < R.n) (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ) (hDegreeBalance : DegreeBalance R (z α) (z γ)) :
    R.ForGenericSequence fun P => S.heightModel.shearInvariant (.fin P) (asIntegerSequence P) Z α γ := by
  obtain ⟨T, count, sub, dense⟩ := TopologicalSpace.exists_countable_dense_subset
    {w : σ × Fin R.n → ℝ≥0 | InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)}
  have hCount := GrowthScale.ForGenericSequence.forall_mem_countable count fun w hw => GrowthScale.ForGenericSequence.all fun j : ℕ =>
    generic_shear_slope_lower_bound (S := S) hn hDataZ hNonzero hDegreeBalance (sub hw) (Nat.le_add_left 2 j) j
  refine (hCount.and2 GrowthScale.eventually_mem_prime_range).mono fun P ⟨h, joinShiftedUnit⟩ => ?_
  have hP := GrowthScale.withinBounds_of_mem_prime_range joinShiftedUnit
  have size := hDegreeBalance.coordinate2 hDataZ hNonzero joinShiftedUnit
  have weightedColumnBlocks := HeightModel.BoxLawsWithUniformResidues.of_joint_box_law hDataZ
  refine S.heightModel.shearInvariant_of_dense hP weightedColumnBlocks hNonzero ⟨_, size⟩ dense fun w hw => ?_
  refine S.heightModel.proj_eq_of_pairing_ge hP (S.heightModel.norm_combination_eq weightedColumnBlocks (weightedColumnBlocks.update_add_smul hNonzero ⟨_, size⟩) w)
    (le_of_tendsto' (x := atTop) ?_ (h w hw))
  simpa using (((tendsto_truncation_error_zero (S.K Z w) _).const_mul 6).mul_const (norm2 (S.K Z w))).const_sub (norm2 (S.K Z w) ^ 2)

end ScaledLimitSetup
end AuxiliaryTheory.GrowthScaleModels
