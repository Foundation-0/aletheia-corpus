/- Reading edition
Defines an exponential dominance relation between budget sequences and uses it with
interlacing weights to obtain generic lower bounds on Busemann slopes after a prime-shift
update of processes.
-/

module
public import P.Auxiliary.P.PrimeWeightedPairingLowerBound

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels
namespace Sieve2
variable {R : GrowthScale} {S : FinitePlace2 R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {P : ℕ → ℕ}

def DegreeBalance (R : GrowthScale) (w w' : ℕ → ℝ) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)

theorem DegreeBalance.width_params_exist {w w' : ℕ → ℝ} (h : DegreeBalance R w w') {u : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), u i ≤ 2 * R.P₀ i) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  filter_upwards [h, hu, (R.hIndexJ.mono_left R.hU).eventually_ge_atTop 1] with i hi hui hIndexJ
  have e := Real.exp_pos (w' i)
  have p : (0 : ℝ) ≤ R.P₀ i := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hui (by linarith : (0 : ℝ) ≤ R.J i), mul_nonneg (mul_nonneg p e.le)
    (by nlinarith : (0 : ℝ) ≤ R.J i * (R.J i - 1))]

theorem DegreeBalance.eventually_add_log_J_le {w w' : ℕ → ℝ} (h : DegreeBalance R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  filter_upwards [h, (R.hIndexJ.mono_left R.hU).eventually_ge_atTop 1] with i hi hIndexJ
  have p : (1 : ℝ) ≤ R.P₀ i := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have e := Real.exp_pos (w' i)
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i) e.le]

omit [DecidableEq σ] in
theorem DegreeBalance.coordinate2 (h : DegreeBalance R (z α) (z γ)) (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) : R.BoxLaw (Z α + constantLift P • Z γ) (z α) := by
  refine hDataZ.level_add_smul hNonzero ((h.width_params_exist (u := fun i => (P i : ℝ)) (hP.mono fun i hi => ?_)).mono fun i hi => by simpa)
  simp only [GrowthScale.joinShiftedUnit, Finset.mem_filter, Finset.mem_Icc] at hi
  have : P i ≤ 2 * R.P₀ i := hi.1.2.trans (Nat.floor_le_of_le (by
    push_cast [GrowthScale.P₀]; linarith [Nat.le_ceil (R.J i ^ 10)]))
  exact_mod_cast this

def lowDigitSum (S : FinitePlace2 R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.truncate2 a z₀) + √(2 * m / k)

theorem tendsto_truncation_error_zero (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => lowDigitSum S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have clip := tendsto_iff_dist_tendsto_zero.1 ((S.tendsto_truncate2 z₀).comp tendsto_natCast_atTop_atTop)
  have root := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  simpa [lowDigitSum, dist_comm z₀, Function.comp_def] using clip.add root

theorem generic_shear_slope_lower_bound (hn : 0 < R.n) (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ) (hDegreeBalance : DegreeBalance R (z α) (z γ))
    (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.ForGenericSequence fun P =>
    norm2 (S.K Z w) ^ 2 - 6 * lowDigitSum S (S.K Z w) (mass2 R.n S.κ (fun j => w (α, j)) - mass2 R.n S.κ fun j => w (γ, j)) k a *
      norm2 (S.K Z w) ≤
    S.exists_geometric_base_change.busemannSlope (.fin P) (S.K (Function.update Z α (Z α + constantLift P • Z γ)) w) (S.exists_geometric_base_change.ν (.fin P) (S.K Z w)) := by
  have hN : Function.Injective fun v : Fin k => -((v : ℕ) + 1 : ℤ) := fun v v' e => Fin.ext (by simpa using e)
  have neg : ∀ v : Fin k, -((v : ℕ) + 1 : ℤ) < 0 := fun v => by omega
  obtain ⟨F⟩ := S.exists_shearSupportWitness hDataZ hNonzero hDegreeBalance.eventually_add_log_J_le w hN a
  have exists_upper_lifting_ad : R.ExpBounded 1 := ⟨0, .of_forall fun i => by simp⟩
  have weightedColumnBlocks := HeightModel.StructuralData.of_joint_box_law hDataZ
  have e0 : (1 : IntegerSequence) • Z α + (0 : IntegerSequence) • Z γ = Z α := by rw [one_smul, zero_smul, add_zero]
  obtain ⟨x₀, y₀, hBaseRepresentation, hyInitial, -, hCombinationBound, hBasePairSpec⟩ := S.coprime_combination_bound hn F hDataZ hNonzero (by omega) hN hw 0 1
    ⟨0, .of_forall fun i => by simp⟩ exists_upper_lifting_ad
    (.of_forall fun i => ⟨by simp, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    (by rw [e0]; exact ⟨_, hDataZ.coordinate2 α⟩)
  rw [e0, Function.update_eq_self] at hBasePairSpec
  have con := pairing_lower_bound_limit F hk neg hBaseRepresentation (hyInitial.mono fun i hi => hi.1)
  refine ((con.conj2 GrowthScale.eventually_mem_prime_range).conj2 GrowthScale.generic_finite_withinBounds).mono fun P ⟨⟨hc, hAdmissible22⟩, hPSub⟩ => ?_
  have hOneSmulAdd : (1 : IntegerSequence) • Z α + constantLift P • Z γ = Z α + constantLift P • Z γ := by rw [one_smul]
  obtain ⟨x, y, rep, fib, -, -, hPairSpec⟩ := S.coprime_combination_bound hn F hDataZ hNonzero (by omega) hN hw (constantLift P) 1 hPSub.2.1 exists_upper_lifting_ad
    (.of_forall fun i => ⟨by simp, isCoprime_one_right, fun v => by have := neg v; simp only [Pi.one_apply, mul_one, constantLift]; omega⟩)
    (by rw [hOneSmulAdd]; exact ⟨_, hDegreeBalance.coordinate2 hDataZ hNonzero hAdmissible22⟩)
  rw [hOneSmulAdd] at hPairSpec
  have hx : norm2 ((k : ℝ≥0)⁻¹ • x₀) ≤ norm2 (S.K Z w) := by
    rw [GramCone.normOf_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by positivity)]
    exact hCombinationBound
  refine S.exists_geometric_base_change.pairing_lower_bound_perturb hPSub (S.exists_geometric_base_change.norm_combination_eq weightedColumnBlocks (weightedColumnBlocks.update_add_smul hNonzero ⟨_, hDegreeBalance.coordinate2 hDataZ hNonzero hAdmissible22⟩) w) hx hBasePairSpec
    hPairSpec (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.norm_truncate_le a _) ?_
  have h := mul_le_mul_of_nonneg_left (hc x y rep (fib.mono fun i hi => hi.1)) (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) k))
  rw [S.exists_geometric_base_change.busemann_smul_shift _ _ _ _ hPSub, GramCone.normOf_smul, NNReal.coe_inv, NNReal.coe_natCast]
  refine le_of_eq_of_le ?_ h
  ring

theorem generic_finite_shear_of_balance (hn : 0 < R.n) (hDataZ : R.JointBoxLaw Z z) (hNonzero : α ≠ γ) (hDegreeBalance : DegreeBalance R (z α) (z γ)) :
    R.ForGenericSequence fun P => S.exists_geometric_base_change.shearInvariant (.fin P) (constantLift P) Z α γ := by
  obtain ⟨T, hTs, hTCountable, hTDense⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {a : σ × Fin R.n → ℝ≥0 | InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)}).exists_countable_dense_subset
  have hCountableFamily := GrowthScale.ForGenericSequence.forall_mem_countable hTCountable fun a ha => GrowthScale.ForGenericSequence.all fun j : ℕ =>
    generic_shear_slope_lower_bound (S := S) (w := a) hn hDataZ hNonzero hDegreeBalance (hTs ha) (k := j + 2) (by omega) j
  refine ((hCountableFamily.conj2 GrowthScale.eventually_mem_prime_range).conj2 GrowthScale.generic_finite_withinBounds).mono fun P ⟨⟨hb, hAdmissible22⟩, hPSub⟩ => ?_
  have weightedColumnBlocks := HeightModel.StructuralData.of_joint_box_law hDataZ
  have hs : ∃ y, R.BoxLaw (Z α + constantLift P • Z γ) y := ⟨_, hDegreeBalance.coordinate2 hDataZ hNonzero hAdmissible22⟩
  refine S.exists_geometric_base_change.shearInvariant_of_dense hPSub weightedColumnBlocks hNonzero hs hTDense fun a ha => ?_
  have lim := tendsto_const_nhds (x := norm2 (S.K Z a) ^ 2).sub
    (((tendsto_truncation_error_zero (S := S) (S.K Z a)
      (mass2 R.n S.κ (fun j => a (α, j)) - mass2 R.n S.κ fun j => a (γ, j))).const_mul 6).mul_const (norm2 (S.K Z a)))
  rw [mul_zero, zero_mul, sub_zero] at lim
  have le := le_of_tendsto' lim fun j => hb a ha j
  have d := S.exists_geometric_base_change.dist_sq_le (.fin P) (S.K (Function.update Z α (Z α + constantLift P • Z γ)) a) (S.exists_geometric_base_change.ν (.fin P) (S.K Z a)) hPSub
  rw [S.exists_geometric_base_change.busemann _ _ hPSub, S.exists_geometric_base_change.norm_combination_eq weightedColumnBlocks (weightedColumnBlocks.update_add_smul hNonzero hs) a] at d
  exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end Sieve2
end AuxiliaryTheory.GrowthScaleModels
