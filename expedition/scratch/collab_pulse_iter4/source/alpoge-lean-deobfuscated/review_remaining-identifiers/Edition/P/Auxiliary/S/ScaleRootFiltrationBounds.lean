/- Reading edition
Sets the scale J^{1/20} and its cubed ceiling, with eventual bounds for both. Integrality
and height bounds on filtrations are shown to survive box sums, triple combinations and
reduction modulo primes up to distance one.
-/

module
public import P.Auxiliary.R.RoundedTripleApproximationBounds
public import P.Auxiliary.C.ControlledApproximationOfReductions

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels
open MetricCone

namespace GrowthScale
variable (R : GrowthScale)
def twentiethRoot (i : ℕ) : ℝ := R.J i ^ (1 / 20 : ℝ)
def rho2 (i : ℕ) : ℕ := ⌈R.twentiethRoot i ^ 3⌉₊
theorem eventually_le_twentieth_root (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ R.twentiethRoot i :=
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
    (R.hIndexJ.mono_left R.hU)).eventually_ge_atTop c
theorem eventually_twentieth_root_identities : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.twentiethRoot i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.twentiethRoot i ^ 2 := by
  filter_upwards [(R.hIndexJ.mono_left R.hU).eventually_ge_atTop 1] with i h
  have h0 : 0 ≤ R.J i := by linarith
  constructor <;> rw [twentiethRoot, ← Real.rpow_natCast, ← Real.rpow_mul h0] <;> norm_num
theorem eventually_rho_bounds : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.rho2 i ∧ R.twentiethRoot i ^ 3 ≤ R.rho2 i ∧ (R.rho2 i : ℝ) ≤ 2 * R.twentiethRoot i ^ 3 := by
  filter_upwards [R.eventually_le_twentieth_root 1] with i h
  have h3 : 1 ≤ R.twentiethRoot i ^ 3 := one_le_pow₀ h
  simp only [rho2]
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne', Nat.le_ceil _, ?_⟩
  linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ R.twentiethRoot i ^ 3)]
end GrowthScale

theorem mul_pow_le_pow_of_lt {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem triple_degree_cost_le_pow_sixty {A : ArithmeticModel} {d : DegreeTheory A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (hFiveCLe : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : tripleDegreeCost d C y ρ ≤ t ^ 60 := by
  have t1 : (1 : ℝ) ≤ t := by linarith
  have size2 : Real.log (2 * (3 * ρ + 1)) ≤ 2 * (3 * ρ + 1) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hSumLe : ∑ v, d.D (y v) ≤ 3 * t ^ 24 := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hD v
  have hPowFour : (13 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
  have e : (3 * (ρ : ℝ) + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ t ^ 24 :=
    calc _ ≤ 2 * (3 * (ρ : ℝ) + 1) ^ 3 := by
          nlinarith [mul_le_mul_of_nonneg_left size2 (sq_nonneg (3 * (ρ : ℝ) + 1))]
      _ ≤ 2 * (13 * t ^ 3) ^ 3 := by gcongr; linarith [one_le_pow₀ (n := 3) t1]
      _ ≤ t ^ 4 * t ^ 9 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 9]
      _ ≤ t ^ 24 := by rw [← pow_add]; exact pow_le_pow_right₀ t1 (by norm_num)
  have t2 : (169 : ℝ) ≤ t ^ 2 := by nlinarith
  unfold tripleDegreeCost
  calc _ ≤ C * (3 * (ρ : ℝ) + 1) ^ 2 * (4 * t ^ 24) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (t / 5) * (13 * t ^ 3) ^ 2 * (4 * t ^ 24) := by
      gcongr <;> linarith [one_le_pow₀ (n := 3) t1]
    _ = 676 / 5 * t ^ 31 := by ring
    _ ≤ t ^ 2 * t ^ 31 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 31]
    _ ≤ t ^ 60 := by rw [← pow_add]; exact pow_le_pow_right₀ t1 (by norm_num)

namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
theorem eventually_lambda_bounds : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.twentiethRoot i := by
  filter_upwards [R.hU S.logEventually, R.hU S.eventualGrowthBound] with i h h'
  exact ⟨h, h'⟩
theorem tendsto_lambda_ultrafilter : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendsto_lambda_atTop.mono_left R.hU)

def HasEventualStepAndDegreeBounds (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (y i) ∧ LocalModels.IsIntegerStep (y i) (k * R.rho2 i) ∧ S.d.D (y i) ≤ R.twentiethRoot i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem growth_bounds_of_admissible (h : S.IsAdmissibleExtension y) : S.HasEventualStepAndDegreeBounds 1 y := by
  obtain ⟨ρ, hRhoSpec, hρ⟩ := h.range
  obtain ⟨c, -, hc⟩ := hρ.exists_pos
  obtain ⟨c', c0, hc'⟩ := h.height.exists_pos
  filter_upwards [hc.bound, hc'.bound, R.eventually_twentieth_root_identities, R.eventually_rho_bounds, S.eventually_lambda_bounds, R.eventually_le_twentieth_root 1, R.eventually_le_twentieth_root c,
    R.eventually_le_twentieth_root c'] with i hi hi' ⟨hIndexJ, hJ'⟩ ⟨_, hRadiusLe14, _⟩ ⟨_, hl⟩ t1 hScaledBound hcPrimePos
  refine ⟨h.fin i, (hRhoSpec i).mono ?_, ?_⟩
  · rw [Real.norm_natCast, hJ', Real.norm_of_nonneg (by positivity)] at hi
    have : (ρ i : ℝ) ≤ R.rho2 i := hi.trans ((mul_pow_le_pow_of_lt hScaledBound t1 (by norm_num : 2 < 3)).trans hRadiusLe14)
    have : ρ i ≤ R.rho2 i := by exact_mod_cast this
    omega
  · rw [hIndexJ, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.lam i : ℝ) ^ 2 * R.twentiethRoot i ^ 20)] at hi'
    calc S.d.D (y i) ≤ c' * ((S.lam i : ℝ) ^ 2 * R.twentiethRoot i ^ 20) := (le_abs_self _).trans hi'
      _ ≤ c' * (R.twentiethRoot i ^ 2 * R.twentiethRoot i ^ 20) := mul_le_mul_of_nonneg_left (by gcongr) c0.le
      _ = c' * R.twentiethRoot i ^ 22 := by ring
      _ ≤ R.twentiethRoot i ^ (22 + 1) := mul_pow_le_pow_of_lt hcPrimePos t1 (by norm_num)

theorem HasEventualStepAndDegreeBounds.box (h : S.HasEventualStepAndDegreeBounds 1 y) (h' : S.HasEventualStepAndDegreeBounds 1 z) : S.HasEventualStepAndDegreeBounds 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.eventually_rho_bounds, R.eventually_le_twentieth_root 3, R.eventually_le_twentieth_root (8 * S.c₀)]
    with i ⟨compatibility_of_successive_data, ly, hDegY4⟩ ⟨hFixedPair, hSecondBound19, hDist7⟩ ⟨r1, _, r2⟩ hEstimate13 hScaledBound
  rw [one_mul] at ly hSecondBound19
  have t1 : (1 : ℝ) ≤ R.twentiethRoot i := by linarith
  have hOneLe : (1 : ℝ) ≤ R.rho2 i := by exact_mod_cast r1
  have c0 := S.hA.nonneg
  refine ⟨compatibility_of_successive_data.box hFixedPair, by rw [two_mul]; exact ly.box hSecondBound19, ?_⟩
  have main := S.d.adjustedD_boxplus_le (ArithmeticModel.LocalPointData.triv _) S.hA.box one_pos hOneLe compatibility_of_successive_data hFixedPair (grid_bounded_one_iff_integer_step.2 ly)
    (grid_bounded_one_iff_integer_step.2 hSecondBound19)
  simp only [DegreeTheory.adjustedD_triv, div_one] at main
  have size2 := mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * R.rho2 i)).trans
      (sub_le_self _ one_pos.le))
    (mul_nonneg c0 (by linarith : (0 : ℝ) ≤ R.rho2 i))
  have sq : (R.rho2 i : ℝ) ^ 2 ≤ 4 * R.twentiethRoot i ^ 6 := by nlinarith
  calc _ ≤ R.twentiethRoot i ^ (22 + 1) + R.twentiethRoot i ^ (22 + 1) + S.c₀ * R.rho2 i * (2 * R.rho2 i) := by linarith
    _ = 2 * R.twentiethRoot i ^ 23 + 2 * S.c₀ * (R.rho2 i : ℝ) ^ 2 := by ring
    _ ≤ 2 * R.twentiethRoot i ^ 23 + 8 * S.c₀ * R.twentiethRoot i ^ 6 := by nlinarith
    _ ≤ 2 * R.twentiethRoot i ^ 23 + R.twentiethRoot i ^ 23 := by gcongr; exact mul_pow_le_pow_of_lt hScaledBound t1 (by norm_num)
    _ ≤ R.twentiethRoot i * R.twentiethRoot i ^ 23 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ R.twentiethRoot i)   23]
    _ = R.twentiethRoot i ^ (22 + 2) := by ring

theorem eventually_reduce_box_dist_le_one (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (y i) ∧ LocalModels.IsIntegerStep (y i) (3 * R.rho2 i) ∧
      S.d.D (y i) ≤ R.twentiethRoot i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (z i) ∧ LocalModels.IsIntegerStep (z i) (3 * R.rho2 i) ∧ S.d.D (z i) ≤ R.twentiethRoot i ^ 60) :
    ∀ᶠ p in R.indexedPrimeFilter, dist (S.A.restrictValue p.2 (y p.1 ⊞₂ z p.1)) (S.A.restrictValue p.2 (y p.1) ⊞₂ S.A.restrictValue p.2 (z p.1)) ≤ 1 := by
  refine (eventually_reduction_box_error_le (ρ := fun i => 3 * R.rho2 i) ?_).mono fun _ hp => hp.2
  filter_upwards [h, h', R.eventually_twentieth_root_identities, R.eventually_rho_bounds, R.eventually_le_twentieth_root 6]
    with i ⟨compatibility_of_successive_data, ly, hDegY4⟩ ⟨hFixedPair, hSecondBound19, hDist7⟩ ⟨hIndexJ, _⟩ ⟨r1, _, r2⟩ both_finiteness_of_orthogonality
  have t1 : (1 : ℝ) ≤ R.twentiethRoot i := by linarith
  have hJCube : R.J i ^ 3 = R.twentiethRoot i ^ 60 := by rw [hIndexJ, ← pow_mul]
  refine ⟨compatibility_of_successive_data, hFixedPair, ly, hSecondBound19, by omega, ?_, hJCube ▸ hDegY4, hJCube ▸ hDist7⟩
  push_cast
  calc 3 * (R.rho2 i : ℝ) ≤ 6 * R.twentiethRoot i ^ 3 := by linarith
    _ ≤ R.twentiethRoot i ^ 4 := mul_pow_le_pow_of_lt both_finiteness_of_orthogonality t1 (by norm_num)
    _ ≤ R.twentiethRoot i ^ 20 := pow_le_pow_right₀ t1 (by norm_num)
    _ = R.J i := hIndexJ.symm

theorem HasEventualStepAndDegreeBounds.eventually_integer_step_three_mul (h : S.HasEventualStepAndDegreeBounds 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (y i) ∧ LocalModels.IsIntegerStep (y i) (3 * R.rho2 i) ∧
    S.d.D (y i) ≤ R.twentiethRoot i ^ 60 := by
  filter_upwards [h, R.eventually_le_twentieth_root 1] with i ⟨f, l, hD⟩ t1
  exact ⟨f, l.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem triple_growth_and_reduction_bounds {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.HasEventualStepAndDegreeBounds k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (rationalTripleFiltration S.A (y · i)) ∧ LocalModels.IsIntegerStep (rationalTripleFiltration S.A (y · i)) (3 * (k * R.rho2 i)) ∧
      S.d.D (rationalTripleFiltration S.A (y · i)) ≤ R.twentiethRoot i ^ 60) ∧
    ∀ᶠ p in R.indexedPrimeFilter, dist (S.A.restrictValue p.2 (rationalTripleFiltration S.A (y · p.1))) (residueTripleFiltration S.A p.2 fun v => S.A.restrictValue p.2 (y v p.1)) ≤ 1 := by
  have key : ∀ i, ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      ((∀ v, S.A.isFiniteBasic (y v i) ∧ LocalModels.IsIntegerStep (y v i) (k * R.rho2 i)) →
      (∀ s : Finset Nat.Primes,
        ∑ P ∈ s, err P * Real.log P ≤ tripleDegreeCost S.d S.c₀ (y · i) (k * R.rho2 i)) ∧
      ∀ P, dist (S.A.restrictValue P (rationalTripleFiltration S.A (y · i))) (residueTripleFiltration S.A P fun v => S.A.restrictValue P (y v i)) ^ 2 ≤
        12 * ((k * R.rho2 i : ℕ) : ℝ) * err P) := fun i => by
    by_cases hg : ∀ v, S.A.isFiniteBasic (y v i) ∧ LocalModels.IsIntegerStep (y v i) (k * R.rho2 i)
    · obtain ⟨-, -, -, err, e0, hErr, hErrBound⟩ := triple_degree_and_reduction_bounds S.hA (fun v => (hg v).1) fun v => (hg v).2
      exact ⟨err, e0, fun _ => ⟨hErr, hErrBound⟩⟩
    · exact ⟨0, fun _ => le_rfl, fun h => absurd h hg⟩
  choose err e0 he using key
  have good : ∀ᶠ i in (R.U : Filter ℕ), (∀ v, S.A.isFiniteBasic (y v i) ∧ LocalModels.IsIntegerStep (y v i) (k * R.rho2 i)) ∧
      tripleDegreeCost S.d S.c₀ (y · i) (k * R.rho2 i) ≤ R.twentiethRoot i ^ 60 ∧
      12 * ((k * R.rho2 i : ℕ) : ℝ) ≤ R.twentiethRoot i ^ 40 ∧
      R.J i = R.twentiethRoot i ^ 20 ∧ 1 ≤ R.twentiethRoot i := by
    filter_upwards [Filter.eventually_all.2 h, R.eventually_rho_bounds, R.eventually_twentieth_root_identities, R.eventually_le_twentieth_root 13,
      R.eventually_le_twentieth_root (5 * S.c₀), R.eventually_le_twentieth_root 48] with i hWitness ⟨_, _, r2⟩ ⟨hIndexJ, _⟩ hNonneg48 hScaledBound hPowerComparison2
    have t1 : (1 : ℝ) ≤ R.twentiethRoot i := by linarith
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have hCastLe : ((k * R.rho2 i : ℕ) : ℝ) ≤ 4 * R.twentiethRoot i ^ 3 := by
      push_cast
      nlinarith [(Nat.cast_nonneg (R.rho2 i) : (0 : ℝ) ≤ _), (Nat.cast_nonneg k : (0 : ℝ) ≤ _)]
    refine ⟨fun v => ⟨(hWitness v).1, (hWitness v).2.1⟩, triple_degree_cost_le_pow_sixty S.hA.nonneg hNonneg48 hScaledBound hCastLe fun v =>
      (hWitness v).2.2.trans (pow_le_pow_right₀ t1 (by omega)), ?_, hIndexJ, t1⟩
    calc 12 * ((k * R.rho2 i : ℕ) : ℝ) ≤ 48 * R.twentiethRoot i ^ 3 := by linarith
      _ ≤ R.twentiethRoot i ^ 4 := mul_pow_le_pow_of_lt hPowerComparison2 t1 (by norm_num)
      _ ≤ R.twentiethRoot i ^ 40 := pow_le_pow_right₀ t1 (by norm_num)
  refine ⟨good.mono fun i ⟨hg, hb, _⟩ => ?_, ?_⟩
  · obtain ⟨f, l, hD, -⟩ := triple_degree_and_reduction_bounds S.hA (fun v => (hg v).1) fun v => (hg v).2
    exact ⟨f, l, hD.trans hb⟩
  have small := R.eventually_primes_le_inv_sq err (.of_forall fun i P => e0 i P) (by
    filter_upwards [good] with i ⟨hg, hb, _, hIndexJ, t1⟩ s
    calc _ ≤ _ := (he i hg).1 s
      _ ≤ R.twentiethRoot i ^ 60 := hb
      _ ≤ R.twentiethRoot i ^ 80 := pow_le_pow_right₀ t1 (by norm_num)
      _ = R.J i ^ 4 := by rw [hIndexJ, ← pow_mul])
  filter_upwards [small, R.tendsto_fst_primesFilter.eventually good] with p hp ⟨hg, _, h12, hIndexJ, t1⟩
  have hNeZero : R.twentiethRoot p.1 ≠ 0 := by positivity
  refine (sq_le_one_iff₀ dist_nonneg).1 (((he p.1 hg).2 p.2).trans ?_)
  calc 12 * ((k * R.rho2 p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ R.twentiethRoot p.1 ^ 40 * (1 / R.J p.1 ^ 2) :=
        mul_le_mul h12 hp (e0 _ _) (by positivity)
    _ = 1 := by rw [hIndexJ, ← pow_mul]; field_simp

variable (S) in
theorem const_isLittleO_lambda_at_primes (c : ℝ) : (fun _ => c) =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendsto_lambda_ultrafilter.comp R.tendsto_fst_primesFilter)))
theorem controlledApprox_of_dist_le_one {w w' : S.PrimeFiltrationFamily} (h : ∀ᶠ p in R.indexedPrimeFilter, dist (w p) (w' p) ≤ 1) : S.ControlledApprox w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by
    rw [one_mul, norm_one, Real.norm_of_nonneg dist_nonneg]
    exact hp)).trans_isLittleO (const_isLittleO_lambda_at_primes S 1)

theorem triple_eq_of_fin_three (y : Fin 3 → S.A.M.F) : S.degree_blockSum_ge (y 0) (y 1) (y 2) = rationalTripleFiltration S.A y := by
  have e : ![y 0, y 1, y 2] = y := by ext v; fin_cases v <;> rfl
  unfold FinitePlace2.degree_blockSum_ge
  rw [e]
end FinitePlace2

end AuxiliaryTheory.GrowthScaleModels
