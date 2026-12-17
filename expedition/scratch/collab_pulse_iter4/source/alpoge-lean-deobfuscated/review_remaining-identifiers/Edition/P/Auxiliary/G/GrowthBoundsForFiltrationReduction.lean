/- Reading edition
Establishes growth estimates for filtration radii and degrees and bounds the errors in
commuting prime reduction with binary and triple filtration operations.
-/

module

public import P.Auxiliary.C.CoordinateFiltrationTripleErrors
public import P.Auxiliary.P.PrimeReductionApproximationAndLimits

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
  ((tendsto_rpow_atTop (by norm_num)).comp tendsto_scale_atTop).eventually_ge_atTop c
theorem eventually_twentieth_root_identities : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.twentiethRoot i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.twentiethRoot i ^ 2 := by
  filter_upwards [tendsto_scale_atTop.eventually_ge_atTop 0] with i h
  constructor
  · rw [twentiethRoot, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  · rw [twentiethRoot, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
theorem eventually_rho_bounds : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.rho2 i ∧ R.twentiethRoot i ^ 3 ≤ R.rho2 i ∧ (R.rho2 i : ℝ) ≤ 2 * R.twentiethRoot i ^ 3 := by
  filter_upwards [R.eventually_le_twentieth_root 1] with i h
  have h₁ : 1 ≤ R.twentiethRoot i ^ 3 := one_le_pow₀ h
  exact ⟨Nat.one_le_ceil_iff.2 (by linarith), Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
end GrowthScale

theorem mul_pow_le_pow_of_lt {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := by gcongr
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem triple_degree_cost_le_pow_sixty {A : ArithmeticModel} {d : DegreeTheory A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (hFiveCLe2 : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : tripleDegreeCost d C y ρ ≤ t ^ 60 := by
  have t1 : 1 ≤ t := by linarith
  have r : (3 * ρ + 1 : ℝ) ≤ t ^ 4 := by
    have := mul_pow_le_pow_of_lt ht t1 (by norm_num : 3 < 4)
    linarith [one_le_pow₀ (n := 3) t1]
  have size2 : Real.log (2 * (3 * ρ + 1)) ≤ 2 * t ^ 4 :=
    (Real.log_le_self (by positivity)).trans (by linarith)
  have exp_factorization_near_one : 0 ≤ Real.log (2 * (3 * ρ + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
  have inner : ∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ 5 * t ^ 24 := by
    have : (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ (t ^ 4) ^ 2 * (2 * t ^ 4) := by gcongr
    have := pow_le_pow_right₀ t1 (by norm_num : 12 ≤ 24)
    rw [Fin.sum_univ_three]
    linarith [hD 0, hD 1, hD 2]
  calc tripleDegreeCost d C y ρ ≤ C * (3 * ρ + 1) ^ 2 * (5 * t ^ 24) := mul_le_mul_of_nonneg_left inner (by positivity)
    _ ≤ C * (t ^ 4) ^ 2 * (5 * t ^ 24) := by gcongr
    _ = 5 * C * t ^ 32 := by ring
    _ ≤ t ^ 60 := mul_pow_le_pow_of_lt hFiveCLe2 t1 (by norm_num)

namespace AdmissibleModelData
variable {R : GrowthScale} (S : AdmissibleModelData R)
theorem eventually_lambda_bounds : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.twentiethRoot i :=
  (S.logEventually.and S.eventualGrowthBound).filter_mono R.hU
theorem tendsto_lambda_ultrafilter : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendsto_lambda_atTop).mono_left R.hU

def HasEventualStepAndDegreeBounds (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (y i) ∧ LocalModels.IsIntegerStep (y i) (k * R.rho2 i) ∧ S.d.D (y i) ≤ R.twentiethRoot i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem growth_bounds_of_admissible (h : S.IsAdmissibleSeq y) : S.HasEventualStepAndDegreeBounds 1 y := by
  obtain ⟨ρ, hρ, hO⟩ := h.range
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨c', hc'⟩ := h.height.bound
  filter_upwards [hc, hc', R.eventually_le_twentieth_root c, R.eventually_le_twentieth_root (max c' 0), R.eventually_le_twentieth_root 1, R.eventually_twentieth_root_identities, R.eventually_rho_bounds, S.eventually_lambda_bounds] with
    i hc hc' hScaledBound hcPrimePos t1 ⟨e₁, e₂⟩ ⟨_, r, _⟩ ⟨_, hl⟩
  refine ⟨h.fin i, (hρ i).mono ?_, ?_⟩
  · rw [e₂, Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hc
    have := hc.trans ((mul_pow_le_pow_of_lt hScaledBound t1 (by norm_num)).trans r)
    rw [one_mul]
    exact_mod_cast this
  · rw [e₁, Real.norm_of_nonneg (r := _ * _) (by positivity)] at hc'
    calc S.d.D (y i) ≤ c' * (S.lam i ^ 2 * R.twentiethRoot i ^ 20) := (le_abs_self _).trans hc'
      _ ≤ max c' 0 * (R.twentiethRoot i ^ 2 * R.twentiethRoot i ^ 20) := by gcongr; exact le_max_left _ _
      _ = max c' 0 * R.twentiethRoot i ^ 22 := by ring
      _ ≤ _ := mul_pow_le_pow_of_lt hcPrimePos t1 (by norm_num)

theorem HasEventualStepAndDegreeBounds.box (h : S.HasEventualStepAndDegreeBounds 1 y) (h' : S.HasEventualStepAndDegreeBounds 1 z) : S.HasEventualStepAndDegreeBounds 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.eventually_le_twentieth_root (2 + 8 * S.c₀), R.eventually_le_twentieth_root 1, R.eventually_rho_bounds] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ hScaledBound t1
    ⟨r₁, _, r₂⟩
  rw [one_mul] at r r'
  refine ⟨f.box f', two_mul (R.rho2 i) ▸ r.box r', ?_⟩
  have box := S.d.adjustedD_boxplus_le (ArithmeticModel.LocalPointData.triv S.A) S.hA.box one_pos (by exact_mod_cast r₁) f f'
    (grid_bounded_one_iff_integer_step.2 r) (grid_bounded_one_iff_integer_step.2 r')
  simp only [DegreeTheory.adjustedD_triv, div_one] at box
  have c0 := S.hA.nonneg
  have size2 : Real.log (2 * R.rho2 i) ≤ 4 * R.twentiethRoot i ^ 3 := (Real.log_le_self (by positivity)).trans (by linarith)
  calc S.d.D (y i ⊞₂ z i) ≤ R.twentiethRoot i ^ 23 + R.twentiethRoot i ^ 23 + S.c₀ * (2 * R.twentiethRoot i ^ 3) * (4 * R.twentiethRoot i ^ 3) := by
        refine box.trans (add_le_add (add_le_add hD hD') ?_)
        refine (mul_le_mul_of_nonneg_left size2 (by positivity)).trans ?_
        gcongr
    _ = 2 * R.twentiethRoot i ^ 23 + 8 * S.c₀ * R.twentiethRoot i ^ 6 := by ring
    _ ≤ 2 * R.twentiethRoot i ^ 23 + 8 * S.c₀ * R.twentiethRoot i ^ 23 := by gcongr; norm_num
    _ = (2 + 8 * S.c₀) * R.twentiethRoot i ^ 23 := by ring
    _ ≤ _ := mul_pow_le_pow_of_lt hScaledBound t1 (by norm_num)

theorem eventually_reduce_box_dist_le_one (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (y i) ∧ LocalModels.IsIntegerStep (y i) (3 * R.rho2 i) ∧
      S.d.D (y i) ≤ R.twentiethRoot i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (z i) ∧ LocalModels.IsIntegerStep (z i) (3 * R.rho2 i) ∧ S.d.D (z i) ≤ R.twentiethRoot i ^ 60) :
    ∀ᶠ p in R.indexedPrimeFilter, dist (S.A.reduceFiltration p.2 (y p.1 ⊞₂ z p.1)) (S.A.reduceFiltration p.2 (y p.1) ⊞₂ S.A.reduceFiltration p.2 (z p.1)) ≤ 1 := by
  refine (eventually_reduction_box_error_le (ρ := fun i => 3 * R.rho2 i) ?_).mono fun p hp => hp.2
  filter_upwards [h, h', R.eventually_le_twentieth_root 6, R.eventually_twentieth_root_identities, R.eventually_rho_bounds] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ hEventual6 ⟨e, _⟩ ⟨r₁, _, r₂⟩
  have e' : R.J i ^ 3 = R.twentiethRoot i ^ 60 := by rw [e]; ring
  refine ⟨f, f', r, r', by omega, ?_, e' ▸ hD, e' ▸ hD'⟩
  have := mul_pow_le_pow_of_lt hEventual6 (by linarith) (by norm_num : 3 < 20)
  push_cast
  linarith

theorem HasEventualStepAndDegreeBounds.deriv_le_of_monomial_bound (h : S.HasEventualStepAndDegreeBounds 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (y i) ∧ LocalModels.IsIntegerStep (y i) (3 * R.rho2 i) ∧
    S.d.D (y i) ≤ R.twentiethRoot i ^ 60 := by
  filter_upwards [h, R.eventually_le_twentieth_root 1] with i ⟨f, r, hD⟩ t1
  exact ⟨f, r.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem triple_growth_and_reduction_bounds {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.HasEventualStepAndDegreeBounds k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (rationalTripleFiltration S.A (y · i)) ∧ LocalModels.IsIntegerStep (rationalTripleFiltration S.A (y · i)) (3 * (k * R.rho2 i)) ∧
      S.d.D (rationalTripleFiltration S.A (y · i)) ≤ R.twentiethRoot i ^ 60) ∧
    ∀ᶠ p in R.indexedPrimeFilter, dist (S.A.reduceFiltration p.2 (rationalTripleFiltration S.A (y · p.1))) (residueTripleFiltration S.A p.2 fun v => S.A.reduceFiltration p.2 (y v p.1)) ≤ 1 := by
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((k * R.rho2 i : ℕ) : ℝ) ≤ 4 * R.twentiethRoot i ^ 3 := by
    filter_upwards [R.eventually_rho_bounds] with i ⟨_, _, r⟩
    have : (k : ℝ) * R.rho2 i ≤ 2 * R.rho2 i := by gcongr; exact_mod_cast hk
    push_cast
    linarith
  have β : ∀ᶠ i in (R.U : Filter ℕ), tripleDegreeCost S.d S.c₀ (y · i) (k * R.rho2 i) ≤ R.twentiethRoot i ^ 60 := by
    filter_upwards [eventually_all.2 h, range, R.eventually_le_twentieth_root 13, R.eventually_le_twentieth_root (5 * S.c₀)] with i h r t₁ t₂
    exact triple_degree_cost_le_pow_sixty S.hA.nonneg t₁ t₂ r fun v => (h v).2.2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have node := (eventually_all.2 h).mono fun i h => triple_degree_and_reduction_bounds S.hA (fun v => (h v).1) fun v => (h v).2.1
  refine ⟨?_, ?_⟩
  · filter_upwards [node, β] with i h β using ⟨h.1, h.2.1, h.2.2.1.trans β⟩
  obtain ⟨err, hSumLe⟩ := (node.mono fun i h => h.2.2.2).choice
  have small := R.eventually_primes_le_inv_sq err (hSumLe.mono fun i h => h.1) (by
    filter_upwards [hSumLe, β, R.eventually_le_twentieth_root 1, R.eventually_twentieth_root_identities] with i h β t1 ⟨e, _⟩ s
    rw [e, ← pow_mul]
    exact (h.2.1 s).trans (β.trans (pow_le_pow_right₀ t1 (by norm_num))))
  filter_upwards [small, R.tendsto_fst_primesFilter.eventually (hSumLe.and (range.and ((R.eventually_le_twentieth_root 48).and R.eventually_twentieth_root_identities)))] with
    p hp ⟨h, r, t, e, _⟩
  have htPos2 : 0 < R.twentiethRoot p.1 := by linarith
  refine pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero |>.1 ((h.2.2 p.2).trans ?_)
  calc 12 * ((k * R.rho2 p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ 12 * (4 * R.twentiethRoot p.1 ^ 3) * (1 / R.J p.1 ^ 2) := by
        gcongr; exact h.1 _
    _ = 48 * R.twentiethRoot p.1 ^ 3 / R.twentiethRoot p.1 ^ 40 := by rw [e]; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (mul_pow_le_pow_of_lt t (by linarith) (by norm_num))

variable (S) in
theorem const_isLittleO_lambda_at_primes (c : ℝ) : (fun _ => c) =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendsto_lambda_ultrafilter.comp R.tendsto_fst_primesFilter)))
theorem controlledApprox_of_dist_le_one {w w' : S.PrimeFiltrationFamily} (h : ∀ᶠ p in R.indexedPrimeFilter, dist (w p) (w' p) ≤ 1) : S.ControlledApprox w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by simpa using hp)).trans_isLittleO (S.const_isLittleO_lambda_at_primes 1)

theorem triple_eq_of_fin_three (y : Fin 3 → S.A.M.F) : S.tripleGenericFiber (y 0) (y 1) (y 2) = rationalTripleFiltration S.A y := by
  rw [tripleGenericFiber]
  congr
  funext v
  fin_cases v <;> rfl
end AdmissibleModelData

end AuxiliaryTheory.GrowthScaleModels
