/- Reading edition
Defines class word data for families of shear matrices, bounds radii and degree sums by
λ²J, constructs compatible generic fibre representatives, and shows reductions modulo
primes satisfy an integral change of basis.
-/

module

public import P.Auxiliary.C.ControlledApproximationOfReductions
public import P.Auxiliary.S.ShearMatricesAndModularReduction
import P.Auxiliary.L.LambdaScaleAsymptotics
import P.Auxiliary.I.IntegerStepFiltrationBounds

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.ClassWordReduction
open FiltrationApproximation
variable {R : GrowthScale} (S : FinitePlace2 R) {k : ℕ}

structure AdmissibleFamily (E : ℕ → ArithmeticModel.IntegralSupportData S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  mappedLift : ∀ i v, (E i).mappedLift v = branchSpace (N v)
  adm : ∀ v, S.IsAdmissibleExtension fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).degree2 : ℝ) ≤ c * S.lam i
  H_eq_map_weight : ∀ i, (E i).H = H

theorem eventually_ceil_mul_lambda_le (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [eventually_one_le_lam S] with i one
  have := Nat.ceil_lt_add_one (mul_nonneg a.2 (Nat.cast_nonneg (S.lam i)))
  calc ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ a * S.lam i + 1 := this.le
    _ ≤ a * S.lam i + S.lam i := by linarith
    _ = _ := by ring

theorem lambda_isBigO_J : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound 1 ?_
  filter_upwards [R.hU S.eventualGrowthBound, eventually_one_le_J R] with i le one
  rw [one_mul, Real.norm_natCast, Real.norm_of_nonneg (by linarith)]
  exact le.trans (Real.rpow_le_self_of_one_le one (by norm_num))

theorem lambda_cubed_mul_J_isLittleO_J_pow :
    (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have hSqLittleO : (fun i => R.J i ^ 2) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 :=
    (isLittleO_pow_pow_atTop_of_lt (by norm_num : 2 < 4)).comp_tendsto R.tendsto_scale_atTop
  refine IsBigO.trans_isLittleO (.of_bound 1 ?_) hSqLittleO
  filter_upwards [R.hU S.eventualGrowthBound, eventually_one_le_J R] with i le one
  have hLamCubeLe : (S.lam i : ℝ) ^ 3 ≤ R.J i := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) le 3).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le one (by norm_num)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith

theorem pair_height_isBigO_J {s₁ s₂ : IntegerSequence} (h₁ : R.ExpBounded s₁) (h₂ : R.ExpBounded s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, b₁⟩ := h₁
  obtain ⟨C₂, b₂⟩ := h₂
  refine .of_bound (|C₁| + |C₂|) ?_
  filter_upwards [b₁, b₂, eventually_one_le_J R] with i e₁ e₂ one
  have hExpMono : ∀ C, |C| ≤ |C₁| + |C₂| → Real.exp (C * R.J i) ≤ Real.exp ((|C₁| + |C₂|) * R.J i) :=
    fun C hC => Real.exp_le_exp.2 (by nlinarith [le_abs_self C])
  simp only [ht]
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg (by linarith)]
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with m0 | m0
  · rw [m0, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 m0), Nat.cast_max]
    simp only [Nat.cast_natAbs, Int.cast_abs]
    exact max_le (e₁.trans (hExpMono _ (by simp))) (e₂.trans (hExpMono _ (by simp)))

variable {S} {E : ℕ → ArithmeticModel.IntegralSupportData S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : IntegerSequence}

namespace AdmissibleFamily

theorem total_radius_isBigO_lambda (h : AdmissibleFamily S E N H c) :
    (fun i => ((E i).degree2 : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine .of_bound c ?_
  filter_upwards [h.range] with i le
  simpa only [Real.norm_natCast] using le

theorem height_isBigO_J_sq (h : AdmissibleFamily S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).degree2 ^ 2 * Real.log (2 * (E i).H * (E i).degree2)) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).degree2)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound 1 (.of_forall fun i => ?_))
      ((h.total_radius_isBigO_lambda.trans (lambda_isBigO_J S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * (H : ℝ) * (E i).degree2) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).degree2)
    rw [one_mul, h.H_eq_map_weight, Real.norm_of_nonneg nonneg, Real.norm_of_nonneg (by positivity)]
    exact Real.log_le_self (by positivity)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add
    (((h.total_radius_isBigO_lambda.pow 2).const_mul_left C).mul log)

theorem agreeOff (h : AdmissibleFamily S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).IsAdapted (intPairToRat (s₁ i, s₂ i)) := by
  refine ⟨fun e => h₂ ?_, fun v => ?_⟩
  · simpa [intPairToRat] using congrArg Prod.snd e
  · have hg : (E i).g v = intMatrixCast ℚ (branchSpace (N v)) := by rw [(E i).cast v, h.mappedLift i v]
    show (E i).ratio_scalar_descends v ((s₁ i : ℚ), (s₂ i : ℚ)) ≠ 0
    rw [node_linear_form_eq_sub_mul (E i).toData2 hg]
    exact_mod_cast sub_ne_zero.2 (h₁ v)

theorem exists_point_of_approx (h : AdmissibleFamily S E N H c) (h₁ : R.ExpBounded s₁) (h₂ : R.ExpBounded s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.DegreeCompatible y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).eval2 (intPairToRat (s₁ i, s₂ i)) ∧ LocalModels.IsIntegerStep (y i) (E i).degree2 := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).IsAdapted (intPairToRat (s₁ i, s₂ i)) := by
    filter_upwards [hs] with i hi
    exact h.agreeOff hi.1 hi.2.2
  have fin : ∀ i, S.A.isFiniteBasic ((E i).eval2 (intPairToRat (s₁ i, s₂ i))) := fun i =>
    ArithmeticModel.finite_basic_data_fiber (E i).toData2 (E i).fin _
  have mean : (fun i => ((E i).eval2 (intPairToRat (s₁ i, s₂ i))).mean2) =o[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) := by
    refine (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr' ?_
      .rfl
    filter_upwards [off] with i hi
    rw [← (E i).supportFiltration_eval_of_adapted hi, (E i).supportFiltration_degree_eq_sum hi.1]
  have height : (fun i => S.d.D ((E i).eval2 (intPairToRat (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound 1 ?_)
      ((h.height_isBigO_J_sq S.c₀).add ((h.total_radius_isBigO_lambda.pow 2).mul (pair_height_isBigO_J h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    have le := S.hA.evaluationDegree (E i) (s₁ i, s₂ i) hi.2.1 hoff
    rw [one_mul, Real.norm_of_nonneg (S.d.D_nonneg (fin i))]
    refine le_trans ?_ (Real.le_norm_self _)
    linarith
  obtain ⟨y, adm, hAdmissibleAux, hEvent3⟩ := FinitePlace2.exists_admissible_eventually_eq _ (fun i => (E i).degree2)
    (off.mono fun i hi => ⟨fin i, (E i).supportFiltration_eval_of_adapted hi ▸ (E i).toData2.supportFiltration_eval_boundedBy hi.1⟩)
    (h.total_radius_isBigO_lambda.trans (lambda_isBigO_J_tenth S)) mean height
  obtain ⟨x, rep⟩ := adm.exists_measurable_rep ⟨c, by
    filter_upwards [h.range] with i hi
    exact ((hAdmissibleAux i).bounded2.norm_le_of_boundedBy (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.boundedStepSet c := ⟨y, rep, by
    filter_upwards [h.range] with i hi
    exact (hAdmissibleAux i).of_le2 (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  refine ⟨⟨x, FinitePlace2.boundedStepSet.pairModel_property bdd⟩, y, rep, ?_⟩
  filter_upwards [hEvent3] with i hi
  exact ⟨hi, hAdmissibleAux i⟩

end AdmissibleFamily

abbrev residueRatio (s₁ s₂ : IntegerSequence) (p : ℕ × Nat.Primes) : ZMod p.2 :=
  (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev perfectFieldFiltrationFamily (N : Fin k → ℤ) (u : Fin k → S.PrimeFiltrationFamily) (s₁ s₂ : IntegerSequence) : S.PrimeFiltrationFamily := fun p =>
  perfectFieldFiltration (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => residueProjectivePoint (N v : ZMod p.2)) (fun v => u v p)
    (residueProjectivePoint (residueRatio s₁ s₂ p))

theorem cast_coprime_pair_ne_zero {u : IntegerSequence} (hu : R.ExpBounded u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.indexedPrimeFilter, (u p.1 : ZMod p.2) ≠ 0 := by
  filter_upwards [R.eventually_primes_not_dvd u hu h0] with p hp e
  exact hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem eventually_injective_int_cast (R : GrowthScale) (hN : Function.Injective N) :
    ∀ᶠ p in R.indexedPrimeFilter, Function.Injective fun v => (N v : ZMod p.2) := by
  have all : ∀ v w, ∀ᶠ p in R.indexedPrimeFilter, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    rcases eq_or_ne v w with rfl | hNe26
    · exact .of_forall fun _ h => (h rfl).elim
    · filter_upwards [cast_coprime_pair_ne_zero (GrowthScale.exponential_bound_const _)
        (.of_forall fun _ => sub_ne_zero.2 (hN.ne hNe26))] with p hp _ using hp
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (all v)] with p hp v w e
  by_contra hNe26
  exact hp v w hNe26 (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem AdmissibleFamily.reduce2 (h : AdmissibleFamily S E N H c) (hN : Function.Injective N) (h₁ : R.ExpBounded s₁)
    (h₂ : R.ExpBounded s₂) (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y}
    (rep : S.DegreeCompatible y x.1) (hEvent3 : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).eval2 (intPairToRat (s₁ i, s₂ i))) :
    S.IntegralChangeOfBasis x (perfectFieldFiltrationFamily N (fun v p => S.A.restrictValue p.2 ((E p.1).z v)) s₁ s₂) := by
  choose reductionDefect reductionDefect_nonneg hReduction5 hPairSpec5 using fun i => S.hA.goodReduction (E i)
  have total := ((h.total_radius_isBigO_lambda.const_mul_left 2).mul (h.height_isBigO_J_sq S.c₀)).trans_isLittleO
    (lambda_cubed_mul_J_isLittleO_J_pow S)
  have small := R.eventually_primes_le_inv_sq reductionDefect (.of_forall reductionDefect_nonneg) (by
    filter_upwards [total.bound one_pos] with i hi t
    refine (hReduction5 i t).trans ((Real.le_norm_self _).trans (hi.trans ?_))
    rw [one_mul, Real.norm_of_nonneg (by positivity)])
  have unit : ∀ v, ∀ᶠ p in R.indexedPrimeFilter, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    cast_coprime_pair_ne_zero (by convert h₁.add ((GrowthScale.exponential_bound_const (N v)).mul h₂).neg2 using 1; ext; simp
      [sub_eq_add_neg]) (hs.mono fun i hi => sub_ne_zero.2 (hi.2 v))
  have four : (fun i => 4 * ((E i).degree2 : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 := by
    refine (h.total_radius_isBigO_lambda.const_mul_left 4).trans_isLittleO ?_
    simpa only [Function.comp_def, pow_one] using
      (isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (tendsto_lambda_atTop S)
  refine (FinitePlace2.reduction_rep_of_representative rep).congr (IsLittleO.of_pow (n := 2) ?_ two_ne_zero)
  refine IsBigO.trans_isLittleO (.of_bound 1 ?_) (four.comp_tendsto R.tendsto_fst_primesFilter)
  filter_upwards [small, eventually_all.2 unit, eventually_injective_int_cast R hN,
    cast_coprime_pair_ne_zero h₂ (hs.mono fun _ hi => hi.1), R.tendsto_fst_primesFilter.eventually hEvent3,
    R.tendsto_fst_primesFilter.eventually (eventually_one_le_J R)] with p hLogPowLe4 hunit hinj hs₂ hEq44 one
  have hEval := dist_reduced_fiber_eval_sq_le (E p.1) (h.mappedLift p.1) p.2
    (fun E' hCompare => (hPairSpec5 p.1 p.2 E' hCompare).2 (s₁ p.1, s₂ p.1)) hinj hs₂ hunit
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), one_mul, hEq44]
  exact hEval.trans ((mul_le_of_le_one_right (by positivity) (hLogPowLe4.trans
    ((div_le_one (by positivity)).2 (one_le_pow₀ one)))).trans (Real.le_norm_self _))

end AuxiliaryTheory.GrowthScaleModels.ClassWordReduction
