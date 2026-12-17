/- Reading edition
Develops distance and Gram estimates for reduced filtrations, establishes an iterative
lifting step, and derives bounded filtration laws from height transfer.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.B.BusemannAndAveragedLiftBounds
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.G.GenericFiberReductionAtIntegralNodes
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace
open ArithmeticCore.NumberFields.SlopeEstimates.AveragedLift NumberField HeightElimination

namespace CutParameterBounds
section Pair
variable {A : LocalExpansionData} {P : A.pairConsistencyIndicator} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : ResidueClosureWittVectors P.1}
  {u y z : Fin (K + 2) → (A.upper_companion P).M.F}
  {x z' : (A.upper_companion P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e)
  (hu : ∀ v, dist (u v) (exists_rounded_average v • y v) ≤ 2)
  (hx : dist x (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) u (wittResiduePoint t)) ≤ 1)
include hd hu hx

theorem dist_le_of_exact_fiber_bound {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v => exists_rounded_average v • z v) (wittResiduePoint t))
      ((∑ v : Fin (K + 2), exists_rounded_average v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), exists_rounded_average v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have hMassAux := (dist_and_norm_charPGlued_le (A.upper_companion P).mass P.1 (N := fun v => residueProjectivePoint (N v : ZMod P.1))
      (ClassWordReduction.residue_point_injective.comp inj) u
    (fun v => exists_rounded_average v • z v) (wittResiduePoint t)).1
  have sum : ∑ v, dist (u v) (exists_rounded_average v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (exists_rounded_average v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have hDistTriangle := dist_triangle (u v) (exists_rounded_average v • y v) (exists_rounded_average v • z v)
      rw [MetricCone.dist_smul_smul] at hDistTriangle
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (exists_rounded_average v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_weights_eq_two_add_half]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (hMassAux.trans sum)) exact).trans_eq
      (by ring))

theorem centered_norm_lower_of_gram_bound (cellsFromWires : midpointContractionStatement) {r ρ μ : ℝ} (hLowerPos : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, norm2 (y v) = ρ)
    (hz : ∀ v, norm2 (z v) = r) (hr : norm2 z' = r) (mean : z'.firstMoment = 0)
    (saturated_of_lift_base : ∑ v, r * (r - dist (u v) (z v)) - μ ≤
        pairing2 (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) u (wittResiduePoint t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ norm2 x.centerByFirstMoment * r := by
  have hm : AuxiliaryTheory.mass2 ((A.upper_companion P).M.Sub Unit) = 1 := (A.upper_companion P).mass
  have hAux := averaged_midpoint_lower_bound cellsFromWires hLowerPos he hz hy hd hu
  have controlled_approx_of_same_point := inner_sub_le_norm_mul_dist z' (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) u (wittResiduePoint t)) x
  have cs := (abs_le.1 (abs_inner_le_norm_mul_norm x.centerByFirstMoment z'.centerByFirstMoment)).2
  have c₂ := mul_le_mul_of_nonneg_left ((Filtration2.norm_centerByFirstMoment_le hm _).trans_eq hr) (normOf_nonneg x.centerByFirstMoment)
  rw [Filtration2.inner_centerByFirstMoment hm, mean, mul_zero, sub_zero, inner_comm] at cs
  rw [hr, dist_comm, inner_comm] at controlled_approx_of_same_point
  linarith [mul_le_mul_of_nonneg_left hx hLowerPos.le]
end Pair

variable {A : LocalExpansionData}
theorem reduce_centered (P : A.pairConsistencyIndicator) (y : A.M.F) : A.reduceFiltration P y.centerByFirstMoment = (A.reduceFiltration P y).centerByFirstMoment := by
  rw [Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, LocalExpansionData.degree_reduce, LocalExpansionData.reduce_translate]

theorem centered_gram_le_of_reduction_dist (P : A.pairConsistencyIndicator) {y y' : A.M.F} {z z' : (A.upper_companion P).M.F} {e : ℝ}
    (h : dist (A.reduceFiltration P y) z ≤ e)
    (h' : dist (A.reduceFiltration P y') z' ≤ e) (mean : z.firstMoment = 0) : pairing2 y.centerByFirstMoment y'.centerByFirstMoment ≤
        pairing2 z' z + (norm2 y.centerByFirstMoment + norm2 z') * e := by
  have hm : AuxiliaryTheory.mass2 ((A.upper_companion P).M.Sub Unit) = 1 := (A.upper_companion P).mass
  have red := LocalExpansionData.inner_le_inner_reduce P y.centerByFirstMoment y'.centerByFirstMoment
  have a := inner_sub_le_norm_mul_dist (A.reduceFiltration P y.centerByFirstMoment) (A.reduceFiltration P y'.centerByFirstMoment) z'.centerByFirstMoment
  have b := inner_sub_le_norm_mul_dist z'.centerByFirstMoment (A.reduceFiltration P y.centerByFirstMoment) z.centerByFirstMoment
  rw [LocalExpansionData.norm_reduce, inner_comm _ z'.centerByFirstMoment] at a
  rw [Filtration2.inner_centerByFirstMoment hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((Filtration2.dist_centerByFirstMoment_le hm _ _).trans h') (normOf_nonneg y.centerByFirstMoment)
  have b' := mul_le_mul (Filtration2.norm_centerByFirstMoment_le hm z') ((Filtration2.dist_centerByFirstMoment_le hm _ _).trans h) dist_nonneg
      (normOf_nonneg z')
  rw [← reduce_centered] at a' b'
  linarith

theorem exists_graded_approx_scaled_filtration {y : A.M.F} {ρ : ℕ} (fin : A.isFiniteBasic y) (component2 : LocalModels.IsIntegerStep y ρ) (hρ : 4 ≤ ρ)
    {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.AdmissibleData ρ (exists_rounded_average v * A.D y) y' ∧ dist y' (exists_rounded_average v • y) ≤ 2 := by
  unfold exists_rounded_average
  split_ifs
  · exact ⟨y, ⟨fin, component2, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, controlled_approx_of_same_point⟩ := A.exists_scaled_step_approx fin component2.bounded2 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt
        (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, controlled_approx_of_same_point⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem exists_power_between_double_bounds {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem neg_succ_cast_zmod_injective {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k =>
    ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem ne_int_mul_of_house_bound {s : A.CoordPolynomial} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) :
    s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.CoordPolynomial) * (Q : A.CoordPolynomial) : A.CoordPolynomial) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end CutParameterBounds

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

variable {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n)

private theorem log_size_nonneg (hU : L.ParameterConditions) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem J_nonneg (hU : L.ParameterConditions) : 0 ≤ L.J := by
  have hx := log_size_nonneg L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem three_log_size_le_budget (hU : L.ParameterConditions) : 3 * L.x ≤ L.J := by
  have hx := log_size_nonneg L hU
  have hH := hU.size.2.2.1
  have hHundredLeU : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.sizes2.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem kappa_one_nonneg (hU : L.ParameterConditions) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold LiftParameters.κ₁
  linarith

private theorem transfer_cost_nonneg (hU : L.ParameterConditions) : 0 ≤ L.transferCost := by
  have := J_nonneg L hU
  unfold LiftParameters.transferCost
  positivity

private theorem unit_lift_mono (hB : BasicLiftProperties) (hU : L.ParameterConditions) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoordPolynomial)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoordPolynomial)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := J_nonneg L hU
    unfold LiftParameters.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc

private theorem is_frame_unit_one (P : A.pairConsistencyIndicator) : IsFrameAtPrime P fun _ _ : Unit => (1 : A.CoordPolynomial) := by
  unfold IsFrameAtPrime IsFrame2
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem mul_sub_five_add_mul_sub_five_le (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem succ_pow_succ_add_pow_le_succ_succ_pow (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem six_mul_pow_sub_five_le_six_mul_n_mul_pow (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

private theorem lift_single_of_base_interval (hB : BasicLiftProperties) (hD : SingleCoordHalvingStep) (hU : L.ParameterConditions) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ LiftParameters.preliminary_hypotheses L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoordPolynomial)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := log_size_nonneg L hU
  have hκ := kappa_one_nonneg L hU
  induction p with
  | zero =>
    intro _ z j hz _ hzBound10
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ LiftParameters.preliminary_hypotheses L.x 0 z := by simp [LiftParameters.preliminary_hypotheses]
    have hb := (hB L hU).1 z (by linarith) (hzBound10 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact unit_lift_mono L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ hzBound10
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have hUEstimate := three_log_size_le_budget L hU
    have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) hOneLeTwoPow
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((LiftParameters.floorExpHalf z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have hLogLeHalf : Real.log (LiftParameters.floorExpHalf z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (LiftParameters.floorExpHalf z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (LiftParameters.floorExpHalf z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have hLogNonneg : 0 ≤ Real.log (LiftParameters.floorExpHalf z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      hzBound10 z' (by simp only [LiftParameters.preliminary_hypotheses, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (LiftParameters.floorExpHalf z)) (fun _ _ : Unit => (1 : A.CoordPolynomial))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftParameters.floorExpHalf z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (LiftParameters.floorExpHalf z)) i (by linarith) (by linarith)
        fun z' hz' =>
          hzBound10 z' (by simp only [LiftParameters.preliminary_hypotheses, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have hPowEstimate := mul_sub_five_add_mul_sub_five_le 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (succ_pow_succ_add_pow_le_succ_succ_pow p j)
    have hUc := le_trans (six_mul_pow_sub_five_le_six_mul_n_mul_pow (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans hPowEstimate hUc) ih₁ ih₂
    exact unit_lift_mono L hB hU le_rfl hPowEstimate hd

private theorem weight_vector_zero : orderIndicator (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [orderIndicator]

private theorem weight_vector_succ_eq_single (k : ℕ) (hk : k < n) :
    orderIndicator (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [orderIndicator, Pi.single_apply, Fin.ext_iff]

theorem lift_iteration_step : liftIterationStep := by
  intro hB hD A n L hU p z hN hp hz hzJ hzBound10 j hj
  have hx := log_size_nonneg L hU
  have hUBound := J_nonneg L hU
  have hzNonneg : 0 ≤ z := le_trans (by positivity) hz
  have hUAux := transfer_cost_nonneg L hU
  unfold LiftParameters.AbcCriteria
  rcases Nat.eq_zero_or_pos j with rfl | hjNonneg
  · rw [weight_vector_zero]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoordPolynomial))).1
      fun P => is_frame_unit_one P
    refine unit_lift_mono L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.transferCost := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [weight_vector_succ_eq_single k hk]
    have h := lift_single_of_base_interval L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ hzBound10
    refine unit_lift_mono L hB hU ?_ (six_mul_pow_sub_five_le_six_mul_n_mul_pow p ⟨k, hk⟩) h
    have hkAddOneLeN : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hTwoMulNLe : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast hTwoMulNLe
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul hkAddOneLeN hzJ hzNonneg (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC hUBound
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have hKeyMulLe := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold LiftParameters.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.transferCost =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold LiftParameters.transferCost
      ring
    rw [e1, e2]
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

namespace ValueContextBounds

variable {A : LocalExpansionData} {n : ℕ}

theorem indicator_is_integer_step_one (U : A.M.Sub Unit) : LocalModels.IsIntegerStep (Filtration2.indicator2 U : A.M.F) 1 := by
  refine ⟨fun a => ?_, Filtration2.step_indicator_of_nonpos U (by norm_num),
    Filtration2.step_indicator_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Filtration2.step_indicator, h₀, h₁]

theorem D_nat_smul (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.D_smul_translate (N : ℝ≥0) 0 y
  rw [Filtration2.translate_zero] at e
  rw [e, NNReal.coe_natCast]

theorem norm_truncation_modular_action (g : finiteRenamingGroup) (y : A.M.F) : norm2 (A.toEquivariantModel.actOn g y).centerByFirstMoment = norm2 y.centerByFirstMoment := by
  have e : (A.toEquivariantModel.actOn g y).centerByFirstMoment = A.toEquivariantModel.actOn g y.centerByFirstMoment := by
    rw [Filtration2.centerByFirstMoment, A.toEquivariantModel.firstMoment_actOn]; rfl
  rw [e, MetricCone.norm2, MetricCone.norm2, ← (A.toEquivariantModel.isometry_actOn g).dist_eq y.centerByFirstMoment 0,
    A.toEquivariantModel.actOn_zero]

end ValueContextBounds

namespace ValueContext.Admissible6
variable {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (h : K.Admissible6)
include h

private theorem size_log_cost_le_initial_degree : K.S.sizeLogCost ≤ K.D₀ :=
  h.sizeLogCost.trans ((div_le_self h.j_pos.le (h.one_le_lam_pow 60)).trans h.low.2.2.1)

private theorem active_keys_bounded_of_scaled_bounds {c : ℕ} {y : A.M.F} (hy : K.HasScaledBounds c y) (hc : c ≤ K.Q ^ 200) :
    K.S.ActiveKeysBounded y := by
  obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have hOneLeRho13 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_one_le_and_coe
  refine ⟨compatibility_of_successive_data, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.D_pos2.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.prime_pow_real_pos 200).le hOneLeRho13) h.D_pos2.le
    _ ≤ K.S.Db := h.low.2.1

private theorem active_keys_bounded_of_tower_bounds {y : A.M.F} (hy : K.TowerSandwichBounds y) : K.S.ActiveKeysBounded y := by
  obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
  have hRhoNonneg13 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.Q_lower_bound; omega) (by norm_num)
  refine ⟨compatibility_of_successive_data, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.pow_mono2 (by norm_num)) hRhoNonneg13)
          h.D_pos2.le
    _ ≤ K.S.Db := h.low.2.1

private theorem bounded_filtration_laws_of_transfer (transfer : HeightTransfer2) : TowerSandwichLaws K := by
  have hProp := h.D_pos2
  have hRhoNonneg13 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have hOneLeRho13 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_one_le_and_coe
  have sizeLogCost := h.size_log_cost_le_initial_degree
  refine ⟨fun c y hy hc => h.active_keys_bounded_of_scaled_bounds hy hc, ?mid, fun y hy => h.active_keys_bounded_of_tower_bounds hy, ?mono, ?mv, ?box,
    ?smul, ?hCardBound4, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨compatibility_of_successive_data, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' hProp.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.prime_pow_real_pos 10).le hOneLeRho13) hProp.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    exact ⟨compatibility_of_successive_data, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) hProp.le)⟩
  case mv =>
    intro g y compatibility_of_successive_data
    have hD : A.D (g • y) = A.D y := A.D_modularAction g compatibility_of_successive_data
    refine ⟨hD, ValueContextBounds.norm_truncation_modular_action g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, hDMem2⟩ := hy
      exact ⟨compatibility_of_successive_data.modularAction g, FiltrationApproximation.isIntegerStep_actOn hI g, hD ▸ hDMem2⟩
    · obtain ⟨-, hI, hDMem2⟩ := hy
      exact ⟨compatibility_of_successive_data.modularAction g, FiltrationApproximation.isIntegerStep_actOn hI g, hD ▸ hDMem2⟩
    · obtain ⟨-, hI, hDMem2⟩ := hy
      exact ⟨compatibility_of_successive_data.modularAction g, FiltrationApproximation.isIntegerStep_actOn hI g, hD ▸ hDMem2⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.Q_lower_bound; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.active_keys_bounded_of_scaled_bounds hy hc) (h.active_keys_bounded_of_scaled_bounds hy' hc')).1
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    obtain ⟨hBox, hI', hD'⟩ := hy'
    refine ⟨compatibility_of_successive_data.box hBox, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    refine ⟨compatibility_of_successive_data.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [ValueContextBounds.D_nat_smul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case hCardBound4 =>
    intro y hy
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    refine ⟨compatibility_of_successive_data.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, ValueContextBounds.D_nat_smul]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
    exact ⟨compatibility_of_successive_data.2 l, (K.S.additionLawsExistIff.box.step y _ l compatibility_of_successive_data hI).trans hD⟩
  case ind =>
    intro N T x hT hTCond hN hx
    have hDepth := h.active_keys_bounded_of_scaled_bounds hx (h.one_le_Q_pow 200)
    obtain ⟨fx, hfxMem, hfxSpec⟩ := hx
    have hFinBasic : A.isFiniteBasic ((N : ℝ≥0) • Filtration2.indicator2 T) := (LocalExpansionData.isFiniteBasic.indicator2 hT).smul _
    have hIntStep : LocalModels.IsIntegerStep ((N : ℝ≥0) • Filtration2.indicator2 T : A.M.F) (N * 1) :=
      (ValueContextBounds.indicator_is_integer_step_one T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have hQ9Nonneg : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.prime_pow_real_pos 9).le hProp.le
    have hDBound : A.D ((N : ℝ≥0) • Filtration2.indicator2 T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [ValueContextBounds.D_nat_smul, A.D_boolIndicator]
      calc (N : ℝ) * -A.indexWeight T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left hTCond (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' hQ9Nonneg
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have hQ9LeQ10 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.pow_mono2 (by norm_num)) hRhoNonneg13) hProp.le
    have hTwoLeQ10 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.hundred_mul_pow_le_pow_nat (i := 0) (j := 10) (by norm_num))
    have hRhoLe : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have hGood : K.TowerSandwichBounds ((N : ℝ≥0) • Filtration2.indicator2 T) :=
      ⟨hFinBasic, hIntStep.mono (by rw [mul_one]; exact hN.trans hRhoLe), hDBound.trans hQ9LeQ10⟩
    refine ⟨hGood, ?_⟩
    have hB := (transfer K.S x _ hDepth (h.active_keys_bounded_of_tower_bounds hGood)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ hTwoLeQ10
    refine ⟨fx.box hFinBasic, (hfxMem.box hIntStep).mono (by omega), ?_⟩
    have hD0Le : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left hProp.le (one_le_mul_of_one_le_of_one_le (h.one_le_lam_pow 9) hOneLeRho13)
    have hHundred : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.hundred_mul_pow_le_pow (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e hRhoNonneg13) hProp.le
    rw [Nat.cast_one, one_mul] at hfxSpec
    linarith
  case zero =>
    refine ⟨LocalExpansionData.isFiniteBasic.topPath, by rw [zero_mul]; exact LocalModels.IsIntegerStep.zero_filtration, ?_⟩
    rw [A.D_zero, Nat.cast_zero, zero_mul]

end ValueContext.Admissible6

theorem value_context_transfer_reduction : heightTransferImplication := fun transfer _ _ _ h => h.bounded_filtration_laws_of_transfer transfer

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
