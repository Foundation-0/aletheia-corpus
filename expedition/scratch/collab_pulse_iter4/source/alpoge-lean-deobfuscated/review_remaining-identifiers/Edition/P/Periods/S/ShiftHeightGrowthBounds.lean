/- Reading edition
Studies theta value sequences along multiples j·a, showing vanishing propagation,
nonnegative growth rate, quadratic height bounds in j, and a bound on the initial height,
assembling the shift height growth statement.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.D.DenseOrbitThetaLengthBounds

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Bound3 HeightFunctions MvPolynomial NumberField Height Module

namespace ShiftHeightGrowth

structure ThetaOrbitData (g N D : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  y : ℕ → LayeredIndex (Fin g) N → L
  siegelProof : CellAssignment Ω
  hMatchesClass : ∀ j, LatticeDescription i (y j) (trivialAbelianVariety N Ω (j • a))
  shiftConsistent_nsmul : IsZariskiDenseOrbit N D Ω fun j : ℕ => j • a

variable {g N D d : ℕ} {L : Type} [Field L]

theorem ThetaOrbitData.hEvalZero7 (o : ThetaOrbitData g N D L) (hN : Even N) (N₀ : N ≠ 0) {Q : MvPolynomial (LayeredIndex (Fin g) N) ℂ}
    {n m : ℕ} (hQ : Q.IsHomogeneous n) (hn : n ≤ m) (hm : m ≤ D)
    (z : ∀ j < thetaSectionDimBound g N m, eval (trivialAbelianVariety N o.Ω (j • o.a)) Q = 0) (x) : eval (trivialAbelianVariety N o.Ω x) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have := z 0 (Nat.succ_pos _)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le), eval_C] at this ⊢
    exact this
  · exact o.shiftConsistent_nsmul Q n (hn.trans hm) hQ ((isSection_eval_homogeneous o.siegelProof hN id hQ).vanish_all_multiples_of_initial o.siegelProof hN N₀ n₀
      fun j hj => z j (hj.trans_le (le_add_right (by gcongr)))) x

theorem ThetaOrbitData.zero_smul_eq_thetaNull (o : ThetaOrbitData g N D L) : trivialAbelianVariety N o.Ω ((0 : ℕ) • o.a) = thetaNullValue N o.Ω :=
  _root_.funext fun b => by simp [theta_const_eq_translate o.siegelProof, translateWitt, sym_zero_right, PiIExponential.ex_zero, thetaNullValue]

theorem ThetaOrbitData.shift_consistent_of_le (o : ThetaOrbitData g N D L) (hN : Even N) (N₀ : N ≠ 0) {m m' : ℕ} (hm : m ≤ m') (hD : m' ≤ D) :
    IsZariskiDenseOrbit N m o.Ω fun j : Fin (thetaSectionDimBound g N m') => j.1 • o.a :=
  fun _ _ hn hQ z => o.hEvalZero7 hN N₀ hQ (hn.trans hm) hD fun j hj => z ⟨j, hj⟩

theorem growth_rate_nonneg [NumberField L] {y : ℕ → LayeredIndex (Fin g) N → L} {η : ℝ} (h : HasQuadraticHeightGrowth y η) :
    0 ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, k, j₀⟩ := ((h ε hε).and (Filter.eventually_gt_atTop 0)).exists
  exact nonneg_of_mul_nonneg_left ((logHeight_nonneg _).trans k) (by positivity)

theorem ThetaOrbitData.logHeight_le_of_integral_bounded [NumberField L] (o : ThetaOrbitData g N D L) {η : ℝ} (h : HasQuadraticHeightGrowth o.y η) (N₀ : N ≠ 0)
    (hN : Even N) (j : ℕ) : logHeight (o.y j) ≤ η * j ^ 2 + logHeight (o.y 0) + 4 ^ g * finrank ℚ L := by
  have c₀ : (0 : ℝ) ≤ 4 ^ g * finrank ℚ L := by positivity
  rcases j.eq_zero_or_pos with rfl | j₀
  · simp
  have step (n : ℕ) := theta_logHeight_doubling_bound o.siegelProof N₀ hN (o.hMatchesClass n) (mul_smul 2 n o.a ▸ o.hMatchesClass (2 * n))
    (zero_smul ℕ o.a ▸ o.hMatchesClass 0)
  generalize (4 : ℝ) ^ g * finrank ℚ L = c at *
  have iterate (i : ℕ) : 4 ^ i * (logHeight (o.y j) - logHeight (o.y 0) - c) ≤
      logHeight (o.y (2 ^ i * j)) - logHeight (o.y 0) - c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      linarith [step (2 ^ i * j)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have j₁ : (0 : ℝ) < j ^ 2 := by positivity
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (h (ε / j ^ 2) (by positivity))
  have k := hn (2 ^ n * j) (n.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ j₀))
  rw [Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_left_comm, add_mul,
    div_mul_cancel₀ _ j₁.ne', show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at k
  have := le_of_mul_le_mul_left ((iterate n).trans (by linarith [logHeight_nonneg (o.y 0)] : _ ≤ 4 ^ n * (η * j ^ 2 + ε)))
    (by positivity)
  linarith

theorem ThetaOrbitData.logHeight_le_quadratic_orbit_bound [NumberField L] (o : ThetaOrbitData g N D L) {η : ℝ} (h : HasQuadraticHeightGrowth o.y η) (N₀ : N ≠ 0)
    (hN : Even N) (hd : finrank ℚ L ≤ d) {m : ℕ} (j : Fin m) :
    logHeight (o.y j) ≤ η * m ^ 2 + logHeight (o.y 0) + 4 ^ g * d := by
  have := growth_rate_nonneg h
  refine (o.logHeight_le_of_integral_bounded h N₀ hN j).trans ?_
  gcongr
  exact j.2.le

theorem ThetaOrbitData.exists_large_height_in_dense_orbit [NumberField L] (o : ThetaOrbitData g N D L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N)
    (hd : finrank ℚ L ≤ d) (H : ℕ) (hD : 1 + boundedListsTotalLength (3 ^ (H + d)) ≤ D) :
    ∃ j < thetaSectionDimBound g N (1 + boundedListsTotalLength (3 ^ (H + d))), H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := exists_finset_roots (boundedIntLists ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  rw [← hB] at hD ⊢
  by_contra! low
  obtain ⟨f, free⟩ := exists_independent_theta_coordinates o.siegelProof N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.hEvalZero7 hN N₀ hom.rename_isHomogeneous (m := 1 + boundedListsTotalLength B)
    (add_le_add_right ((Finset.card_eq_sum_ones Z).ge.trans card) 1) hD (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.hMatchesClass j
  obtain ⟨l, hl, l₀, root⟩ := exists_bounded_annihilating_list (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((mul_height_ratio_le (o.y j) (f u) (f none)).trans
      (hB ▸ mul_height_le_three_pow_of_log_height ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem ThetaOrbitData.lower_length_bound [NumberField L] {c : ℕ} (o : ThetaOrbitData g N D L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N)
    {η : ℝ} (hD : 1 + boundedListsTotalLength (3 ^ (1 + c * 2 + 4 ^ g * d + d)) ≤ D) (hd : finrank ℚ L ≤ d)
    (k : HasQuadraticHeightGrowth o.y η) (zero : logHeight (o.y 0) ≤ c * (η + 1)) :
    1 + logHeight (o.y 0) ≤ thetaSupportAdjustedBound g N d c * η := by
  obtain ⟨j, hj, high⟩ := o.exists_large_height_in_dense_orbit g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d) hD
  have low := o.logHeight_le_quadratic_orbit_bound k N₀ hN hd ⟨j, hj⟩
  have hNonneg52 := growth_rate_nonneg k
  unfold thetaSupportAdjustedBound
  generalize thetaSectionDimBound g N _ = m at hj low ⊢
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

theorem ThetaOrbitData.initial_height_le_sampling_bound [NumberField L] {e C : ℕ → ℕ → ℕ} (h : ∀ k ≤ d, MatrixHeightBound k (e k) (C k))
    (theta_height_bound : ThetaTangentHeightBound g N (thetaLogHeightComparisonBound g N)) (N₀ : N ≠ 0) (hN : Even N) (o : ThetaOrbitData g N D L) {η : ℝ}
    (hD : ((List.range (d + 1)).map fun k => thetaSamplingDegree (e k) g N (thetaSamplingHeightFactor g N d)).sum ≤ D)
    (hd : finrank ℚ L ≤ d) (k : HasQuadraticHeightGrowth o.y η) : logHeight (o.y 0) ≤ thetaSamplingSumBound e C g N d * (η + 1) := by
  have hS {k n} (hk : k ≤ d) (hn : n < bound (e k) (thetaHeightBoundInput g N (thetaSamplingHeightFactor g N d))) := (le_sum_map_range (C k) hn.le).trans
    (le_sum_map_range (fun k => ((List.range (bound (e k) (thetaHeightBoundInput g N (thetaSamplingHeightFactor g N d)) + 1)).map (C k)).sum) hk)
  have hW {k} (hk : k ≤ d) := le_sum_map_range (fun k => thetaSamplingDegree (e k) g N (thetaSamplingHeightFactor g N d)) hk
  have hr : thetaSamplingHeightFactor g N d = d * (thetaHeightMultiplier g N + fieldDegreeHeightOverhead d) + 1 := rfl
  unfold thetaSamplingSumBound
  generalize (List.map (fun k => thetaSamplingDegree (e k) g N _) _).sum = W at hW hD ⊢
  generalize (List.map (fun k => (List.map (C k) _).sum) _).sum = S at hS ⊢
  generalize thetaSamplingHeightFactor g N d = r at hS hW hr ⊢
  generalize thetaLogHeightComparisonBound g N = c at theta_height_bound ⊢
  have hNonneg52 := growth_rate_nonneg k
  have H₀ := logHeight_nonneg (o.y 0)
  have low := o.logHeight_le_quadratic_orbit_bound k N₀ hN hd (m := thetaSectionDimBound g N W)
  obtain ⟨F, _, _, f, x, hF, hFData, hx⟩ := exists_small_discr_field_of_heights hd (by positivity) low
  generalize fieldDegreeHeightOverhead d = A at hFData hr
  have rep (j) : LatticeDescription (o.i.comp f) (x j) (trivialAbelianVariety N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, hKappa, q⟩ := o.hMatchesClass j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero hKappa ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.shift_consistent_of_le hN N₀ (hW hF) hD).height_bound_of_dense
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ hF n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add hFData (Nat.cast_le.2 (hS hF hn))) theta_height_bound o.siegelProof N₀ hN rep (by positivity)
    (fun j => (hx j).2.1.trans (low j)) (o.zero_smul_eq_thetaNull ▸ rep ⟨0, Nat.succ_pos _⟩)
  have up := mul_le_mul_of_nonneg_left (hx ⟨0, Nat.succ_pos _⟩).2.2 (Nat.cast_nonneg (α := ℝ) r)
  have d₁ : (finrank ℚ F : ℝ) ≤ d := Nat.cast_le.2 hF
  replace this := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) d)
  generalize logHeight (x _) = H at this up
  generalize (thetaSectionDimBound g N W) = m at this ⊢
  generalize thetaHeightMultiplier g N = K at this hr
  subst hr
  push_cast at this up ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ d * ((d * (K + A) + 1) * c + K) by positivity),
    show (0 : ℝ) ≤ (d * (K + A) + 1) * (m ^ 2 + ((d * c + 4 ^ g + 1) * d + 1) * η) + d * S * η + m ^ 2 * η +
      (4 ^ g + 1) * d + d * A * d + d * K + 1 by positivity]

end ShiftHeightGrowth

theorem shift_height_growth : ShiftHeightGrowth := by
  intro e C g N d Ω a L _ _ i y η h g₀ hN four hFour hd hy k T
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hN).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
  let o : ShiftHeightGrowth.ThetaOrbitData g N (auxiliaryHeightSum e C g N d) L := ⟨Ω, a, i, y, hFour, hy, T⟩
  have zero := o.initial_height_le_sampling_bound (fun t _ => h t) (theta_tangent_height_bound hN four) N₀ even
    (by unfold auxiliaryHeightSum; exact Nat.le_add_right _ _) hd k
  refine ⟨o.lower_length_bound g₀ N₀ even (by unfold auxiliaryHeightSum; exact Nat.le_add_left _ _) hd k zero, fun j => ?_⟩
  refine (o.logHeight_le_of_integral_bounded k N₀ even j).trans ?_
  gcongr

end PeriodLatticeRealization.ConcreteEstimates
