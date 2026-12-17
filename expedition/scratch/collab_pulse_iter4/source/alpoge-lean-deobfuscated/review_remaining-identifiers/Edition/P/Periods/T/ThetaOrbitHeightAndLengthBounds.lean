/- Reading edition
Combines uniform height growth along dense theta orbits with quadratic upper estimates to
derive conditional lower length bounds with and without discriminant restrictions.
-/

import P.Periods.V.VanishingAlongMultiplesFromInitial
import P.Periods.T.ThetaSamplingAndHeightBounds
import P.Periods.T.ThetaDoublingHeightInequality
import P.Periods.D.DiscriminantBoundsForProjectiveDescent
import P.Periods.R.RootsOfUnityHeightRescaling
import P.Periods.C.CountingPeriodLatticesFromThetaHeights

namespace PeriodLatticeRealization

open Transcendence.K Bound3 HeightFunctions MvPolynomial NumberField Height Module

variable {g N d c : ℕ}

theorem exists_uniform_height_escape_index (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) (d H : ℕ) : ∃ m : ℕ, ∀ (L : Type) [Field L]
    [NumberField L] (o : DenseThetaOrbit g N L), finrank ℚ L ≤ d → ∃ j < m, H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, -, mem⟩ := exists_finset_roots (boundedIntLists ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  refine ⟨thetaSectionDimBound g N (1 + ∑ _t ∈ Z, 1), fun L _ _ o hd => by_contra fun low => ?_⟩
  push Not at low
  obtain ⟨f, free⟩ := exists_independent_theta_coordinates o.siegelProof N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.hEvalZero7 hN N₀ hom.rename_isHomogeneous le_rfl (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.hMatchesClass j
  obtain ⟨l, hl, l₀, root⟩ := exists_bounded_annihilating_list (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((mul_height_ratio_le (o.y j) (f u) (f none)).trans
      (hB ▸ mul_height_le_three_pow_of_log_height ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem lower_length_of_discr_log_bound (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) {s D : ℕ} (h : ThetaOriginHeightBound g N d c s) {P : ℤ → Prop}
    (hP : ∀ z, P z → s * Real.log |(z : ℝ)| ≤ D) : ∃ c, LogHeightBoundedByThetaHeight g N d c P := by
  obtain ⟨m, hm⟩ := exists_uniform_height_escape_index g₀ N₀ hN d (1 + c * (2 + D) + 4 ^ g * d)
  refine ⟨c + (1 + c * (1 + D)) * m ^ 2, fun L _ _ o η hd p k => ?_⟩
  have zero : logHeight (o.y 0) ≤ c * (η + 1 + D) := (h L o η hd k).trans (by gcongr; exact hP _ p)
  have hNonneg52 := k.nonneg2
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    obtain ⟨j, hj, high⟩ := hm L o hd
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    have : η * j ^ 2 ≤ η * m ^ 2 := by gcongr
    have : (4 : ℝ) ^ g * finrank ℚ L ≤ 4 ^ g * d := by gcongr
    push_cast at high
    linarith [k.logHeight_le_of_integral_bounded N₀ hN j]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c * (1 + D) by positivity)]

section
variable {L : Type} [Field L] (o : DenseThetaOrbit g N L)

theorem DenseThetaOrbit.zero_smul_eq_thetaNull : trivialAbelianVariety N o.Ω ((0 : ℕ) • o.a) = thetaNullValue N o.Ω := _root_.funext fun b => by
  simp [theta_const_eq_translate o.siegelProof, translateWitt, sym_zero_right, PiIExponential.ex_zero, thetaNullValue]

theorem DenseThetaOrbit.shiftConsistent_nsmul (hN : Even N) (N₀ : N ≠ 0) {k k' : ℕ} (hk : k ≤ k') :
    IsZariskiDenseOrbit N k o.Ω fun j : Fin (thetaSectionDimBound g N k') => j.1 • o.a :=
  fun _ _ hn hQ z => o.hEvalZero7 hN N₀ hQ (hn.trans hk) fun j hj => z ⟨j, hj⟩

variable {o} in
theorem DenseThetaOrbit.HasThetaHeightBound.logHeight_le_quadratic_orbit_bound [NumberField L] {η : ℝ} (h : o.HasThetaHeightBound η) (N₀ : N ≠ 0)
    (hN : Even N) (hd : finrank ℚ L ≤ d) {m : ℕ} (j : Fin m) :
    logHeight (o.y j) ≤ η * m ^ 2 + logHeight (o.y 0) + 4 ^ g * d := by
  have := h.nonneg2
  refine (h.logHeight_le_of_integral_bounded N₀ hN j).trans ?_
  gcongr
  exact j.2.le

end

theorem exists_uniform_bound7 (d : ℕ) (T : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ∃ S, ∀ k ≤ d, ∀ n < T k, C k n ≤ S :=
  ⟨_, fun k hk _ hn => (le_sum_map_range (C k) hn.le).trans
    (le_sum_map_range (fun k => ((List.range (T k + 1)).map (C k)).sum) hk)⟩

theorem exists_orbit_bound_with_discr (h : CenteredGaussianCombinations) (theta_height_bound : ThetaTangentHeightBound g N c) (N₀ : N ≠ 0) (hN : Even N) (d : ℕ) :
    ∃ c, ThetaOriginHeightBound g N d c 1 := by
  obtain ⟨e, C, h⟩ := h
  obtain ⟨S, hS⟩ := exists_uniform_bound7 d (fun _ => bound e (thetaHeightBoundInput g N (thetaHeightMultiplier g N + 1))) fun k n => C n k
  obtain ⟨m, hm⟩ : ∃ m, thetaSectionDimBound g N (thetaSamplingDegree e g N (thetaHeightMultiplier g N + 1)) = m := ⟨_, rfl⟩
  refine ⟨thetaHeightMultiplier g N * m ^ 2 + (thetaHeightMultiplier g N + 1) * (c + 4 ^ g + 1) * d + S, fun L _ _ o η hd k => ?_⟩
  have D₀ : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  have hNonneg52 := k.nonneg2
  have H₀ := logHeight_nonneg (o.y 0)
  have := (o.shiftConsistent_nsmul hN N₀ le_rfl).height_bound_of_dense (τ := S * (1 + Real.log |(discr L : ℝ)|))
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h n σ ν B β ρ a b L) (fun n hn => by gcongr; exact hS _ hd n hn) theta_height_bound o.siegelProof
    N₀ hN (fun j => o.hMatchesClass j) (by positivity) (k.logHeight_le_quadratic_orbit_bound N₀ hN hd) (o.zero_smul_eq_thetaNull ▸ o.hMatchesClass 0)
  have d₁ : (finrank ℚ L : ℝ) ≤ d := Nat.cast_le.2 hd
  rw [hm] at this
  generalize thetaHeightMultiplier g N = K at this ⊢
  generalize Real.log |(discr L : ℝ)| = D at this D₀ ⊢
  push_cast at this ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ (K + 1) * c + K by positivity),
    show (0 : ℝ) ≤ K * m ^ 2 * (1 + D) + (K + 1) * (c + 4 ^ g + 1) * d * (η + D) + S * η + (4 ^ g + 1) * d by
      positivity]

theorem exists_orbit_bound_without_discr (h : MatrixHeightBoundExists) (theta_height_bound : ThetaTangentHeightBound g N c) (N₀ : N ≠ 0) (hN : Even N) (d : ℕ) :
    ∃ c, ThetaOriginHeightBound g N d c 0 := by
  choose e C h using h
  obtain ⟨A, hA⟩ := exists_projective_descent_discr_bound d
  obtain ⟨r, hr⟩ : ∃ r, r = d * (thetaHeightMultiplier g N + A) + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ := exists_uniform_bound7 d (fun k => bound (e k) (thetaHeightBoundInput g N r)) C
  obtain ⟨W, hW⟩ := exists_uniform_bound7 d (fun _ => 1) fun k _ => thetaSamplingDegree (e k) g N r
  refine ⟨r * (thetaSectionDimBound g N W ^ 2 + (d * c + 4 ^ g + 1) * d + 1) + d * S, fun L _ _ o η hd k => ?_⟩
  have hNonneg52 := k.nonneg2
  have H₀ := logHeight_nonneg (o.y 0)
  have low := k.logHeight_le_quadratic_orbit_bound N₀ hN hd (m := thetaSectionDimBound g N W)
  obtain ⟨F, _, _, f, x, hF, hFLow, hx⟩ := hA L _ _ _ _ hd (by positivity) low
  have rep (j) : LatticeDescription (o.i.comp f) (x j) (trivialAbelianVariety N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, hKappa, q⟩ := o.hMatchesClass j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero hKappa ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.shiftConsistent_nsmul hN N₀ (hW _ hF 0 one_pos)).height_bound_of_dense
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add hFLow (Nat.cast_le.2 (hS _ hF n hn))) theta_height_bound o.siegelProof N₀ hN rep (by positivity)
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

theorem conditional_theta_length_bounds : ThetaOrbitHeightCriteria := by
  intro g N d g₀ hN four
  obtain ⟨c, -, hc⟩ := theta_height_bound
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hN).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
  refine ⟨fun h => (exists_orbit_bound_without_discr h (hc g N hN four) N₀ even d).elim fun _ k =>
    lower_length_of_discr_log_bound g₀ N₀ even k (D := 0) (by simp), fun h => ?_⟩
  obtain ⟨c', k⟩ := exists_orbit_bound_with_discr h (hc g N hN four) N₀ even d
  refine ⟨⟨c', k⟩, fun D => lower_length_of_discr_log_bound g₀ N₀ even k (D := D) fun z hz => ?_⟩
  rw [Nat.cast_one, one_mul, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 hz)

end PeriodLatticeRealization
