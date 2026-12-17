/- Reading edition
Expresses theta series with characteristics as shifted Riemann theta values, proves theta
values never vanish simultaneously, their derivatives are linearly independent, and
homogeneous relations vanishing on torsion vanish everywhere.
-/

import P.Periods.S.SimultaneousThetaTorsionNonvanishing
import P.Periods.T.ThetaConstantsAsLineBundleSections
import P.AbelianHeights.P.ProjectiveThetaRigidityCriteria
import P.AbelianHeights.T.ThetaStructureRoadmapStatements

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ThetaNonvanishing3

open Complex Matrix Transcendence.K PeriodLatticeRealization MvPolynomial

variable {g : ℕ}

def charFirstVector (M : ℕ) (c : ThetaCharacteristic g M) : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / M

def charSecondVector (M : ℕ) (c : ThetaCharacteristic g M) : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M

theorem thetaSeries_eq_shifted {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (w : Fin g → ℂ)
    (c : ThetaCharacteristic g M) :
    thetaSeries M τ w c = ex (charFirstVector M c ⬝ᵥ τ *ᵥ charFirstVector M c +
      2 * (charFirstVector M c ⬝ᵥ (w + charSecondVector M c))) *
      doubleLowerThreshold τ (w + τ *ᵥ charFirstVector M c + charSecondVector M c) := by
  unfold thetaSeries doubleLowerThreshold
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← ex_add2]
  unfold ex
  set a := charFirstVector M c with ha
  set b := charSecondVector M c with hb
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (fun i => (n i : ℂ)) + a := rfl
  have hz : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + b := rfl
  simp only [hu, hz, two_nsmul, add_dotProduct, dotProduct_add, mulVec_add]
  rw [dotProduct_mulVec_symm hτ a (fun i => (n i : ℂ))]
  ring_nf

end ArithmeticCore.AbelianHeights2.ThetaNonvanishing3


noncomputable section

namespace ArithmeticCore.AbelianHeights2.ThetaNonvanishing3

open Complex Matrix Transcendence.K PeriodLatticeRealization MvPolynomial

variable {g : ℕ}

theorem branchWitness_fst_eq {M : ℕ} (c : ThetaCharacteristic g M) : hcLe2 (point2 (n := Fin g) c).1 = charFirstVector M c := by
  funext j; simp [hcLe2, point2, charFirstVector]

theorem branchWitness_snd_eq {M : ℕ} (c : ThetaCharacteristic g M) : hcLe2 (point2 (n := Fin g) c).2 = charSecondVector M c := by
  funext j; simp [hcLe2, point2, charSecondVector]

theorem remainingCondition_pointToModel {M : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M) :
    remaining_condition Ω (point2 c) = Ω *ᵥ charFirstVector M c + charSecondVector M c := by
  rw [remaining_condition, branchWitness_fst_eq, branchWitness_snd_eq]

theorem theta_level_eq_ex_mul_theta_series {m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (hPos22 : Ω.IsSymm) (z : Fin g → ℂ)
    (c : ThetaCharacteristic g m) :
    thetaLevel m Ω z c = ex (-(charFirstVector m c ⬝ᵥ charSecondVector m c)) *
      thetaSeries m Ω ((m : ℂ) • z) c := by
  rw [thetaSeries_eq_shifted hPos22, ← mul_assoc, ← ex_add2, thetaLevel, branchWitness_fst_eq, remainingCondition_pointToModel]
  congr 2
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring_nf
  · abel

theorem theta_value_eq_ex_mul_theta_series {N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (a : V (Fin g)) (c : ThetaCharacteristic g N) :
    trivialAbelianVariety N Ω a c = ex (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a - charFirstVector N c ⬝ᵥ charSecondVector N c) *
      thetaSeries N Ω (remaining_condition Ω a) c := by
  rw [theta_const_eq_translate h, thetaSeries_eq_shifted h.1, ← mul_assoc, ← ex_add2, translateWitt, thetaChar, ← mul_assoc, ← ex_add2]
  have hper : remaining_condition Ω (a + point2 c) = remaining_condition Ω a + Ω *ᵥ charFirstVector N c + charSecondVector N c := by
    simp only [remaining_condition, Prod.fst_add, Prod.snd_add, complexify_add2, mulVec_add, branchWitness_fst_eq, branchWitness_snd_eq]; abel
  have hs : ((sym (point2 c) a : ℝ) : ℂ) = hcLe2 (point2 (n := Fin g) c).1 ⬝ᵥ hcLe2 a.2 - hcLe2 (point2 (n := Fin g) c).2 ⬝ᵥ hcLe2 a.1 := by
    simp [sym, hcLe2, dotProduct]
  rw [hper]
  congr 1
  rw [Complex.ofReal_one, one_mul, hs, Prod.fst_add, complexify_add2, branchWitness_fst_eq, branchWitness_snd_eq]
  set x := charFirstVector N c
  set y := charSecondVector N c
  simp only [remaining_condition, add_dotProduct, dotProduct_add]
  rw [dotProduct_mulVec_symm h.1 (hcLe2 a.1) x, dotProduct_comm (hcLe2 a.1) y]
  ring_nf

end ArithmeticCore.AbelianHeights2.ThetaNonvanishing3


noncomputable section

namespace ArithmeticCore.AbelianHeights2.ThetaNonvanishing3

open Complex Matrix Transcendence.K PeriodLatticeRealization MvPolynomial

variable {g : ℕ}

theorem exists_point_with_condition {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (z : Fin g → ℂ) : ∃ a : V (Fin g), remaining_condition Ω a = z := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  exact ⟨P.symm z, by rw [← hP]; simp⟩

theorem theta_values_not_all_zero : EvenLevelThetaNonvanishing := by
  intro g N τ z hN hN2 hτ
  have h : CellAssignment τ := hτ
  obtain ⟨a, rfl⟩ := exists_point_with_condition h z
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero h (even_iff_two_dvd.2 hN2) hN.ne' a)
  intro e
  apply hc
  have e' := congrFun e c
  simp only [thetaVector, Pi.zero_apply] at e'
  rw [theta_value_eq_ex_mul_theta_series h, e', mul_zero, Pi.zero_apply]

theorem exists_level_two_theta_ne_zero : levelTwoThetaNonvanishing := by
  intro g τ hτ z
  exact Function.ne_iff.1 (theta_values_not_all_zero g 2 τ z two_pos dvd_rfl hτ)

def embedLevelTwoChar {N : ℕ} (hN : 0 < N) (c : ThetaCharacteristic g 2) : ThetaCharacteristic g N :=
  (fun j => ⟨N / 2 * (c.1 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.1 j).isLt))
      (by omega)⟩,
    fun j => ⟨N / 2 * (c.2 j : ℕ), lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (c.2 j).isLt))
      (by omega)⟩)

theorem thetaSeries_embedLevelTwo {N : ℕ} (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : ThetaCharacteristic g 2) : thetaSeries N τ w (embedLevelTwoChar hN c) = thetaSeries 2 τ w c := by
  have key : ∀ x : ℕ, ((N / 2 * x : ℕ) : ℂ) / N = (x : ℂ) / 2 := by
    intro x
    obtain ⟨k, rfl⟩ := hN2
    have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [show 2 * k / 2 = k by omega]
    push_cast
    field_simp
  simp only [thetaSeries, embedLevelTwoChar, key]
  norm_num

end ArithmeticCore.AbelianHeights2.ThetaNonvanishing3


noncomputable section

namespace ArithmeticCore.AbelianHeights2.ThetaNonvanishing3

open Complex Matrix Transcendence.K PeriodLatticeRealization MvPolynomial

variable {g : ℕ}

theorem theta_derivatives_linearIndependent : EvenLevelThetaFirstJetIndependence := by
  intro g N τ z hN hN2 hτ
  have h : CellAssignment τ := hτ
  have hThetaDiff : Differentiable ℂ (thetaLevel 2 τ) := differentiableOn_univ.1
    (analyticOnNhd_thetaLevel (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => τ) (z := fun z => z)
      (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn
  have e2 : ∀ (c : ThetaCharacteristic g 2) (w : Fin g → ℂ), thetaSeries 2 τ w c =
      ex (charFirstVector 2 c ⬝ᵥ charSecondVector 2 c) * thetaLevel 2 τ ((2 : ℂ)⁻¹ • w) c := by
    intro c w
    rw [theta_level_eq_ex_mul_theta_series h.1, ← mul_assoc, ← ex_add2, smul_smul]
    norm_num [ex]
  set D := fderiv ℂ (thetaLevel 2 τ) ((2 : ℂ)⁻¹ • z) with hDDef
  have hd : ∀ (c : ThetaCharacteristic g 2) (v : Fin g → ℂ),
      fderiv ℂ (fun w => thetaSeries N τ w (embedLevelTwoChar hN c)) z v =
        ex (charFirstVector 2 c ⬝ᵥ charSecondVector 2 c) * D ((2 : ℂ)⁻¹ • v) c := by
    intro c v
    have hf : (fun w => thetaSeries N τ w (embedLevelTwoChar hN c)) = fun w =>
        ex (charFirstVector 2 c ⬝ᵥ charSecondVector 2 c) * thetaLevel 2 τ ((2 : ℂ)⁻¹ • w) c := by
      funext w; rw [thetaSeries_embedLevelTwo hN hN2, e2]
    have hi : HasFDerivAt (fun w : Fin g → ℂ => (2 : ℂ)⁻¹ • w) ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _) z :=
      ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ (Fin g → ℂ)).hasFDerivAt
    have hD : HasFDerivAt (fun w => thetaLevel 2 τ ((2 : ℂ)⁻¹ • w)) (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)) z :=
      (hThetaDiff _).hasFDerivAt.comp z hi
    have hc : HasFDerivAt (fun w => ex (charFirstVector 2 c ⬝ᵥ charSecondVector 2 c) *
        thetaLevel 2 τ ((2 : ℂ)⁻¹ • w) c) (ex (charFirstVector 2 c ⬝ᵥ charSecondVector 2 c) •
          ((ContinuousLinearMap.proj c).comp (D.comp ((2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ _)))) z :=
      ((ContinuousLinearMap.proj c).hasFDerivAt.comp z hD).const_mul _
    rw [hf, hc.fderiv]
    simp
  rw [Fintype.linearIndependent_iff]
  intro l hl
  set t : Fin g → ℂ := (2 : ℂ)⁻¹ • fun j => l (some j) with ht
  have hDExpand : ∀ c : ThetaCharacteristic g 2, D t c = ∑ j, l (some j) * D ((2 : ℂ)⁻¹ • Pi.single j 1) c := by
    intro c
    have : t = ∑ j, l (some j) • ((2 : ℂ)⁻¹ • (Pi.single j 1 : Fin g → ℂ)) := by
      rw [ht]; funext i; simp [Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [this, map_sum]
    simp [Finset.sum_apply]
  have key : ∀ c : ThetaCharacteristic g 2, l none * thetaLevel 2 τ ((2 : ℂ)⁻¹ • z) c + D t c = 0 := by
    intro c
    have e := congrFun hl (embedLevelTwoChar hN c)
    simp only [Fintype.sum_option, Option.elim, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      thetaVector, Pi.zero_apply] at e
    rw [thetaSeries_embedLevelTwo hN hN2, e2] at e
    simp only [hd] at e
    rw [hDExpand]
    have hDotNe := ex_ne_zero2 (charFirstVector 2 c ⬝ᵥ charSecondVector 2 c)
    apply mul_left_cancel₀ hDotNe
    rw [mul_zero, ← e, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have hDtEq : D t = (-l none) • thetaLevel 2 τ ((2 : ℂ)⁻¹ • z) := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination key c
  have t0 : t = 0 := h.eq_zero_of_fderiv_levelTwo_proportional hDtEq
  have hs : ∀ j, l (some j) = 0 := by
    intro j
    have := congrFun t0 j
    simpa [ht] using this
  have hnone : l none = 0 := by
    have e := hl
    simp only [Fintype.sum_option, Option.elim, hs, zero_smul, Finset.sum_const_zero, add_zero] at e
    exact (smul_eq_zero.1 e).resolve_right (theta_values_not_all_zero g N τ z hN hN2 hτ)
  intro s
  cases s with
  | none => exact hnone
  | some j => exact hs j

end ArithmeticCore.AbelianHeights2.ThetaNonvanishing3


noncomputable section

namespace ArithmeticCore.AbelianHeights2.ThetaNonvanishing3

open Complex Matrix Transcendence.K PeriodLatticeRealization MvPolynomial

variable {g : ℕ}

theorem eval_smul_of_is_homogeneous15 {ι : Type} {G : MvPolynomial ι ℂ} {k : ℕ} (hG : G.IsHomogeneous k) (r : ℂ)
    (x : ι → ℂ) : eval (r • x) G = r ^ k * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegSum : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.1 hd)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegSum]
  ring

theorem remainingCondition_torsion (Ω : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    remaining_condition Ω (scaledShiftPoint M l) = scaledPeriodVector Ω M l.1 l.2 := by
  funext i
  simp [remaining_condition, scaledShiftPoint, localShiftPoint, hcLe2, scaledPeriodVector, periodVector2, mulVec, dotProduct, Finset.mul_sum, mul_add]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem homogeneous_vanishing_on_torsion : EvenLevelThetaTorsionSampling := by
  intro g N k hN hN2 hk
  refine ⟨N * k.factorial, Nat.mul_pos hN (Nat.factorial_pos k), fun τ G hτ hG hGBound z => ?_⟩
  have h : CellAssignment τ := hτ
  by_contra hz
  set G' : MvPolynomial (ThetaCharacteristic g N) ℂ :=
    bind₁ (fun c => C (ex (charFirstVector N c ⬝ᵥ charSecondVector N c)) * X c) G with hDegreeEq9
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (charFirstVector N c ⬝ᵥ charSecondVector N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (trivialAbelianVariety N τ a) G' =
      ex (hcLe2 a.1 ⬝ᵥ remaining_condition τ a) ^ k * eval (thetaVector N τ (remaining_condition τ a)) G := by
    intro a
    rw [← eval_smul_of_is_homogeneous15 hG, hDegreeEq9]
    change eval₂Hom (RingHom.id ℂ) (trivialAbelianVariety N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (trivialAbelianVariety N τ a)
      (C (ex (charFirstVector N c ⬝ᵥ charSecondVector N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, thetaVector, theta_value_eq_ex_mul_theta_series h,
      ← mul_assoc, ← ex_add2]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := exists_point_with_condition h z
  set H : MvPolynomial (Fin 1 × LayeredIndex (Fin g) N) ℂ := rename (fun c : ThetaCharacteristic g N => ((0 : Fin 1), c)) G'
    with hHDef
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × LayeredIndex (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := simultaneous_torsion_nonvanishing g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' hSingletonMem
      rw [Finset.mem_singleton] at hSingletonMem
      subst hSingletonMem
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [hHDef, eval_rename]
      change eval (trivialAbelianVariety N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (ex_ne_zero2 _)) hz)
  have hEvalH := hl H (Finset.mem_singleton_self _)
  rw [hHDef, eval_rename] at hEvalH
  change eval (trivialAbelianVariety N τ (scaledShiftPoint (N * k.factorial) (l 0))) G' ≠ 0 at hEvalH
  rw [ev, remainingCondition_torsion, hGBound, mul_zero] at hEvalH
  exact hEvalH rfl

end ArithmeticCore.AbelianHeights2.ThetaNonvanishing3
