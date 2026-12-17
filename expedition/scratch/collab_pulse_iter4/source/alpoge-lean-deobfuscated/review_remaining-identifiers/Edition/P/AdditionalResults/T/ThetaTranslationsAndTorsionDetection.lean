/- Reading edition
Establishes theta translation identities, detection of even weight forms by torsion
values, and analytic and projective properties of level two theta coordinates.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.T.ThetaGrowthAndLatticeConditions
import P.AdditionalResults.V.VanishingOfHomogeneousPolynomialsOnCones
import P.AdditionalResults.L.LevelTwoThetaNondegeneracy

namespace Model4.H

open Matrix Complex Filter Topology Transcendence.K Transcendence.K.PiIExponential
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω Ω' : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem isHolomorphicAtIdentity_mul2 {k k' : ℝ} {F G : V ν → ℂ} (h : IsHolomorphicAtIdentity Ω k F) (h' : IsHolomorphicAtIdentity Ω k' G) :
    IsHolomorphicAtIdentity Ω (k + k') (F * G) := by
  obtain ⟨f, f1, f2⟩ := h
  obtain ⟨g, g1, g2⟩ := h'
  exact ⟨f * g, f1.mul g1, fun a => by
    simp only [Pi.mul_apply, f2, g2, ofReal_add, add_mul, ex_add]; ring⟩

theorem translate_commute_up_to_phase (a b : V ν) (F) : translateWitt 1 a (translateWitt 1 b F) = ex (2 * sym b a) • translateWitt 1 b (translateWitt 1 a F) := by
  rw [translate_translate2, translate_translate2, smul_smul, ← ex_add, sym_antisymm a, add_comm a]
  congr 2
  push_cast
  ring

theorem exists_smul_theta_of_invariant {K : ℕ} (s : CellAssignment Ω) (K0 : K ≠ 0) (e : Even K) {F : V ν → ℂ} (h₂ : IsHolomorphicAtIdentity Ω K F)
    (h₃ : ∀ l, translateWitt K (localShiftPoint l) F = F) {G} (hG : G = fun y : V ν => F (y.1, (K : ℝ)⁻¹ • y.2)) :
    CellAssignment ((K : ℂ) • Ω) ∧ ∀ b : LayeredIndex ν K, ∃ c : ℂ, P b G = c • translateWitt 1 (point2 b) (thetaChar ((K : ℂ) • Ω)) ∧
      (P b G ≠ 0 → b.2 = fun _ => ⟨0, K0.bot_lt⟩) := by
  have := NeZero.mk K0
  have hK6 : (K : ℝ) ≠ 0 := NeZero.ne _
  have hKNe : (K : ℂ) ≠ 0 := NeZero.ne _
  have s' : CellAssignment ((K : ℂ) • Ω) := ⟨s.1.smul _, by
    convert s.2.smul (a := (K : ℝ)) (by positivity) using 1
    ext
    simp⟩
  have t : ∀ l : (ν → ℤ) × (ν → ℤ), translateWitt 1 (localShiftPoint (l.1, (K : ℤ) • l.2)) G = G := fun l => funext fun y => by
    have := congrFun (h₃ l) (y.1, (K : ℝ)⁻¹ • y.2)
    rw [hG]
    convert this using 1
    simp only [translateWitt]
    congr 2
    · simp only [sym, localShiftPoint, dotProduct, Pi.smul_apply, smul_eq_mul, ← ofReal_mul, mul_sub,
        Finset.mul_sum]
      congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> push_cast <;> field_simp
    · ext i <;> simp [localShiftPoint, mul_add, hK6]
  have g : IsHolomorphicAtIdentity ((K : ℂ) • Ω) 1 G := by
    obtain ⟨f, f₁, f₂⟩ := h₂
    refine ⟨fun z => f ((K : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun y => ?_⟩
    have : remaining_condition ((K : ℂ) • Ω) y = (K : ℂ) • remaining_condition Ω (y.1, (K : ℝ)⁻¹ • y.2) := by
      simp [remaining_condition, complexify_smul, smul_mulVec, smul_smul, hKNe]
    simp only [hG, f₂, this, inv_smul_smul₀ hKNe, dotProduct_smul, smul_eq_mul, ofReal_one, one_mul,
      ofReal_natCast]
  refine ⟨s', fun b => (projection_eq_smul_translate_theta s' e g (fun l => ?_) b).imp fun c hc => ⟨hc, fun ne => funext fun i => ?_⟩⟩
  · convert t ((K : ℤ) • l.1, l.2) using 2
    ext <;> simp [localShiftPoint]
  have p := t (Pi.single i 2, 0)
  rw [smul_zero] at p
  have q : translateWitt 1 (localShiftPoint (Pi.single i 2, 0)) (P b G) = P b G := by
    rw [P, translate_finset_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S, translate_smul, translate_smul, translate_commute_up_to_phase, p, sym_latticePoint, ofReal_intCast, ex_two_mul_int, one_smul]
  have p' := t (Pi.single i 1, 0)
  rw [smul_zero] at p'
  have q' : translateWitt 1 (localShiftPoint (Pi.single i 1, 0)) (P b G) = P b G := by
    rw [P, translate_finset_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [S, translate_smul, translate_smul, translate_commute_up_to_phase, p', sym_latticePoint, ofReal_intCast, ex_two_mul_int, one_smul]
  conv_lhs at q' => rw [hc, translate_smul, translate_commute_up_to_phase, s'.translate_lattice_thetaChar, dotProduct_zero, zpow_zero, one_smul,
    smul_comm, ← hc]
  obtain ⟨j, hj⟩ := exists_int_of_ex_two_mul (r := sym (point2 b) (localShiftPoint (Pi.single i 1, 0))) (by
    push_cast
    exact smul_left_injective ℂ ne (q'.trans (one_smul _ _).symm))
  rw [latticePoint_single_fst] at hj
  simp only [sym, point2, dotProduct_zero, dotProduct_single, mul_one, zero_sub] at hj
  have : ((b.2 i : ℕ) : ℤ) = K * -j := by
    field_simp at hj
    exact_mod_cast (by push_cast; linear_combination -hj : ((b.2 i : ℕ) : ℝ) = K * (-j : ℤ))
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, this⟩) (b.2 i).2)

theorem exists_even_form_ne_zero_at_zero (s : CellAssignment Ω) (k : ℕ) : ∃ F, IsHolomorphicAtIdentity Ω (2 * k : ℕ) F ∧
    (∀ l, translateWitt (2 * k : ℕ) (localShiftPoint l) F = F) ∧ F 0 ≠ 0 := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 s.thetaChar_ne_zero
  induction k with
  | zero => exact ⟨1, ⟨1, differentiable_const _, by simp [ex_zero]⟩,
      fun l => funext fun a => by simp [translateWitt, ex_zero], one_ne_zero⟩
  | succ k ih =>
    obtain ⟨F, a, b, c⟩ := ih
    refine ⟨F * (translateWitt 1 u (thetaChar Ω) * translateWitt 1 (-u) (thetaChar Ω)), ?_, fun l => funext fun y => ?_, ?_⟩
    · convert isHolomorphicAtIdentity_mul2 a (isHolomorphicAtIdentity_mul2 (s.holomorphic.translateWitt s u) (s.holomorphic.translateWitt s (-u))) using 1
      push_cast
      ring
    · have e₁ := congrFun (translate_commute_up_to_phase (localShiftPoint l) u (thetaChar Ω)) y
      have e₂ := congrFun (translate_commute_up_to_phase (localShiftPoint l) (-u) (thetaChar Ω)) y
      have e₃ := congrFun (b l) y
      rw [s.translate_lattice_thetaChar, translate_smul, smul_smul, Pi.smul_apply, smul_eq_mul, translateWitt] at e₁ e₂
      rw [translateWitt] at e₃
      have e₄ : ex (2 * sym u (localShiftPoint l)) * ex (2 * sym (-u) (localShiftPoint l)) = 1 := by
        rw [← ex_add, sym_neg_left, ← ex_zero]
        congr 1
        push_cast
        ring
      rw [translateWitt, show (((2 * (k + 1) : ℕ) : ℝ) : ℂ) * sym (localShiftPoint l) y = ((2 * k : ℕ) : ℝ) * sym (localShiftPoint l) y +
        (((1 : ℝ) : ℂ) * sym (localShiftPoint l) y + (1 : ℝ) * sym (localShiftPoint l) y) by push_cast; ring, ex_add, ex_add]
      simp only [Pi.mul_apply]
      rw [mul_mul_mul_comm, mul_mul_mul_comm (ex _) (ex _), e₁, e₂, e₃, mul_mul_mul_comm,
        mul_mul_mul_comm (ex _), e₄, neg_one_zpow_mul_self, one_mul, one_mul]
    · simpa [translateWitt, c, ex_ne_zero, thetaChar_neg] using hu

theorem eq_zero_of_vanish_on_torsion (s : CellAssignment Ω) {k m : ℕ} (h₀ : m ≠ 0) (h₁ : 2 * k ∣ m) {F : V ν → ℂ}
    (h₂ : IsHolomorphicAtIdentity Ω (2 * k : ℕ) F) (h₃ : ∀ l, translateWitt (2 * k : ℕ) (localShiftPoint l) F = F)
    (h₄ : ∀ a, IsTorsionOfOrder m a → F a = 0) : F = 0 := by
  obtain ⟨H, a₁, a₂, a₃⟩ := exists_even_form_ne_zero_at_zero s k
  obtain ⟨d, rfl⟩ := h₁
  have e := even_two_mul k
  generalize 2 * k = K at *
  have K0 := left_ne_zero_of_mul h₀
  have := NeZero.mk K0
  have hK6 : (K : ℝ) ≠ 0 := NeZero.ne _
  have c0 : (Fintype.card (LayeredIndex ν K) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  by_contra ne
  obtain ⟨G, hG⟩ : ∃ G, G = fun y : V ν => F (y.1, (K : ℝ)⁻¹ • y.2) := ⟨_, rfl⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_projections_eq_card_smul (m := K) (F := G)).trans_ne (smul_ne_zero c0 fun z => ne (funext fun y => by
      simpa [hG, hK6] using congrFun z (y.1, (K : ℝ) • y.2))))
  obtain ⟨c, p, q⟩ := (exists_smul_theta_of_invariant s K0 e h₂ h₃ hG).2 b
  have z : ∀ b' : LayeredIndex ν K, (b'.2 = fun _ => ⟨0, K0.bot_lt⟩) → thetaChar ((K : ℂ) • Ω) (point2 b') = 0 :=
    fun b' q' => by
      have := congrFun p (point2 b' - point2 b)
      rw [P, Finset.sum_apply, Finset.sum_eq_zero fun x _ => by
        rw [Pi.smul_apply, S, Pi.smul_apply, translateWitt, hG]
        beta_reduce
        rw [h₄ _ ⟨h₀, (fun i => d * ((b'.1 i : ℕ) - (b.1 i : ℕ) + K * (x.1 i : ℕ)),
          fun i => d * (x.2 i : ℕ)), by
            ext i <;> simp [point2, localShiftPoint, up, q', q hb] <;> field_simp⟩]
        simp, Pi.smul_apply, translateWitt, sub_add_cancel, smul_eq_mul, eq_comm] at this
      simpa [ex_ne_zero, show c ≠ 0 from fun z => hb (by rw [p, z, zero_smul])] using this
  have := congrFun (sum_projections_eq_card_smul (m := K) (F := fun y : V ν => H (y.1, (K : ℝ)⁻¹ • y.2))) 0
  rw [Finset.sum_apply, Finset.sum_eq_zero fun b' _ => by
    obtain ⟨c', p', q'⟩ := (exists_smul_theta_of_invariant s K0 e a₁ a₂ rfl).2 b'
    by_contra n
    exact n (by rw [p', Pi.smul_apply, translateWitt, zero_add, z b' (q' fun w => n (congrFun w 0))]; simp)] at this
  exact mul_ne_zero c0 a₃ (by simpa using! this.symm)

theorem analyticOnNhd_theta_level_two (s : CellAssignment Ω) : AnalyticOnNhd ℂ (thetaLevel 2 Ω) Set.univ :=
  analyticOnNhd_thetaLevel (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
    differentiableOn_id (fun _ _ => s) 2

theorem theta_level_two_eq_smul_coords (s : CellAssignment Ω) (a : V ν) : ∃ c : ℂ, c ≠ 0 ∧ thetaLevel 2 Ω (remaining_condition Ω a) = c • scaledTranslatedThetaChar 2 Ω a :=
  ⟨_, inv_ne_zero (ex_ne_zero _), by rw [s.shifted_eq_exp_smul, inv_smul_smul₀ (ex_ne_zero _)]⟩

theorem theta_level_two_ne_zero (s : CellAssignment Ω) (z) : thetaLevel 2 Ω z ≠ 0 := by
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨c, p, q⟩ := theta_level_two_eq_smul_coords s a
  rw [hP, q]
  exact smul_ne_zero p (s.thetaTorsion_ne_zero even_two two_ne_zero a)

theorem exists_smul_theta_eq_iff (s : CellAssignment Ω) {z w} :
    (∃ c : ℂ, thetaLevel 2 Ω z = c • thetaLevel 2 Ω w) ↔ ∃ l, z = w + remaining_condition Ω (localShiftPoint l) := by
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨b, rfl⟩ := P.surjective w
  obtain ⟨c, p, q⟩ := theta_level_two_eq_smul_coords s a
  obtain ⟨c', p', q'⟩ := theta_level_two_eq_smul_coords s b
  rw [hP, q, q']
  refine ⟨fun ⟨x, e⟩ => (s.exists_lattice_of_levelTwo_proportional (c := c⁻¹ * (x * c')) (by
    rw [mul_smul, mul_smul, ← e, inv_smul_smul₀ p])).imp fun l e => by rw [e, periodMap_add],
    fun ⟨l, e⟩ => ?_⟩
  rw [← periodMap_add, ← hP] at e
  exact ⟨_, by rw [P.injective e, s.thetaTorsion_add_lattice even_two, smul_smul, smul_smul, inv_mul_cancel_right₀ p']⟩

theorem exists_compact_period_cover (s : CellAssignment Ω) : ∃ K, IsCompact K ∧ ∀ z, ∃ x ∈ K, ∃ l, z = x + remaining_condition Ω (localShiftPoint l) := by
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  refine ⟨P '' Metric.closedBall 0 1, (isCompact_closedBall _ _).image P.continuous, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  refine ⟨_, ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_, rfl⟩,
    (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩
  · rw [← hP, ← map_add]
    congr 1
    ext i <;> simp [localShiftPoint]

theorem homogeneous_eval_theta_form (s : CellAssignment Ω) {d : ℕ} {Q : MvPolynomial (LayeredIndex ν 2) ℂ} (h : Q.IsHomogeneous d) :
    IsHolomorphicAtIdentity Ω (2 * (2 * d) : ℕ) (fun a => MvPolynomial.eval (scaledTranslatedThetaChar 2 Ω a) Q) ∧ ∀ l,
      translateWitt (2 * (2 * d) : ℕ) (localShiftPoint l) (fun a => MvPolynomial.eval (scaledTranslatedThetaChar 2 Ω a) Q) =
        fun a => MvPolynomial.eval (scaledTranslatedThetaChar 2 Ω a) Q := by
  have p : ∀ t : ℂ, ex t ^ d = ex (d * t) := fun t => by rw [ex, ex, ← exp_nat_mul, mul_left_comm]
  refine ⟨⟨fun z => MvPolynomial.eval (thetaLevel 2 Ω z) Q, fun z => ?_, fun a => ?_⟩,
    fun l => funext fun a => ?_⟩
  · exact (AnalyticAt.aeval_mvPolynomial (fun i => analyticAt_pi_iff.1 (analyticOnNhd_theta_level_two s z trivial) i)
      Q).differentiableAt
  · beta_reduce
    rw [s.shifted_eq_exp_smul, CellAssignment.eval_smul_of_isHomogeneous2 h, p]
    congr 2
    push_cast
    ring
  · rw [translateWitt, s.thetaTorsion_add_lattice even_two, CellAssignment.eval_smul_of_isHomogeneous2 h, p, ← mul_assoc, ← ex_add, sym_antisymm a]
    convert one_mul _
    rw [← ex_zero]
    congr 1
    push_cast
    ring

end Model4.H
