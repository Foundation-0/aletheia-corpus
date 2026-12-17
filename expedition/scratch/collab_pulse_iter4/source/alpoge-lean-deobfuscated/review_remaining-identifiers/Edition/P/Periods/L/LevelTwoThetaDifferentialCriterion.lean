/- Reading edition
Relates level-two theta values and derivatives to translated theta coordinates and uses
vanishing maximal minors to obtain a nonzero kernel vector.
-/

import P.Periods.P.PeriodLatticeClassificationPredicates
import P.Periods.T.ThetaRelationsAnnihilateJets
import P.Periods.T.ThetaHeightAtDivisionPoints
import P.Periods.S.SimultaneousThetaTorsionNonvanishing

namespace PeriodLatticeRealization

open Transcendence.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem mem_period_lattice_iff_shift {z : Fin g → ℂ} : z ∈ periodLattice3 Ω ↔ ∃ l, remaining_condition Ω (localShiftPoint l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      remaining_condition Ω (localShiftPoint (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [remaining_condition, localShiftPoint, hcLe2, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, hWitness⟩ => ⟨_, (e v).symm.trans hWitness⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem differentiable_thetaLevel_two (h : CellAssignment Ω) : Differentiable ℂ (thetaLevel 2 Ω) :=
  differentiableOn_univ.1 (analyticOnNhd_thetaLevel (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn

theorem theta_level_two_lattice_property (h : CellAssignment Ω) : IsProjectiveLatticeEmbedding (thetaLevel 2 Ω) (periodLattice3 Ω) := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  have e : ∀ a, thetaLevel 2 Ω (P a) = ex (-((2 : ℕ) ^ 2 * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a))) • scaledTranslatedThetaChar 2 Ω a := fun a => by
    rw [h.shifted_eq_exp_smul, smul_smul, ← ex_add2, neg_add_cancel, ex_zero2, one_smul, hP]
  refine ⟨differentiable_thetaLevel_two h, fun z => ?_, fun _ _ _ => h.eq_zero_of_fderiv_levelTwo_proportional, fun z w => ?_,
    P '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image P.continuous, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (ex_ne_zero2 _) (h.thetaTorsion_ne_zero even_two two_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [mem_period_lattice_iff_shift, e, e]
    constructor
    · rintro ⟨c, hc⟩
      rw [← eq_inv_smul_iff₀ (ex_ne_zero2 _), smul_smul, smul_smul] at hc
      obtain ⟨l, rfl⟩ := h.exists_lattice_of_levelTwo_proportional hc
      exact ⟨l, by rw [map_add, add_sub_cancel_left, hP]⟩
    · rintro ⟨l, hl⟩
      rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
      rw [← hl, h.thetaTorsion_add_lattice even_two, smul_smul]
      exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (ex_ne_zero2 _)]⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    refine ⟨P (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ⟨_, ?_, rfl⟩,
      mem_period_lattice_iff_shift.2 ⟨(fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      exact mem_closedBall_zero_iff.2 (max_le (hx _) (hx _))
    · rw [← hP, ← map_sub]
      congr 1
      ext i <;> simp [localShiftPoint]

theorem exists_scale_theta_level_two (h : CellAssignment Ω) (a : V (Fin g)) :
    ∃ c : ℂ, c ≠ 0 ∧ trivialAbelianVariety 2 Ω ((2 : ℝ) • a) = c • thetaLevel 2 Ω (remaining_condition Ω a) := by
  refine ⟨_, ex_ne_zero2 _, Eq.trans (funext fun b => ?_) (h.shifted_eq_exp_smul 2 a)⟩
  rw [theta_const_eq_translate h, Transcendence.K.scaledTranslatedThetaChar, Nat.cast_ofNat]

private theorem exists_kernel_of_maximal_minors_zero {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {A : Matrix α β ℂ}
    (h : ∀ I : β → α, (A.submatrix I id).det = 0) : ∃ v ≠ 0, A *ᵥ v = 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v hWitness => by_contra fun v0 => hn v v0 hWitness)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (h I)

private theorem theta_level_two_derivative_formula (h : CellAssignment Ω) (a : V (Fin g)) (b : LayeredIndex (Fin g) 2) (i : Fin g) :
    2 * Real.pi * Complex.I * jetMatrix 2 Ω a b (some i) = ex (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a) *
      (2 * Real.pi * Complex.I * a.1 i * thetaLevel 2 Ω ((2 : ℂ)⁻¹ • remaining_condition Ω a) b +
        fderiv ℂ (thetaLevel 2 Ω) ((2 : ℂ)⁻¹ • remaining_condition Ω a) (Pi.single i 2⁻¹) b) := by
  have d₁ := (hasDerivAt_theta_shift h (a + point2 b) i).const_mul (ex (sym (point2 b) a))
  have d₂ := (QuasiPeriodic.hasDerivAt_ex ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (a.1 i : ℂ))).const_add
    (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)))).fun_mul
      (hasDerivAt_pi.1 (hasDerivAt_line (differentiable_thetaLevel_two h) ((2 : ℂ)⁻¹ • remaining_condition Ω a) 0 (Pi.single i 2⁻¹)) b)
  have e := HasDerivAt.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) d₂
  · simp only [id, mul_zero, add_zero, zero_smul, mul_one] at e
    simp only [jetMatrix, of_apply]
    linear_combination e
  · have e₁ : ((2 : ℕ) : ℂ) • ((2 : ℂ)⁻¹ • remaining_condition Ω a + s • (Pi.single i 2⁻¹ : Fin g → ℂ) + 0) =
        remaining_condition Ω a + Pi.single i s := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have e₂ := dotProduct_periodMap_swap h.1 a (point2 b)
    simp only [thetaLevel, doubleLowerThreshold, id, mul_smul, e₁, ← tsum_mul_left, ← ex_add2]
    refine tsum_congr fun l => congrArg ex ?_
    rw [characteristic_quadratic_expand h.1 (a + point2 b) fun i => l i, sym_swap a (point2 b)]
    simp only [periodMap_add, Prod.fst_add, complexify_add, two_smul, dotProduct_add, add_dotProduct, dotProduct_single,
      Pi.add_apply, e₂, hcLe2]
    push_cast
    ring

theorem level_two_tangent_criterion (g : ℕ) : TangentDeterminantNonzero g 2 := by
  intro Ω h a h0
  obtain ⟨v, v0, hWitness⟩ := exists_kernel_of_maximal_minors_zero (A := jetMatrix 2 Ω a) (congrFun h0)
  set z : Fin g → ℂ := (2 : ℂ)⁻¹ • remaining_condition Ω a with hz
  set E : ℂ := ex (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a) with hE
  have hENeZero : E ≠ 0 := ex_ne_zero2 _
  have hn : ∀ b, jetMatrix 2 Ω a b none = E * thetaLevel 2 Ω z b := fun b => by
    have e := congrFun (h.shifted_eq_exp_smul 2 ((2 : ℝ)⁻¹ • a)) b
    rw [Transcendence.K.scaledTranslatedThetaChar, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, ← theta_const_eq_translate h, periodMap_smul, Prod.smul_fst,
      complexify_smul] at e
    rw [hz, hE]
    refine e.trans ?_
    push_cast
    rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hb : ∀ b, v none * (E * thetaLevel 2 Ω z b) + ∑ i, jetMatrix 2 Ω a b (some i) * v (some i) = 0 := fun b => by
    have e := congrFun hWitness b
    rwa [mulVec, dotProduct, Fintype.sum_option, hn, mul_comm] at e
  have ht : (fun i => v (some i) * 2⁻¹) = ∑ i, v (some i) • (Pi.single i 2⁻¹ : Fin g → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun i => v (some i) * 2⁻¹) = 0 := by
    refine h.eq_zero_of_fderiv_levelTwo_proportional (z := z) (c := -(2 * Real.pi * Complex.I * (v none + ∑ i, v (some i) * a.1 i))) ?_
    funext b
    refine mul_left_cancel₀ hENeZero ?_
    have e : E * ∑ i, v (some i) * fderiv ℂ (thetaLevel 2 Ω) z (Pi.single i 2⁻¹) b =
        2 * Real.pi * Complex.I * ∑ i, jetMatrix 2 Ω a b (some i) * v (some i) -
          2 * Real.pi * Complex.I * (E * thetaLevel 2 Ω z b) * ∑ i, v (some i) * a.1 i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -v (some i) * theta_level_two_derivative_formula h a b i
    rw [ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + 2 * Real.pi * Complex.I * hb b
  have h2 : ∀ i, v (some i) = 0 := fun i => by simpa using congrFun h1 i
  obtain ⟨b, hbNe⟩ := Function.ne_iff.1 ((theta_level_two_lattice_property h).ne_zero z)
  refine v0 (funext fun j => ?_)
  obtain _ | i := j
  · simpa [h2, hENeZero, show thetaLevel 2 Ω z b ≠ 0 from hbNe] using hb b
  · exact h2 i

end PeriodLatticeRealization
