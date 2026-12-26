/- Reading edition
Indexes the coordinates of a level by an option type, defines the associated truncated
scales and integer forms, and derives a uniform constant making adapted configurations
move the local invariant by a controlled amount.
-/

module
public import P.ZeroEstimates.T.TowerConstantsTruncationStepProperties
public import P.ZeroEstimates.A.AdmissibleScaleHypotheses
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.L.LevelDataIndependenceAndModApprox
public import P.ZeroEstimates.L.LevelDigitCoordinateNondegeneracy

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace LevelData
variable (L : LevelData)

def levelIndex4 (k : ℕ) : Option (Fin k ⊕ Fin (L.n - k)) → ℕ
  | none => k
  | some (.inl a) => a
  | some (.inr b) => k + 1 + b

def levelProfiles {g : ExtendedGridPoint} {Lp : ℕ} (t : TowerConstants2 g Lp) (k : ℕ) : Option (Fin k ⊕ Fin (L.n - k)) → ℕ → ℝ → ℝ≥0 :=
  fun α => (t.trunc (L.n - L.levelIndex4 k α)).toBoundedStep

def largeCoordinateFamily (k : ℕ) (v : SampleDomain → ℤ) : Option (Fin k ⊕ Fin (L.n - k)) → SampleDomain → ℤ :=
  fun α => α.elim v fun β => L.largeCoordinates k (L.levelIndex4 k (some β))

def smallCoordinateFamily (c : ℤ) (k : ℕ) (v : SampleDomain → ℤ) : Option (Fin k ⊕ Fin (L.n - k)) → SampleDomain → ℤ :=
  fun α => α.elim v fun β => L.smallCoordinates c k (L.levelIndex4 k (some β))


private theorem largeCoordinateFamily_eq_lifts (k : ℕ) (hk : k < L.n) (v : SampleDomain → ℤ) :
    L.largeCoordinateFamily k v = fun α => α.elim v fun β => lift2 (LiftCoords.splitValues L k β) := by
  funext α
  rcases α with _ | a | b
  · rfl
  · exact (LiftCoords.integerLift_splitValues L k hk (.inl a)).symm
  · exact (LiftCoords.integerLift_splitValues L k hk (.inr b)).symm

private theorem smallCoordinateFamily_eq_lifts {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) (hk : k < L.n) (v : SampleDomain → ℤ) :
    L.smallCoordinateFamily c k v = fun α => α.elim v fun β => lift2 (LiftCoords.cutValues L c k β) := by
  funext α
  rcases α with _ | a | b
  · rfl
  · exact (LiftCoords.integerLift_cutValues L hc k hk (.inl a)).symm
  · exact (LiftCoords.integerLift_cutValues L hc k hk (.inr b)).symm

theorem exists_level_perturbation_bound (hR : PerturbationDistanceBound) : ∃ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (Lp : ℕ) (t : TowerConstants2 g Lp)
    (L : LevelData) (G₀ e₀ ε₀ : ℝ), L.AdmissibleScale c sc g t G₀ e₀ ε₀ → ∀ k < L.n,
    (∀ x x' : w.A.M.F, w.IsGoodCombinedPoint sc (L.levelProfiles t k) (L.largeCoordinateFamily k (lift2 (L.X k))) x →
      w.IsGoodCombinedPoint sc (L.levelProfiles t k) (L.largeCoordinateFamily k (L.largeRecursionAtLevel k)) x' →
      dist ((w.A.pl L.q₀).nu2 (g.β.toNNReal • x')) ((w.A.pl L.q₀).nu2 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
    ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
    ∀ x x' : w.A.M.F, w.IsGoodCombinedPoint sc (L.levelProfiles t k) (L.smallCoordinateFamily c' k (lift2 (L.X k))) x →
      w.IsGoodCombinedPoint sc (L.levelProfiles t k) (L.smallCoordinateFamily c' k (L.small (L.scaledTop c') k)) x' →
      dist ((w.A.pl L.q₀).nu2 (g.β.toNNReal • x')) ((w.A.pl L.q₀).nu2 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨c₀, H⟩ := hR
  refine ⟨c₀, fun w sc g Lp t L G₀ e₀ ε₀ hF k hk => ?_⟩
  have hq : ∀ e, NeZero ((L.q₀ : ℕ) ^ e) := LiftCoords.neZero_base_pow L
  have hτ := sc.tauPos
  have hT := sc.hundred_le_T
  obtain ⟨zeroIndex, hj0⟩ : ∃ j : Fin (L.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨l, hStartBound, hBlockSpec⟩ := t.trunc_succ_increment_on_interval (r := L.n - k) (by omega) (by rw [hF.n_eq]; omega)
  have e1 : L.n - L.levelIndex4 k (some (.inr zeroIndex)) = L.n - k - 1 := by simp only [levelIndex4, hj0]; omega
  have hw1 : ∀ i, l ≤ i → i < l + Lp → (t.trunc (L.n - L.levelIndex4 k none)).f i =
      (t.trunc (L.n - L.levelIndex4 k (some (.inr zeroIndex)))).f i + 1 := by
    rw [e1]
    exact hStartBound
  have hEqOutsideBlock : ∀ i, (i < l ∨ l + Lp ≤ i) → (t.trunc (L.n - L.levelIndex4 k none)).f i =
      (t.trunc (L.n - L.levelIndex4 k (some (.inr zeroIndex)))).f i := by
    rw [e1]
    exact hBlockSpec
  have hf : ∀ (α : Option (Fin k ⊕ Fin (L.n - k))) i, (t.trunc (L.n - L.levelIndex4 k α)).f i ≤ sc.n :=
    fun α i => (t.trunc_apply_le_level _ i).trans ((Nat.sub_le _ _).trans hF.scaled_linear_term_le_fourth_pow)
  have hcard : (Fintype.card (Option (Fin k ⊕ Fin (L.n - k))) : ℝ) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (L.n - k) + 1 = L.n + 1 by omega]
    push_cast
    linarith [hF.card_le]
  have hFirstCardLeExp : (Fintype.card ((LiftCoords.LowBlock L k)) : ℝ) ≤ Real.exp sc.T :=
    (Nat.cast_le.mpr (LiftCoords.card_lowBlock_le L k)).trans (LiftCoords.base_pow_le_exp_T L hF (by nlinarith))
  have hSecondCardLeExp : (Fintype.card ((LiftCoords.HighBlock L k)) : ℝ) ≤ Real.exp sc.T :=
    (Nat.cast_le.mpr (LiftCoords.card_highBlock_le L k)).trans (LiftCoords.base_pow_le_exp_T L hF (by nlinarith))
  have hN : ((L.stepModulus k : ℕ) : ℝ) ≤ Real.exp sc.T := by
    have : 2 * L.b * (L.n - k - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
    exact (LiftCoords.pow_bounds_of_exponent_range L hF (e := L.b + 2 * L.b * (L.n - k - 1) + L.b₀) (by have := L.hb0Large; omega)
      (by omega)).2
  have hInvULeTauQuarter : 1 / (L.u : ℝ) ≤ sc.τ / 4 := by
    have h := hF.hShareLe
    have hu : (0 : ℝ) < L.u := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
    have hn : (0 : ℝ) ≤ L.n := by positivity
    rw [div_le_iff₀ hu] at h ⊢
    nlinarith
  have hTwoLeQZero : (2 : ℝ) ≤ (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.two_le
  have hLogZeroLeT : Real.log (1 + ((|(0 : ℤ)| : ℤ) : ℝ)) ≤ sc.T := by simp; linarith
  have hZeroShiftError : ∀ Y : SampleDomain → ℤ, prob (fun ω => lift2 (L.X k) ω ≠ lift2 (L.X k) ω + (0 : ℤ) * Y ω) ≤ sc.τ / 4 := by
    intro Y
    rw [Locality.prob_eq_zero fun ω h => h (by simp)]
    linarith
  have hXLow : ∀ a : Fin k, determinedBy (L.X a) ((LiftCoords.low L k)) := fun a ω ω' e =>
    congrFun e ⟨⟨a, by have := a.2; omega⟩, a.2⟩
  have hIndexBounds : ∀ a : Fin k, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ ((L.stepModulus a : ℕ) : ℝ) ∧
      ((L.stepModulus a : ℕ) : ℝ) ≤ Real.exp sc.T := fun a => by
    have := a.2
    have : 2 * L.b * (L.n - a - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
    exact LiftCoords.pow_bounds_of_exponent_range L hF (by have := L.hb0Large; omega) (by omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have := LiftCoords.neZero_splitModuli L k
    rw [dist_comm]
    refine H w sc g hF.width_params_exist L.q₀ hF.hLogQBound5 (Fin k) (Fin (L.n - k)) zeroIndex hcard
      (fun α => t.trunc (L.n - L.levelIndex4 k α)) (fun _ _ => rfl) hf l Lp hw1 hEqOutsideBlock hF.parameter_bounds
      (L.stepModulus k) ((LiftCoords.LowBlock L k)) ((LiftCoords.HighBlock L k)) (L.X k) ((LiftCoords.low L k)) ((LiftCoords.high L k)) hFirstCardLeExp hSecondCardLeExp ((LiftCoords.nondegenerate_step_triple L k hk))
      ((LiftCoords.splitModuli L k)) ((LiftCoords.splitValues L k)) ?_ hXLow ?_ ?_ ?_ ?_ hN 0 (L.s : ℤ) ?_ hLogZeroLeT ?_ (lift2 (L.X k)) (L.largeRecursionAtLevel k)
      (LiftCoords.loc_of_nondegenerate (LiftCoords.nondegenerate_coord6 L hk)) ?_ (hZeroShiftError _) ?_ x x' ?_ ?_
    · rintro (a | b)
      · exact LiftCoords.nondegenerate_coord6 L (by have := a.2; omega)
      · exact L.reduce_level_nondegenerate (by have := b.2; omega)
    · intro b ω ω' e
      have := b.2
      refine LiftCoords.determinedBy_reduce (L.level_determined_by_tail_and_z (k := k + 1 + b) (by omega)) ω ω' ?_
      simp only [LiftCoords.high, Prod.mk.injEq] at e
      exact Prod.ext (funext fun j => congrFun e.1 ⟨j.1, by have := j.2; omega⟩) e.2.1
    · rintro (a | b)
      · exact hIndexBounds a
      · have : 2 * L.b * (L.n - (k + 1 + b)) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
        exact LiftCoords.pow_bounds_of_exponent_range L hF (by have := L.hb0Large; omega) (by omega)
    · intro P hP
      have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, hE, hpr⟩ := L.topModulus2 hk.le ((P : ℕ) ^ sc.n)
      refine LiftCoords.exists_error_family_skipping L k hk ((LiftCoords.splitValues L k)) (L.largeCoordinates k) ((LiftCoords.integerLift_splitValues L k hk)) _ E hE (hpr.trans ?_)
      have := LiftCoords.error_terms_le_quarter_tau L hF hP
      have : (0 : ℝ) ≤ 2 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
      linarith
    · refine LiftCoords.pow_mul_scale_le_pow L hF ?_
      rw [hj0, add_zero, Nat.sub_sub]
      omega
    · refine Int.modEq_iff_dvd.mpr ?_
      simp only [s]
      push_cast
      rw [sub_zero]
      exact dvd_pow_self _ (by have := L.hOneLeB10; omega)
    · rw [Int.cast_abs]
      have hs : (1 : ℝ) + |((L.s : ℤ) : ℝ)| ≤ (((L.q₀ : ℕ) ^ (2 * L.b + 1) : ℕ) : ℝ) := by
        simp only [s]
        push_cast
        rw [abs_of_nonneg (by positivity), pow_succ]
        have : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ (2 * L.b) := one_le_pow₀ (by linarith)
        nlinarith
      have hE : 2 * L.b + 1 ≤ 2 * L.b * L.n + L.b + L.b₀ + L.b₁ := by
        have := L.hb0Bound
        have := L.hOneLeB10
        omega
      rw [Real.log_le_iff_le_exp (by positivity)]
      exact hs.trans (LiftCoords.base_pow_le_exp_T L hF (hE.trans (Nat.le_mul_of_pos_left _ (by omega))))
    · rw [← L.integerLift_reduce_level hk.le]
      exact LiftCoords.loc_of_nondegenerate (L.reduce_level_nondegenerate hk.le)
    · have e : lift2 ((LiftCoords.splitValues L k) (.inr zeroIndex)) = L.largeRecursionAtLevel (k + 1) := by
        rw [LiftCoords.integerLift_splitValues L k hk]
        simp only [Sum.elim_inr, hj0, add_zero]
        exact ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      rw [e]
      exact (L.level_recursion_failure_le hk).trans hInvULeTauQuarter
    · rw [L.largeCoordinateFamily_eq_lifts k hk] at hx
      exact hx
    · rw [L.largeCoordinateFamily_eq_lifts k hk] at hx'
      exact hx'
  · have := LiftCoords.neZero_cutModuli L k
    rw [dist_comm]
    refine H w sc g hF.width_params_exist L.q₀ hF.hLogQBound5 (Fin k) (Fin (L.n - k)) zeroIndex hcard
      (fun α => t.trunc (L.n - L.levelIndex4 k α)) (fun _ _ => rfl) hf l Lp hw1 hEqOutsideBlock hF.parameter_bounds
      (L.stepModulus k) ((LiftCoords.LowBlock L k)) ((LiftCoords.HighBlock L k)) (L.X k) ((LiftCoords.low L k)) ((LiftCoords.high L k)) hFirstCardLeExp hSecondCardLeExp ((LiftCoords.nondegenerate_step_triple L k hk))
      ((LiftCoords.cutModuli L k)) ((LiftCoords.cutValues L c' k)) ?_ hXLow ?_ ?_ ?_ ?_ hN 0
      (if k + 1 < L.n then (L.q₀ : ℤ) else (L.q₀ : ℤ) * c') ?_ hLogZeroLeT ?_ (lift2 (L.X k))
      (L.small (L.scaledTop c') k) (LiftCoords.loc_of_nondegenerate (LiftCoords.nondegenerate_coord6 L hk)) ?_ (hZeroShiftError _) ?_ x x' ?_ ?_
    · rintro (a | b)
      · exact LiftCoords.nondegenerate_coord6 L (by have := a.2; omega)
      · have := b.2
        show Uniform2 (project2 _ (L.smallCoordinates c' k (k + 1 + b)))
        by_cases h : k + 1 + (b : ℕ) < L.n
        · refine LiftCoords.nondegenerate_of_modulus_eq (m := L.stepModulus (k + 1 + b)) (by simp [LiftCoords.cutModuli, h]) ?_
          rw [LiftCoords.smallCoords_eq_small L c' (by omega) h]
          exact L.reduce_small_nondegenerate hc' h
        · refine LiftCoords.nondegenerate_of_modulus_eq (m := (L.q₀ : ℕ) ^ L.b₁) (by simp [LiftCoords.cutModuli, h]) ?_
          rw [show k + 1 + (b : ℕ) = L.n by omega, LiftCoords.smallCoords_top_eq L c' hk, LiftCoords.reduce_integerLift_remainder L]
          exact LiftCoords.nondegenerate_remainder L
    · intro b ω ω' e
      have := b.2
      show project2 _ (L.smallCoordinates c' k (k + 1 + b)) ω = project2 _ (L.smallCoordinates c' k (k + 1 + b)) ω'
      simp only [LiftCoords.high, Prod.mk.injEq] at e
      by_cases h : k + 1 + (b : ℕ) < L.n
      · rw [LiftCoords.smallCoords_eq_small L c' (by omega) h]
        refine LiftCoords.determinedBy_reduce (L.small_determined_by_tail_and_r2 c' (k := k + 1 + b) (by omega)) ω ω' ?_
        exact Prod.ext (funext fun j => congrFun e.1 ⟨j.1, by have := j.2; omega⟩) e.2.2
      · rw [show k + 1 + (b : ℕ) = L.n by omega, LiftCoords.smallCoords_top_eq L c' hk]
        simp only [project2, lift2, e.2.2]
    · rintro (a | b)
      · exact hIndexBounds a
      · have := b.2
        simp only [LiftCoords.cutModuli, Sum.elim_inr]
        split_ifs with h
        · have : 2 * L.b * (L.n - (k + 1 + b) - 1) ≤ 2 * L.b * L.n := Nat.mul_le_mul_left _ (by omega)
          exact LiftCoords.pow_bounds_of_exponent_range L hF (by have := L.hb0Large; omega) (by omega)
        · exact LiftCoords.pow_bounds_of_exponent_range L hF le_rfl (by have := L.hb0Large; omega)
    · intro P hP
      have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨E, hE, hpr⟩ := L.exists_nondegenerate_digit_reduction hc' hk.le ((P : ℕ) ^ sc.n)
      exact LiftCoords.exists_error_family_skipping L k hk ((LiftCoords.cutValues L c' k)) (L.smallCoordinates c' k) ((LiftCoords.integerLift_cutValues L hc' k hk)) _ E hE
        (hpr.trans (LiftCoords.error_terms_le_quarter_tau L hF hP))
    · simp only [LiftCoords.cutModuli, Sum.elim_inr]
      rw [hj0, add_zero]
      split_ifs with h
      · refine LiftCoords.pow_mul_scale_le_pow L hF ?_
        have : 2 * L.b * (L.n - k - 1) = 2 * L.b * (L.n - (k + 1) - 1) + 2 * L.b := by
          rw [show L.n - k - 1 = L.n - (k + 1) - 1 + 1 by omega, mul_add, mul_one]
        omega
      · refine LiftCoords.pow_mul_scale_le_pow L hF ?_
        have := L.hb0Large
        rw [show L.n - k - 1 = 0 by omega]
        omega
    · refine Int.modEq_iff_dvd.mpr ?_
      split_ifs <;> simp
    · have hab : |((if k + 1 < L.n then (L.q₀ : ℤ) else (L.q₀ : ℤ) * c' : ℤ) : ℝ)| ≤ (L.q₀ : ℕ) := by
        split_ifs
        · simp
        · rcases hc' with rfl | rfl <;> simp
      rw [Int.cast_abs, Real.log_le_iff_le_exp (by positivity)]
      refine le_trans ?_ (LiftCoords.base_pow_le_exp_T L hF (e := 2) ?_)
      · rw [Nat.cast_pow]
        nlinarith
      · exact le_trans (by norm_num : 2 ≤ 2 * 1) (Nat.mul_le_mul (by omega) (by have := L.hOneLeB10; omega))
    · rw [← L.integerLift_reduce_small hc' hk]
      exact LiftCoords.loc_of_nondegenerate (L.reduce_small_nondegenerate hc' hk)
    · have e : lift2 ((LiftCoords.cutValues L c' k) (.inr zeroIndex)) = L.smallCoordinates c' k (k + 1) := by
        rw [LiftCoords.integerLift_cutValues L hc' k hk]
        simp only [Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (LiftCoords.prob_le_of_imp fun ω h => ?_) ((L.small_recursion_failure_le hc' hk).trans hInvULeTauQuarter)
      split_ifs at h with h1
      · rwa [LiftCoords.smallCoords_eq_small L c' (by omega) h1] at h
      · have h2 : k + 1 = L.n := by omega
        have e2 : L.small (L.scaledTop c') L.n = L.scaledTop c' := by
          simp only [small, Nat.sub_self]
          rfl
        rw [h2, LiftCoords.smallCoords_top_eq      L c' hk] at h
        rw [h2, e2]
        intro h'
        apply h
        rw [h']
        simp only [scaledTop]
        ring
    · rw [L.smallCoordinateFamily_eq_lifts hc' k hk] at hx
      exact hx
    · rw [L.smallCoordinateFamily_eq_lifts hc' k hk] at hx'
      exact hx'

end LevelData
end ZeroEstimates
