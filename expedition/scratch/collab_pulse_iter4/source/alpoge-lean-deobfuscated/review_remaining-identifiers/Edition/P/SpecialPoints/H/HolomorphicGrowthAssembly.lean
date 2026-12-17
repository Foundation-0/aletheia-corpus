/- Reading edition
Shows pulled-back holomorphic coordinates are differentiable on chart domains and combines
a chain of numeric bounds with chart and size data to derive a polynomial growth estimate
for invariant functions.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.H.HolomorphicPropagationBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.HolomorphicGrowth
open PureShimura2 PureShimura2.Datum2 Matrix Metric
open FunctionalTranscendence (ThetaCoordinateChange)
variable {D : Datum2} {c : ThetaCoordinateChange D} {f : Vec2 D.n ℝ → ℂ}
theorem holomorphic (h : D.IsHolomorphicAtIdentity f) : DifferentiableOn ℂ (fun v => f (c.pt v)) c.Ω := by
  obtain ⟨φ, p, q⟩ := h
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v m => by rw [← (c.bij.2 _ (c.bij.1 v m).1).2.2, (c.bij.1 v m).2]
  exact (p.comp c.B.mulVecLin.toContinuousLinearMap.differentiableOn fun v m => ⟨_, (c.bij.1 v m).1, e v m⟩).congr
    fun v m => (q _ (c.bij.1 v m).1).trans (congrArg φ (e v m))
theorem growth_assembly_bound {R b₁ b₂ b₃ b₄ T b : ℕ} (hRPos8 : 0 < R) (l₁ : 2 * R ≤ b₁) (l₂ : (b₁ * (1 + b₁)) ^ b₁ ≤ b₂) (l₂' : 8 * b₁ ≤ b₂)
    (l₃ : (b₁ * (2 * b₂)) ^ b₁ ≤ b₃) (l₄ : ((b₁ * (1 + b₃)) ^ b₁) ^ (R + 1) ≤ b₄) (p₄ : 0 < b₄) (e : T = (2 * b₄) ^ 2 ^ b₂ ^ 3)
    (l₅ : (b₁ * (4 * b₂ ^ 3 * T)) ^ b₁ ≤ b) (l₆ : 2 * T + b₁ * (R + 2) ≤ b) (inducedMap : HomogeneousGrowthBound D b₁) (ch : LocalAlgebraicChart D b₁ c) (hn : RationalAutomorphismApproximation D R b₁) :
    AutomorphicTranslateBound D R b := fun k hk f s hf x hx h => by
  obtain ⟨C, m, hC⟩ := hf.1.2
  have x1 := boundedSet_mono (by omega : R ≤ b₁) hx
  obtain ⟨σ, hσ⟩ := Real.exists_isLUB (s := (fun y => ‖f y‖) '' boundedLocus D b₁) ⟨_, x, x1, rfl⟩ ⟨|C| * (1 + b₁) ^ m, by
    rintro _ ⟨y, a, rfl⟩
    exact (hC y a.1).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by linarith [a.2]) m) (by positivity) (abs_nonneg C))⟩
  have g := inducedMap k f σ hf fun y m => hσ.1 ⟨y, m, rfl⟩
  have hUpperNonneg := (norm_nonneg _).trans (hσ.1 ⟨x, x1, rfl⟩)
  obtain ⟨a, a1, a0, hn⟩ := hn
  have hTPos : 0 < T := by rw [e]; positivity
  have p₂ : 0 < b₂ := by omega
  have hOneLeR : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hRPos8
  have r1 : (2 * R : ℝ) ≤ b₁ := by exact_mod_cast l₁
  have r2 : (8 * b₁ : ℝ) ≤ b₂ := by exact_mod_cast l₂'
  have hOneLeBFour : (1 : ℝ) ≤ b₄ := Nat.one_le_cast.2 p₄
  have hOneLeT : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hTPos
  have hSixteenLeBTwo : (16 : ℝ) ≤ b₂ := by linarith
  have hBTwoPos : (0 : ℝ) < b₂ := by linarith
  have pb : ∀ y ∈ boundedLocus D b₁, bracket2 b₁ y ≤ b₂ := fun y m => growth_le_of_norm_le m.2 l₂
  have hChartBallBound : ∀ y ∈ boundedLocus D b₁, ∀ v ∈ closedBall (c.cd y) (b₂ : ℝ)⁻¹, v ∈ c.Ω ∧ ‖c.pt v - y‖ ≤ b₂ * ‖v - c.cd y‖ := fun y m v n =>
    ((ch.2.2 y m.1).2.1 v (closedBall_subset_closedBall (inv_anti₀ growth_pos (pb y m)) n)).imp_right
      (·.trans (mul_le_mul_of_nonneg_right (pb y m) (norm_nonneg _)))
  have hNearbySmallValue : ∀ v ∈ closedBall (c.cd x) (b₂ ^ 2 : ℝ)⁻¹, ∃ v' ∈ closedBall v ((b₂ ^ 2 : ℝ)⁻¹ * (T : ℝ)⁻¹ / 4), ‖f (c.pt v')‖ ≤ s := fun v n => by
    obtain ⟨o, u⟩ := hChartBallBound x x1 v (closedBall_subset_closedBall (inv_anti₀ hBTwoPos (by nlinarith)) n)
    have u' : ‖c.pt v - x‖ ≤ 1 / b₂ := u.trans ((mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 n) hBTwoPos.le).trans_eq (by field_simp))
    obtain ⟨hPointMem, hChartInverse⟩ := c.bij.1 v o
    obtain ⟨α, q, w⟩ := hn x hx (4 * b₂ ^ 3 * T) (by positivity) _ hPointMem
      (u'.trans (one_div_le_one_div_of_le (Nat.cast_pos.2 a0) (Nat.cast_le.2 (by omega))))
    have z : H.modularAction D α x ∈ D.X := q.1.2.2.2 x hx.1
    rw [norm_sub_rev] at w
    push_cast at w
    have i : 1 / (b₂ : ℝ) ≤ 1 / (2 * R) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have i' : 1 / (2 * R : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    refine ⟨c.cd (H.modularAction D α x), mem_closedBall_iff_norm.2 ?_, ?_⟩
    · have := (ch.2.2 _ hPointMem).2.2 _ z
      rw [hChartInverse] at this
      exact this.trans ((mul_le_mul (pb _ ⟨hPointMem, by linarith [norm_sub_norm_le (c.pt v) x, hx.2]⟩) w (norm_nonneg _) hBTwoPos.le).trans_eq (by field_simp))
    rw [(c.bij.2 _ z).2.1]
    refine h α (boundedEquivariant_mono q l₅) ((norm_sub_le_norm_sub_add_norm_sub _ (c.pt v) _).trans ((add_le_add ((w.trans
      (one_div_le_one_div_of_le hBTwoPos ?_)).trans i) (u'.trans i)).trans_eq (by field_simp; ring)))
    have : (b₂ : ℝ) ≤ b₂ ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
    nlinarith
  have s0 : 0 ≤ s := (hNearbySmallValue _ (mem_closedBall_self (by positivity))).elim fun _ h => (norm_nonneg _).trans h.2
  have key : σ ≤ 2 * T * s := not_lt.1 fun n => by
    have hBallSubsetOmega : ∀ y ∈ boundedLocus D b₁, ball (c.cd y) (2 * (2 * b₂ : ℝ)⁻¹) ⊆ c.Ω := fun y m v n =>
      (hChartBallBound y m v (closedBall_subset_closedBall (le_of_eq (by field_simp)) (ball_subset_closedBall n))).1
    have eT : (2 * b₄ : ℝ)⁻¹ ^ 2 ^ b₂ ^ 3 = (T : ℝ)⁻¹ := by rw [inv_pow, e]; push_cast; rfl
    have : σ ≤ σ * b₄ * (2 * b₄ : ℝ)⁻¹ := hσ.2 (by
      rintro _ ⟨y, m, rfl⟩
      rw [← (c.bij.2 y m.1).2.1]
      refine norm_le_mul_of_nearby_small_on_closedBall (G := fun v => f (c.pt v)) (w := c.cd y) (n := b₂ ^ 3) (r := (b₂ ^ 2 : ℝ)⁻¹) c.op.2.1 (holomorphic hf.1.1) (fun v o => (g _ (c.bij.1 v (o (mem_ball_self (by positivity)))).1).trans
        (mul_le_mul_of_nonneg_left ?_ hUpperNonneg)) (hBallSubsetOmega x x1) (hBallSubsetOmega y m) (by positivity) ((norm_sub_le_of_le (ch.2.2 y m.1).1 (ch.2.2 x hx.1).1).trans ?_)
        (by positivity) ?_ (by positivity) (inv_le_one_of_one_le₀ (by linarith)) fun v o => ?_
      · refine (pow_le_pow_right₀ one_le_growth (Nat.succ_le_succ hk)).trans ((pow_le_pow_left₀ growth_pos.le (growth_le_of_norm_le (a := b₃)
          ((ch.2.1 v _ (by linarith) o).trans ?_) le_rfl) _).trans ?_)
        exacts [by exact_mod_cast l₃, by exact_mod_cast l₄]
      · rw [show ((b₂ ^ 3 : ℕ) : ℝ) * (b₂ ^ 2 : ℝ)⁻¹ = b₂ by push_cast; field_simp]
        linarith
      · rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [eT]
      refine (hNearbySmallValue v o).imp fun v' w => ⟨w.1, w.2.trans ?_⟩
      rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
      nlinarith)
    rw [show σ * b₄ * (2 * b₄ : ℝ)⁻¹ = σ / 2 by field_simp] at this
    nlinarith
  intro y m
  refine (g y m).trans ((mul_le_mul_of_nonneg_right key (pow_pos growth_pos _).le).trans ?_)
  rw [mul_comm _ s, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul ?_ (growth_pow_le (Nat.mul_le_mul_left _ (by omega))) (pow_pos growth_pos _).le growth_pos.le) (growth_mul_le l₆)) s0
  exact_mod_cast natCast_le_growth (y := y) (b := 2 * T) (by omega)
open Setup6 in
theorem growthBound_scale {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (inducedMap : growthEstimate2 F) (ch : PeriodCoordinateTopology F) (hn : LocalModels F) : boundedPointVanishingCriterion (hxPolar F) := fun D R b s l => by
  obtain ⟨c, hc⟩ := (ch D R _ s le_rfl).1
  have hRPos8 : 65536 ≤ R := s.1
  have l₁ : 2 * R ≤ F R := (up (segmentProfile s.1 (j := 0) (constantLift s.1 (by omega)) le_rfl)).trans (g.le R)
  have B : ScaleAtLeast65536 (F R) := hRPos8.trans (by omega)
  have n : ∀ {j}, F R ≤ A j (F R) := standardProductBasis le_rfl
  have k : ∀ {j a}, a ≤ 8 → a ≤ A j (F R) := fun h => constantLift B (by omega)
  have u : A 3 (F R) ^ 3 ≤ A 4 (F R) := scale2 B le_rfl (k (by omega))
  have t : (2 * A 10 (F R)) ^ 2 ^ A 3 (F R) ^ 3 ≤ A 12 (F R) := scale2 B (segmentProfile B (k (by omega)) le_rfl) (up (scale2 B (k (by omega)) u))
  exact growth_assembly_bound (b₃ := A 6 (F R)) (by omega) l₁ (scale2 B (segmentProfile B n (ad B (k (by omega)) n)) n) (segmentProfile B (k le_rfl) n) (scale2 B (segmentProfile B n (segmentProfile B (k (by omega)) le_rfl)) n)
    (scale2 B (scale2 B (segmentProfile B n (ad B (k (by omega)) le_rfl)) n) (standardProductBasis (by omega))) (k (a := 1) (by omega)) rfl
    ((scale2 B (segmentProfile B n (segmentProfile B (segmentProfile B (k (by omega)) (up u)) t)) n).trans ((nat_le_iterate_of_bound g (by omega)).trans l))
    ((ad B (segmentProfile B (k (by omega)) t) (segmentProfile B n (standardProductBasis (by omega)))).trans ((nat_le_iterate_of_bound g (by omega)).trans l)) (inducedMap D R _ s le_rfl) hc (hn D R _ s le_rfl)
end PureShimuraBounds2.ValuationMatrixBounds.HolomorphicGrowth
