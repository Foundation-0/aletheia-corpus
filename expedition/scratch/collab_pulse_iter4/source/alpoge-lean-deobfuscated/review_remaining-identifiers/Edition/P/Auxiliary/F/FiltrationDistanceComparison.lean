/- Reading edition
Expresses squared filtration distance through integrals of shift overlaps, bounds it under
perturbed relative values by 16R²δ, approximates via small truncations, and bounds box
defect for nonexpansive homogeneous maps.
-/

module
public import P.Auxiliary.F.FiltrationSupportAndDensity
public import P.Auxiliary.F.FiltrationPairingAndOpposites

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.FiltrationDistanceComparison
open MetricCone ValuedLattice Filtration2
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L']

private theorem shift_overlap_le_add_indicator {x y : Filtration2 L} {x' y' : Filtration2 L'} {R δ : ℝ} (hx : x.SupportedIn R) (hy : y.SupportedIn R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    shiftOverlap x y r ≤ shiftOverlap x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have out : ∀ a, a ∉ Ioc (-R) R → x.step a ≤ y.step (a - r) := fun a ha => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hy.low (a - r) (by linarith)]
      exact le_top
    · rw [hx.high a (not_le.1 fun h₂ => ha ⟨h₁, h₂⟩)]
      exact bot_le
  rcases le_or_gt r (2 * R) with hr' | hr'
  · rw [indicator_of_mem (mem_Ioc.2 ⟨hr, hr'⟩)]
    have hi : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    calc shiftOverlap x y r ≤ ∫ a, (rel (x'.step a) (y'.step (a - r)) + (Ioc (-R) R).indicator (fun _ => δ) a) := by
          refine integral_mono_of_nonneg (.of_forall fun a => rel_nonneg _ _)
            ((integrable_rel x' y' r hr.le).add hi) (.of_forall fun a => ?_)
          dsimp only
          by_cases ha : a ∈ Ioc (-R) R
          · rw [indicator_of_mem ha]
            exact h a (a - r)
          · rw [indicator_of_notMem ha, add_zero, rel_eq_zero_of_le (out a ha)]
            exact rel_nonneg _ _
      _ = shiftOverlap x' y' r + 2 * R * δ := by
          rw [integral_add (integrable_rel x' y' r hr.le) hi,
            integral_indicator_const _ measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
          unfold Filtration2.shiftOverlap
          ring
  · rw [indicator_of_notMem fun h' => h'.2.not_gt hr', add_zero]
    have z : shiftOverlap x y r = 0 := integral_eq_zero_of_ae (.of_forall fun a => rel_eq_zero_of_le (by
      by_cases ha : a ∈ Ioc (-R) R
      · rw [hy.low (a - r) (by linarith [ha.2])]
        exact le_top
      · exact out a ha))
    rw [z]
    exact shiftOverlap_nonneg _ _ _

private theorem integral_shiftOverlap_le_add {x y : Filtration2 L} {x' y' : Filtration2 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.SupportedIn R)
    (hy : y.SupportedIn R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, shiftOverlap x y r ≤ (∫ r in Ioi 0, shiftOverlap x' y' r) + 4 * R ^ 2 * δ := by
  have hi : Integrable ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  calc ∫ r in Ioi 0, shiftOverlap x y r
      ≤ ∫ r in Ioi 0, (shiftOverlap x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r) :=
        setIntegral_mono_on (integrableOn_pair x y) ((integrableOn_pair x' y').add hi.integrableOn)
          measurableSet_Ioi fun r hr => shift_overlap_le_add_indicator hx hy h (mem_Ioi.1 hr)
    _ = (∫ r in Ioi 0, shiftOverlap x' y' r) + 4 * R ^ 2 * δ := by
        rw [integral_add (integrableOn_pair x' y') hi.integrableOn,
          integral_indicator_const _ measurableSet_Ioc,
          measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
          Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring

private theorem dist_sq_eq_two_mul_integral_shift_overlap {M : Type*} [CompleteValuedLattice M] (x y : Filtration2 M) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, shiftOverlap x y r) + ∫ r in Ioi 0, shiftOverlap y x r) := by
  rw [dist_eq_sqrt_shiftOverlap, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (shiftOverlap_nonneg _ _ _) (shiftOverlap_nonneg _ _ _))),
    integral_add (integrableOn_pair x y) (integrableOn_pair y x)]

theorem dist_sq_le_of_rel_le_add {x y : Filtration2 L} {x' y' : Filtration2 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.SupportedIn R)
    (hy : y.SupportedIn R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [dist_sq_eq_two_mul_integral_shift_overlap, dist_sq_eq_two_mul_integral_shift_overlap]
  linarith [integral_shiftOverlap_le_add hR hx hy h, integral_shiftOverlap_le_add hR hy hx h']

theorem rel_le_projection_rel_add_val (O S T : L) : rel S T ≤ rel (intervalProjection O ⊤ S) (intervalProjection O ⊤ T) + val O := by
  have e : rel (intervalProjection O ⊤ S) (intervalProjection O ⊤ T) = val (S ⊓ ⊤ ⊔ O) - val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) := by
    rw [ValuedLattice.rel, CompleteValuedLattice.val_Icc, CompleteValuedLattice.val_Icc, sub_sub_sub_cancel_right]; rfl
  have k := rel_eq_val_sup_sub (S ⊔ O) (T ⊔ O)
  rw [ValuedLattice.rel] at k
  rw [e, inf_top_eq, inf_top_eq, rel_eq_val_sup_sub S T]
  have m₁ : val (S ⊔ T) ≤ val (S ⊔ O ⊔ (T ⊔ O)) :=
    ValuedLattice.val_mono (sup_le_sup le_sup_left le_sup_left)
  linarith [ValuedLattice.val_sup_add_val_inf2 T O, CompleteValuedLattice.val_nonneg (T ⊓ O)]

theorem dist_le_projected_dist_add (x y : Filtration2 L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (upper_companion O ⊤ x) (upper_companion O ⊤ y) + ε := by
  obtain ⟨n, hxn, hyTrunc⟩ : ∃ n : ℕ, dist x (x.truncate2 n) < ε / 8 ∧ dist y (y.truncate2 n) < ε / 8 :=
    (((tendsto_dist_truncate x).eventually (gt_mem_nhds (by positivity))).and
      ((tendsto_dist_truncate y).eventually (gt_mem_nhds (by positivity)))).exists
  set R : ℝ := ((n : ℝ≥0) : ℝ) with hRDef
  have hR : 0 ≤ R := NNReal.coe_nonneg _
  set η : ℝ := ε / (16 * (R + 1)) with hη
  refine ⟨η ^ 2, by positivity, fun O hO => ?_⟩
  have key := dist_sq_le_of_rel_le_add (x' := upper_companion O ⊤ (x.truncate2 n)) (y' := upper_companion O ⊤ (y.truncate2 n)) hR
    (truncate_supportedIn x n) (truncate_supportedIn y n) (fun a b => rel_le_projection_rel_add_val O _ _)
    (fun a b => rel_le_projection_rel_add_val O _ _)
  have hREtaLe : R * η ≤ ε / 16 := by
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have small : 16 * R ^ 2 * val O ≤ (ε / 4) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hREtaLe 2, mul_le_mul_of_nonneg_left hO (sq_nonneg R)]
  have hc : dist (x.truncate2 n) (y.truncate2 n) ≤ dist (upper_companion O ⊤ (x.truncate2 n)) (upper_companion O ⊤ (y.truncate2 n)) + ε / 4 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    nlinarith [mul_nonneg (dist_nonneg (x := upper_companion O ⊤ (x.truncate2 n)) (y := upper_companion O ⊤ (y.truncate2 n))) hε.le]
  have lx : dist (upper_companion O ⊤ x) (upper_companion O ⊤ (x.truncate2 n)) ≤ dist x (x.truncate2 n) := by
    simpa using (lipschitz_restrict O ⊤).dist_le_mul x (x.truncate2 n)
  have ly : dist (upper_companion O ⊤ y) (upper_companion O ⊤ (y.truncate2 n)) ≤ dist y (y.truncate2 n) := by
    simpa using (lipschitz_restrict O ⊤).dist_le_mul y (y.truncate2 n)
  linarith [dist_triangle4 x (x.truncate2 n) (y.truncate2 n) y, dist_comm y (y.truncate2 n),
    dist_triangle4 (upper_companion O ⊤ (x.truncate2 n)) (upper_companion O ⊤ x) (upper_companion O ⊤ y) (upper_companion O ⊤ (y.truncate2 n)),
    dist_comm (upper_companion O ⊤ (x.truncate2 n)) (upper_companion O ⊤ x)]

theorem dist_sq_map_box_le_dist_sq_loss {X Y : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [MetricSpace Y] [MetricCone Y]
    [CompleteCATZeroSpace Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have hHalfMem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx : dist (f (CompleteCATZeroSpace.mid x y)) (f x) ≤ dist x y / 2 := (hf _ _).trans (le_of_eq (by
    rw [dist_comm, CompleteCATZeroSpace.mid, CompleteCATZeroSpace.dist_left_geodesic x y hHalfMem]; ring))
  have hy : dist (f (CompleteCATZeroSpace.mid x y)) (f y) ≤ dist x y / 2 := (hf _ _).trans (le_of_eq (by
    rw [CompleteCATZeroSpace.mid, CompleteCATZeroSpace.dist_geodesic_right x y hHalfMem]; ring))
  have cn := CompleteCATZeroSpace.dist_mid_sq_le (f x) (f y) (f (CompleteCATZeroSpace.mid x y))
  have e : f (x ⊞₂ y) = (2 : ℝ≥0) • f (CompleteCATZeroSpace.mid x y) := hs 2 _
  rw [e, show f x ⊞₂ f y = (2 : ℝ≥0) • CompleteCATZeroSpace.mid (f x) (f y) from rfl, MetricCone.dist_smul_smul2]
  push_cast
  nlinarith [pow_le_pow_left₀ dist_nonneg hx 2, pow_le_pow_left₀ dist_nonneg hy 2]

end AuxiliaryTheory.FiltrationDistanceComparison
