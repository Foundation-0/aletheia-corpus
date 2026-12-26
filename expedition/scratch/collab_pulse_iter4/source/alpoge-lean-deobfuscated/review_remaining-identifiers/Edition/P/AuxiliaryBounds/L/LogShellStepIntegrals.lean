/- Reading edition
Defines step functions on disjoint exponential shells and computes their dμ/μ integrals,
showing each shell has logarithmic measure η, then expresses bounded steps and lift
profiles as such step functions.
-/

module
public import P.AuxiliaryBounds.B.BandApproximantHypotheses
public import P.AuxiliaryBounds.S.ScaledTowerProfiles
public import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace ZeroEstimates
namespace ShellStepIntegrals

def shellStep (g : ExtendedGridPoint) (u : ℕ → ℝ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range g.K, u i * (g.windowBand i).indicator (1 : ℝ → ℝ) μ

theorem shells_disjoint (g : ExtendedGridPoint) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.windowBand i) (g.windowBand j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((i + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) := by
      have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.eta_pos.le)) g.beta_pos.le
    simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((j + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) := by
      have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.eta_pos.le)) g.beta_pos.le
    simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hi hj
    linarith [hj.2, hi.1]

theorem shell_indicator_mul (g : ExtendedGridPoint) (i j : ℕ) (μ : ℝ) :
    (g.windowBand i).indicator (1 : ℝ → ℝ) μ * (g.windowBand j).indicator (1 : ℝ → ℝ) μ =
      if i = j then (g.windowBand i).indicator (1 : ℝ → ℝ) μ else 0 := by
  split_ifs with h
  · subst h
    by_cases h1 : μ ∈ g.windowBand i <;> simp [h1]
  · have hd := shells_disjoint g h
    by_cases h1 : μ ∈ g.windowBand i
    · have h2 : μ ∉ g.windowBand j := Set.disjoint_left.mp hd h1
      simp [h1, h2]
    · simp [h1]

theorem shellStep_mul (g : ExtendedGridPoint) (u v : ℕ → ℝ) (μ : ℝ) :
    shellStep g u μ * shellStep g v μ = shellStep g (fun i => u i * v i) μ := by
  unfold shellStep
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : ∀ j ∈ Finset.range g.K, u i * (g.windowBand i).indicator (1 : ℝ → ℝ) μ *
      (v j * (g.windowBand j).indicator (1 : ℝ → ℝ) μ) =
      if i = j then u i * v i * (g.windowBand i).indicator (1 : ℝ → ℝ) μ else 0 := by
    intro j _
    have := shell_indicator_mul g i j μ
    split_ifs with h
    · subst h
      simp only [ite_true] at this
      calc u i * (g.windowBand i).indicator (1 : ℝ → ℝ) μ * (v i * (g.windowBand i).indicator (1 : ℝ → ℝ) μ)
          = u i * v i * ((g.windowBand i).indicator (1 : ℝ → ℝ) μ * (g.windowBand i).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = u i * v i * (g.windowBand i).indicator (1 : ℝ → ℝ) μ := by rw [this]
    · simp only [h, ite_false] at this
      calc u i * (g.windowBand i).indicator (1 : ℝ → ℝ) μ * (v j * (g.windowBand j).indicator (1 : ℝ → ℝ) μ)
          = u i * v j * ((g.windowBand i).indicator (1 : ℝ → ℝ) μ * (g.windowBand j).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_congr rfl this]
  simp [Finset.sum_ite_eq, hi]


theorem shell_lower_pos (g : ExtendedGridPoint) (i : ℕ) : 0 < g.β * Real.exp ((i : ℝ) * g.η) :=
  mul_pos g.beta_pos (Real.exp_pos _)

theorem shell_lower_le_upper (g : ExtendedGridPoint) (i : ℕ) :
    g.β * Real.exp ((i : ℝ) * g.η) ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [g.eta_pos])) g.beta_pos.le

theorem shell_indicator_div_eq (g : ExtendedGridPoint) (i : ℕ) :
    (fun μ : ℝ => (g.windowBand i).indicator (1 : ℝ → ℝ) μ / μ) = (g.windowBand i).indicator (fun μ => μ⁻¹) := by
  ext μ
  by_cases h : μ ∈ g.windowBand i <;> simp [h]

theorem integrableOn_inv_shell (g : ExtendedGridPoint) (i : ℕ) : IntegrableOn (fun μ : ℝ => μ⁻¹) (g.windowBand i) := by
  have hlo := shell_lower_pos g i
  have hc : ContinuousOn (fun μ : ℝ => μ⁻¹)
      (Set.Icc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η))) := by
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hlo hx.1)
  have := hc.integrableOn_Icc (μ := volume)
  refine this.mono_set ?_
  intro x hx
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hx
  exact ⟨hx.1.le, hx.2⟩

theorem integrableOn_shell_div (g : ExtendedGridPoint) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (g.windowBand i).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
  rw [shell_indicator_div_eq]
  exact ((integrableOn_inv_shell g i).integrable_indicator measurableSet_Ioc).integrableOn

theorem integral_shell_div_eq_eta (g : ExtendedGridPoint) (i : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (g.windowBand i).indicator (1 : ℝ → ℝ) μ / μ = g.η := by
  have hlo := shell_lower_pos g i
  have hle := shell_lower_le_upper g i
  have hsub : Set.Ioi (0 : ℝ) ∩ g.windowBand i = g.windowBand i := by
    apply Set.inter_eq_right.mpr
    intro x hx
    simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hx
    exact lt_trans hlo hx.1
  have hm : MeasurableSet (g.windowBand i) := by unfold ExtendedGridPoint.windowBand; exact measurableSet_Ioc
  rw [shell_indicator_div_eq, setIntegral_indicator hm, hsub]
  have ht : g.windowBand i = Set.Ioc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η)) := by
    simp [ExtendedGridPoint.windowBand]
  rw [ht, ← intervalIntegral.integral_of_le hle, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hle)]
  rw [mul_div_mul_left _ _ g.beta_pos.ne', ← Real.exp_sub, Real.log_exp]
  ring

theorem integral_shellStep_div (g : ExtendedGridPoint) (u : ℕ → ℝ) :
    ∫ μ in Set.Ioi (0 : ℝ), shellStep g u μ / μ = g.η * ∑ i ∈ Finset.range g.K, u i := by
  have h1 : (fun μ => shellStep g u μ / μ) =
      fun μ => ∑ i ∈ Finset.range g.K, u i * ((g.windowBand i).indicator (1 : ℝ → ℝ) μ / μ) := by
    ext μ
    simp only [shellStep, Finset.sum_div, mul_div_assoc]
  rw [h1, integral_finsetSum]
  · simp_rw [integral_const_mul, integral_shell_div_eq_eta]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact (integrableOn_shell_div g i).const_mul _


theorem coe_indicator_one_nnreal (s : Set ℝ) (μ : ℝ) :
    ((s.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = s.indicator (1 : ℝ → ℝ) μ := by
  by_cases h : μ ∈ s <;> simp [h]

theorem coe_boundedStep_eq_shellStep {g : ExtendedGridPoint} (S : RectangleRepresentation g) (m : ℕ) (μ : ℝ) :
    ((S.toBoundedStep m μ : ℝ≥0) : ℝ) = shellStep g (fun i => if m < S.f i then (S.φ i : ℝ) else 0) μ := by
  unfold RectangleRepresentation.toBoundedStep shellStep
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · push_cast; congr 1
  · simp

theorem coe_liftProfile_eq_shellStep (g : ExtendedGridPoint) (S : RectangleRepresentation g) (hi s : ℝ) (P : ℕ) (betaScale2 : ℝ) (k m : ℕ) (μ : ℝ) :
    ((scaledTowerProfile g S hi s P betaScale2 k m μ : ℝ≥0) : ℝ) =
      shellStep g (fun i => (((((S.f i - (m + k) : ℕ) : ℝ) * truncatedCellScale g S hi s P i / betaScale2).toNNReal : ℝ≥0) : ℝ))
        μ := by
  unfold scaledTowerProfile shellStep
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

theorem boundedStep_sum_eq {g : ExtendedGridPoint} (S S' : RectangleRepresentation g) (hi s : ℝ) (P : ℕ) (betaScale2 : ℝ) (k n : ℕ) :
    crossEnergy n S.toBoundedStep (scaledTowerProfile g S' hi s P betaScale2 k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K, (if m < S.f i then (S.φ i : ℝ) else 0) *
        (((((S'.f i - (m + k) : ℕ) : ℝ) * truncatedCellScale g S' hi s P i / betaScale2).toNNReal : ℝ≥0) : ℝ) := by
  unfold crossEnergy
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [coe_boundedStep_eq_shellStep, coe_liftProfile_eq_shellStep, shellStep_mul]
  exact integral_shellStep_div g _

theorem lattice_unitDim_eq (g : ExtendedGridPoint) (S' : RectangleRepresentation g) (hi s : ℝ) (P : ℕ) (betaScale2 : ℝ) (k n : ℕ) :
    totalWeight5 n (scaledTowerProfile g S' hi s P betaScale2 k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K,
        (((((S'.f i - (m + k) : ℕ) : ℝ) * truncatedCellScale g S' hi s P i / betaScale2).toNNReal : ℝ≥0) : ℝ) := by
  unfold totalWeight5
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [coe_liftProfile_eq_shellStep]
  exact integral_shellStep_div g _

theorem sum_ramp_telescope (φ : ℝ) (f n : ℕ) (hf : f ≤ n) (hφ : 2 ≤ f → φ = 1) :
    ∑ m ∈ Finset.range n, ((if m < f then φ else 0) * ((f - (m + 0) : ℕ) : ℝ) - ((f - (m + 1) : ℕ) : ℝ)) =
      φ * f := by
  rcases Nat.lt_or_ge f 2 with h | h
  · interval_cases f
    · simp
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        have : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
        simp [show ¬ b < 1 by omega, show 1 - b = 0 by omega]
      · intro h0
        exfalso; exact h0 (Finset.mem_range.mpr (by omega))
  · rw [hφ h, one_mul]
    have : ∀ m ∈ Finset.range n, ((if m < f then (1 : ℝ) else 0) * ((f - (m + 0) : ℕ) : ℝ) -
        ((f - (m + 1) : ℕ) : ℝ)) = if m < f then 1 else 0 := by
      intro m _
      split_ifs with hm
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      · simp [show f - m = 0 by omega, show f - (m + 1) = 0 by omega]
    rw [Finset.sum_congr rfl this, Finset.sum_boole]
    congr 1
    rw [show (Finset.range n).filter (fun m => m < f) = Finset.range f by
      ext m; simp; omega]
    simp


theorem localHeight_nonneg {g : ExtendedGridPoint} (S : RectangleRepresentation g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ truncatedCellScale g S hi s P i := by
  unfold truncatedCellScale
  split_ifs
  · exact le_min (shell_lower_pos g i).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

theorem eta_mul_heightBound_eq {g : ExtendedGridPoint} (S : RectangleRepresentation g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    g.η * (truncatedCellScale g S hi s P i * ((S.φ i : ℝ) * S.f i)) =
      if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s else 0 := by
  unfold truncatedCellScale
  by_cases hφ : S.φ i = 0
  · simp [hφ]
  by_cases hf : S.f i = 0
  · simp [hf, min_eq_left hs]
  by_cases hl : 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)
  · rw [if_pos ⟨hφ, hf, hl⟩, if_pos hl]
    have hFiCastPos : (0 : ℝ) < S.f i := by exact_mod_cast Nat.pos_of_ne_zero hf
    have : (S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) =
        min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s := by
      rw [mul_min_of_nonneg _ _ hFiCastPos.le, mul_div_cancel₀ _ hFiCastPos.ne']
    calc g.η * (min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) * ((S.φ i : ℝ) * S.f i))
        = g.η * S.φ i * ((S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i)) := by ring
      _ = _ := by rw [this]
  · rw [if_neg (fun h => hl h.2.2), if_neg hl]
    simp

theorem sum_local_defect_eq {g : ExtendedGridPoint} (S : RectangleRepresentation g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P : ℕ) {betaScale2 : ℝ} (hScaleLower14 : 0 < betaScale2) (n : ℕ)
    (hf : ∀ i, S.f i ≤ n) :
    S.cappedRectangleSumAboveCutoff hi s P = betaScale2 * (crossEnergy n S.toBoundedStep (scaledTowerProfile g S hi s P betaScale2 0) -
      totalWeight5 n (scaledTowerProfile g S hi s P betaScale2 1)) := by
  rw [boundedStep_sum_eq, lattice_unitDim_eq]
  have hnn : ∀ (k m i : ℕ), (((((S.f i - (m + k) : ℕ) : ℝ) * truncatedCellScale g S hi s P i / betaScale2).toNNReal : ℝ≥0) : ℝ) =
      ((S.f i - (m + k) : ℕ) : ℝ) * truncatedCellScale g S hi s P i / betaScale2 := by
    intro k m i
    exact Real.coe_toNNReal _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (localHeight_nonneg S hi hs P i))
      hScaleLower14.le)
  simp_rw [hnn]
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold RectangleRepresentation.cappedRectangleSumAboveCutoff
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← eta_mul_heightBound_eq S hi hs P i, ← sum_ramp_telescope (S.φ i : ℝ) (S.f i) n (hf i)
    (fun h => by rw [S.φ_one i h]; simp)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

end ShellStepIntegrals
end ZeroEstimates
