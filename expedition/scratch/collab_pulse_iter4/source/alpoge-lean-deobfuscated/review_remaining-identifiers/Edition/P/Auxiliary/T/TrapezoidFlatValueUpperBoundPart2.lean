/- Reading edition
Defines a decreasing envelope of log fiber counts and, by iteratively refining coordinate
setoids, bounds the flat value at trapezoid positions by L times a log count plus a layer
integral plus a Y²/4L correction.
-/

module

public import P.Auxiliary.S.SupportSubtypeCoordinateSetoidsPart2

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Measure2
open Flat (halfSupportIntegral)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def supportEnvelope (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ :=
  ⨆ e, if s ≤ ξ e then logFiberCard T (.inr e) else 0

theorem log_support_card_nonneg (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ logFiberCard T v :=
  Real.log_natCast_nonneg _

private theorem support_envelope_nonneg (s : ℝ) : 0 ≤ supportEnvelope T ξ s :=
  Real.iSup_nonneg fun _ => ite_nonneg (log_support_card_nonneg _ _) le_rfl

private theorem support_envelope_antitone : Antitone (supportEnvelope T ξ) := fun s s' h =>
  ciSup_mono (Set.finite_range _).bddAbove fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, log_support_card_nonneg _ _, le_rfl]

private theorem log_support_card_le_envelope {s : ℝ} {e : E} (h : s ≤ ξ e) : logFiberCard T (.inr e) ≤ supportEnvelope T ξ s :=
  le_ciSup_of_le (Set.finite_range _).bddAbove e (if_pos h).ge

private theorem support_envelope_interval_integrable (a b : ℝ) : IntervalIntegrable (supportEnvelope T ξ) MeasureTheory.volume a b :=
  support_envelope_antitone.intervalIntegrable

private theorem integral_envelope_increment_le {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, supportEnvelope T ξ s) + (ξ e - m) * logFiberCard T (.inr e) ≤
      ∫ s in (0 : ℝ)..ξ e, supportEnvelope T ξ s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (support_envelope_interval_integrable 0 m) (support_envelope_interval_integrable m (ξ e))]
  gcongr
  simpa using intervalIntegral.integral_mono_on h intervalIntegrable_const (support_envelope_interval_integrable m _)
    fun s hs => log_support_card_le_envelope (T := T) hs.2

private theorem half_integral_le_envelope_cost (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, supportEnvelope T ξ s) / 2 ≤ layerIntegral T ξ := by
  have hY : ∫ s in Set.Ioi (0 : ℝ), supportEnvelope T ξ s = ∫ s in (0 : ℝ)..Y, supportEnvelope T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    exact (congrArg iSup (funext fun e => if_neg (not_le.2 ((hξ e).trans_lt hs')))).trans
      Real.iSup_const_zero
  show _ ≤ (∫ s in Set.Ioi (0 : ℝ), supportEnvelope T ξ s) / 2
  rw [hY, ← intervalIntegral.integral_add_adjacent_intervals (support_envelope_interval_integrable 0 m) (support_envelope_interval_integrable m Y)]
  linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hm fun s _ =>
    support_envelope_nonneg (T := T) (ξ := ξ) s]

theorem half_support_integral_right_triangle {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    halfSupportIntegral ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [halfSupport_triple]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq hL, Real.sqrt_sq_eq_abs,
    add_comm]
  ring

private theorem horizontal_point_mem_triangle {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : EuclideanPlane) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : EuclideanPlane)]) := by
  convert (convex_convexHull ℝ _).smul_mem_of_zero_mem
    (subset_convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : EuclideanPlane)]) ⟨0, rfl⟩)
    (subset_convexHull ℝ _ ⟨2, rfl⟩) (t := m / m')
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩ using 1
  ext i; fin_cases i <;>
    simp [div_mul_cancel_of_imp fun h' : m' = 0 => le_antisymm (h.trans h'.le) h0]

private def partialCoordinateSetoids (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (PartitionPathRenaming T)
  | .inl false => coordinateSetoid T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then coordinateSetoid T (.inr e) else ⊤

private theorem empty_coordinate_value_le (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    quotientValue G (supportRestriction T) (trapezoidPositions ξ L) (partialCoordinateSetoids T ∅) ≤ logFiberCard T (.inl false) * L := by
  set y := trapezoidPositions ξ L
  let κ : Bool ⊕ E → Setoid (PartitionPathRenaming T) := fun p => if p = .inl true then ⊥ else ⊤
  have ht := refine_value_le G (supportRestriction T) y (S := {.inl true}) (κ := κ) (σ := coordinateSetoid T (.inl false))
    (singleton_nonempty _) (fun u hu => by simp [mem_singleton.1 hu, κ]) {.inl false}
  have hWitness : imageHalfSupportIntegral y ({.inl false} ∪ {.inl true}) ≤ L := by
    refine (volume_le_half_support_of_mem_hull (y' := ![0, !₂[0, L], !₂[0, 0]]) fun p hp => ?_).trans
      (by rw [half_support_integral_right_triangle hL]; simp [Real.sqrt_sq hL])
    simp only [mem_union, mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩]
  rw [show imageHalfSupportIntegral y {.inl true} = 0 by simp [imageHalfSupportIntegral, halfPerimeter_singleton], sub_zero, ← log_support_size_eq_log_quotient] at ht
  refine (quotient_value_antitone G _ y fun p => ?_).trans (ht.trans ?_)
  · rcases p with (_ | _) | e <;> simp [refineOn, partialCoordinateSetoids, κ]
  · linarith [quotient_value_nonpos_of_single G (supportRestriction T) y (κ := κ) (.inl true) fun p hp => if_neg hp,
      mul_le_mul_of_nonneg_right hWitness (log_support_card_nonneg T (.inl false))]

private theorem insert_coordinate_value_le (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : trapezoidPositions ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (hSetoidLe2 : partialCoordinateSetoids T D u ≤ coordinateSetoid T (.inr e)) :
    quotientValue G (supportRestriction T) (trapezoidPositions ξ L) (partialCoordinateSetoids T (insert e D)) ≤
      quotientValue G (supportRestriction T) (trapezoidPositions ξ L) (partialCoordinateSetoids T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * logFiberCard T (.inr e) := by
  set y := trapezoidPositions ξ L
  set S : Finset (Bool ⊕ E) := {.inl false, .inl true, u}
  have ht := refine_value_le G (supportRestriction T) y (S := S) (κ := partialCoordinateSetoids T D) (σ := coordinateSetoid T (.inr e))
    (insert_nonempty _ _) (fun v hWitness => by
      simp only [S, mem_insert, mem_singleton] at hWitness
      rcases hWitness with rfl | rfl | rfl
      exacts [left_setoid_le_edge_setoid h e, bot_le, hSetoidLe2]) {.inr e}
  have h1 : halfSupportIntegral ![0, !₂[0, L], !₂[m, 0]] ≤ imageHalfSupportIntegral y S := half_support_le_volume_of_covered fun i => by
    fin_cases i
    exacts [⟨.inl false, by simp [S], rfl⟩, ⟨.inl true, by simp [S], rfl⟩, ⟨u, by simp [S], hu⟩]
  have h2 : imageHalfSupportIntegral y ({.inr e} ∪ S) ≤ halfSupportIntegral ![0, !₂[0, L], !₂[ξ e, 0]] := volume_le_half_support_of_mem_hull fun p hp => by
    simp only [S, mem_union, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩,
      subset_convexHull ℝ _ ⟨1, rfl⟩, hu ▸ horizontal_point_mem_triangle h0 hm]
  rw [half_support_integral_right_triangle hL, abs_of_nonneg h0] at h1
  rw [half_support_integral_right_triangle hL, abs_of_nonneg (h0.trans hm)] at h2
  rw [← log_support_size_eq_log_quotient] at ht
  refine (quotient_value_antitone G _ y fun p => ?_).trans (ht.trans ?_)
  · rcases p with (_ | _) | e' <;> simp [refineOn, partialCoordinateSetoids] <;> split_ifs <;> simp_all
  · nlinarith [log_support_card_nonneg T (.inr e)]

private theorem exists_partial_value_bound (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), trapezoidPositions ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ partialCoordinateSetoids T D u ≤ coordinateSetoid T (.inr e)) ∧
      quotientValue G (supportRestriction T) (trapezoidPositions ξ L) (partialCoordinateSetoids T D) ≤
        logFiberCard T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 +
          (∫ s in (0 : ℝ)..m, supportEnvelope T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, ?_, le_rfl, h.hYNonneg3, fun e _ => ⟨(h.range e).1, left_setoid_le_edge_setoid h e⟩, ?_⟩
    · ext i; fin_cases i <;> simp [trapezoidPositions]
    · have := empty_coordinate_value_le (T := T) (ξ := ξ) G hL
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hL,
        intervalIntegral.integral_same]
      linarith
  | insert a s _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hMaxSpec, hs⟩ := ih
    obtain ⟨hMaxWitness, hk⟩ := hMaxSpec a hmax
    refine ⟨.inr a, ξ a, rfl, (h.range a).1, (h.range a).2,
      fun e he => ⟨he a (mem_insert_self a s), ?_⟩, ?_⟩
    · simpa [partialCoordinateSetoids] using edge_setoid_mono h (he a (mem_insert_self a s))
    · have hWitnessAux := insert_coordinate_value_le h G hL s a hu h0 hMaxWitness hk
      have hint := integral_envelope_increment_le (T := T) hMaxWitness
      have hla : logFiberCard T (.inr a) ≤ logFiberCard T (.inl false) := by
        rw [log_support_size_eq_log_quotient, log_support_size_eq_log_quotient]; exact log_quotient_card_antitone (left_setoid_le_edge_setoid h a)
      have hsq : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      linarith [mul_le_mul_of_nonneg_left hla (sub_nonneg.2 hsq)]

theorem triangle_value_le_envelope_cost (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (mkLabeled T (trapezoidPositions ξ L)) ≤
      L * logFiberCard T (.inl false) + layerIntegral T ξ + logFiberCard T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hm, -, hs⟩ := exists_partial_value_bound h G hL.le univ
  have hq : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) :=
    (sqrt_sq_add_bounds hL).2.trans (by gcongr <;> assumption)
  have e : logFiberCard T (.inl false) * Y ^ 2 / (4 * L) =
      logFiberCard T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by field_simp; ring
  rw [val_eq_support_quotient_value, e]
  refine (quotient_value_antitone G _ _ fun p => ?_).trans (hs.trans ?_)
  · rcases p with (_ | _) | e <;> simp [partialCoordinateSetoids]
  · nlinarith [mul_le_mul_of_nonneg_left hq (log_support_card_nonneg T (.inl false)),
      half_integral_le_envelope_cost (T := T) (fun e => (h.range e).2) h0 hm]

end AuxiliaryTheory.PlanarValuation.Measure2
