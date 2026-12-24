/- Reading edition
Defines exponential step functions and their finite suprema and relates step-span
relations to integrals against a measure. Expresses relations to K as Lebesgue integrals
of exponentials.
-/

module

public import P.Auxiliary.C.CoordinateTailFiltrationGaussian

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.IntervalModel2


def exponentialStep (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def toBoundedStep (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => exponentialStep (φ b) b x

section toBoundedStep
variable {φ : ℝ → ℝ}

private theorem indicator_eq (c b : ℝ) :
    exponentialStep c b = (Ici b).indicator fun _ => ENNReal.ofReal (Real.exp c) := by
  ext x; simp [exponentialStep, indicator_apply]

theorem measurable_exp_step (c b : ℝ) : Measurable (exponentialStep c b) := by
  rw [indicator_eq]; exact measurable_const.indicator measurableSet_Ici

theorem lintegral_exp_step (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, exponentialStep c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [indicator_eq, lintegral_indicator_const measurableSet_Ici]

theorem bounded_step_insert (b : ℝ) (B : Finset ℝ) (x : ℝ) :
    toBoundedStep φ (insert b B) x = exponentialStep (φ b) b x ⊔ toBoundedStep φ B x :=
  Finset.sup_insert

theorem measurable_bounded_step (B : Finset ℝ) : Measurable (toBoundedStep φ B) :=
  Monotone.measurable fun _ _ h => Finset.sup_mono_fun fun b _ => by
    unfold exponentialStep; split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; linarith)

theorem to_bounded_step_le (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) :
    toBoundedStep φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold exponentialStep; split_ifs with hb
    exacts [ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)), zero_le]

theorem exp_step_inf_bounded_step (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) (x : ℝ) :
    exponentialStep (φ b) b x ⊓ toBoundedStep φ B x = exponentialStep (φ b') b x := by
  unfold exponentialStep; split_ifs with hx
  · have hs : toBoundedStep φ B x = ENNReal.ofReal (Real.exp (φ b')) := le_antisymm
      (Finset.sup_le fun c hc => by
        rw [exponentialStep, if_pos ((last c hc).trans (hb.trans hx))]; gcongr; exact hφ (last c hc))
      ((if_pos (hb.trans hx)).symm.trans_le (Finset.le_sup (f := fun c => exponentialStep (φ c) c x) hb'))
    rw [hs, inf_eq_right]; gcongr; exact hφ hb
  · exact inf_le_left.antisymm zero_le

theorem lintegral_exp_le_iSup_rational_steps (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤
      ⨆ t : Finset ℚ, ∫⁻ x, toBoundedStep φ (t.image (↑)) x ∂μ := by
  calc _ ≤ ∫⁻ x, ⨆ t : Finset ℚ, toBoundedStep φ (t.image (↑)) x ∂μ := lintegral_mono fun x => by
        obtain ⟨u, -, hu, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
        exact le_of_tendsto'
          (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hφ)).tendsto x).comp lim)
          fun n => le_iSup_of_le {u n} (by simp [toBoundedStep, exponentialStep, (hu n).le])
    _ = _ := lintegral_iSup_directed_of_measurable (fun _ => measurable_bounded_step _)
        (Monotone.directed_le fun _ _ h _ => Finset.sup_mono (Finset.image_subset_image h))

end toBoundedStep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : TaggedMatrixRank E E}

def stepSpan (ρ : RankRealization r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.coordinateSubmodule e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem step_span_insert (ρ : RankRealization r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    stepSpan ρ e φ (insert b B) = ρ.coordinateSubmodule e b ⟨0, φ b⟩ ⊔ stepSpan ρ e φ B := by
  simp [stepSpan, sup_assoc]

theorem base_le_step_span (ρ : RankRealization r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) :
    ρ.K ⟨0, 0⟩ ≤ stepSpan ρ e φ B :=
  le_sup_right

theorem coordinate_le_step_span (ρ : RankRealization r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.coordinateSubmodule e b ⟨0, φ b⟩ ≤ stepSpan ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.coordinateSubmodule e b ⟨0, φ b⟩) hb)

variable (h : IsGaussianRank r) {ρ : RankRealization r} (W : UnitIntervalModel ρ) {φ : ℝ → ℝ}
include h

theorem rel_coordinate_eq_lintegral_step (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.coordinateSubmodule e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, exponentialStep c b x ∂(coordinateFiltration h W e).extendedGroupLaw := by
  rw [lintegral_exp_step, h.rel_cut_base_scale, ← ofReal_coordinate_tail h ρ, ← measure_real_Ici_eq_tail h W,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem coordinate_inf_step_span (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) :
    ρ.coordinateSubmodule e b ⟨0, φ b⟩ ⊓ stepSpan ρ e φ B = ρ.coordinateSubmodule e b ⟨0, φ b'⟩ :=
  le_antisymm ((h.cut_inf_start_le_cut ρ e b _ _).trans' (inf_le_inf_left _ (sup_le (Finset.sup_le
    fun c hc => (coordinate_mono ρ e (hφ (last c hc)) le_rfl).trans (coordinate_le_const_sup_base ρ e c _))
      le_sup_right)))
    (le_inf (coordinate_mono ρ e (hφ hb) le_rfl)
      ((coordinate_mono ρ e le_rfl hb).trans (coordinate_le_step_span ρ e φ hb')))

theorem rel_step_span_eq_lintegral (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (stepSpan ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, toBoundedStep φ B x ∂(coordinateFiltration h W e).extendedGroupLaw := by
  induction B using Finset.induction_on_max with
  | empty => simp [stepSpan, toBoundedStep, ρ.M.rel_self]
  | insert a s hlt ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [stepSpan, toBoundedStep, ρ.M.rel_sup_left] using rel_coordinate_eq_lintegral_step h W e a (φ a)
    have hPairAux := rel_sup_add_rel_inf (base_le_coordinate ρ e a ⟨0, φ a⟩) (base_le_step_span ρ e φ s)
    have key := exp_step_inf_bounded_step hφ (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le
    rw [coordinate_inf_step_span h hφ e (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le,
      ← step_span_insert, rel_coordinate_eq_lintegral_step h W, rel_coordinate_eq_lintegral_step h W, ih] at hPairAux
    refine (ENNReal.add_left_inj ?_).1 (hPairAux.trans ?_)
    · rw [← rel_coordinate_eq_lintegral_step h W]; exact rel_coordinate_submodule_ne_top h ρ e a _
    rw [← lintegral_add_left (measurable_exp_step _ _), ← lintegral_add_left (measurable_bounded_step _)]
    exact lintegral_congr fun x => by
      rw [bounded_step_insert, ← key]; exact (min_add_max _ _).symm.trans (add_comm _ _)

theorem rel_eq_lintegral_of_step_approx (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit}
    (hK : ρ.K ⟨0, 0⟩ ≤ T) (below : ∀ b, ρ.coordinateSubmodule e b ⟨0, φ b⟩ ≤ T)
    (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (stepSpan ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(coordinateFiltration h W e).extendedGroupLaw := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    ((lintegral_exp_le_iSup_rational_steps hφ' _).trans (iSup_le fun t => ?_))
  · obtain ⟨B, hB⟩ := span ε (ENNReal.coe_pos.2 hε)
    rw [add_comm]
    exact (ρ.M.rel_triangle _ _ _).trans (add_le_add hB
      ((rel_step_span_eq_lintegral h W hφ e B).trans_le (lintegral_mono (to_bounded_step_le hφ B))))
  · rw [← rel_step_span_eq_lintegral h W hφ]
    exact ρ.M.rel_mono_left (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem lintegral_exp_filtration (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(coordinateFiltration h W e).extendedGroupLaw =
      ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  simpa [rel_vector_sup_base h] using (rel_eq_lintegral_of_step_approx h W (φ := fun x => 0 + x) (monotone_id.const_add 0)
    (by fun_prop) e le_sup_right (fun b => coordinate_le_vector_sup_base ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.exists_finite_cut_sup_approx ρ e 0 hε
      exact ⟨B, (ρ.M.rel_mono_left (sup_le_sup_left (base_le_step_span ρ e _ B) _) _).trans
        ((ρ.M.rel_sup_left _ _).trans_le hB)⟩).symm

theorem exists_coordinate_approx_const (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.coordinateSubmodule e b ⟨0, c⟩) ≤ ε := by
  obtain ⟨δ, -, hδ, hOfRealLt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log δ - c - ‖e‖ ^ 2 / 2 := ⟨_, rfl⟩
  refine ⟨b, ((ENNReal.le_sub_of_add_le_right (rel_coordinate_submodule_ne_top h ρ e b c)
    (ρ.M.rel_add (base_le_coordinate ρ e b _) (coordinate_le_const_sup_base ρ e b c)).ge).trans (le_trans ?_ hOfRealLt.le))⟩
  have key : Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) = δ := by
    rw [← Real.exp_add, ← Real.exp_add, hb]; ring_nf; exact Real.exp_log (ENNReal.ofReal_pos.1 hδ)
  rw [rel_vector_sup_base h, h.rel_cut_base_scale, ← ofReal_coordinate_tail h ρ, ← ENNReal.ofReal_mul (Real.exp_pos c).le,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (coordinate_tail_nonneg ρ e b))]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [one_sub_tail_le_exp h ρ e b, Real.exp_pos c])

theorem rel_sup_eq_lintegral_exp_max (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(coordinateFiltration h W ξ).extendedGroupLaw := by
  rw [← ρ.M.rel_sup_left]
  refine rel_eq_lintegral_of_step_approx h W (φ := fun x => max (x + β) β')
    (fun a b hab => max_le_max_right β' (add_le_add_left hab β)) (by fun_prop) ξ le_sup_right
    (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (coordinate_le_const_sup_base ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (coordinate_le_vector_sup_base ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.exists_finite_cut_sup_approx ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b₀, hb₀⟩ := exists_coordinate_approx_const h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b₀ B, ?_⟩
  rw [sup_assoc, ← ENNReal.add_halves ε]
  refine (rel_sup_le_add2 _ _ _).trans (add_le_add ((ρ.M.rel_anti_right _ (sup_le
    (Finset.sup_le fun b hb => ?_) (base_le_step_span ρ ξ _ _))).trans hB)
    ((ρ.M.rel_anti_right _ ?_).trans hb₀))
  · exact (coordinate_mono ρ ξ (le_max_of_le_left (add_comm β b).le) le_rfl).trans
      (coordinate_le_step_span ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_of_mem hb))
  · exact (coordinate_mono ρ ξ (le_max_right _ _) le_rfl).trans
      (coordinate_le_step_span ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_self _ _))

end AuxiliaryTheory.PlanarValuation.IntervalModel2
