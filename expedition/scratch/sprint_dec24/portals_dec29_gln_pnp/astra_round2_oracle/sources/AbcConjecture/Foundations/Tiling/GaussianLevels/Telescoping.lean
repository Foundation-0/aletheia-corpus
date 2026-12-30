module

public import AbcConjecture.Foundations.Tiling.GaussianLevels.Level

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.GaussianLevels

def weight (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def stair (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => weight (φ b) b x

section stair
variable {φ : ℝ → ℝ}

theorem measurable_weight (c b : ℝ) : Measurable (weight c b) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem lintegral_weight (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, weight c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [← lintegral_indicator_const measurableSet_Ici]
  rfl

theorem stair_insert (b : ℝ) (B : Finset ℝ) (x : ℝ) : stair φ (insert b B) x = weight (φ b) b x ⊔ stair φ B x :=
  Finset.sup_insert

theorem measurable_stair (B : Finset ℝ) : Measurable (stair φ B) := by
  induction B using Finset.induction_on with
  | empty => exact measurable_const
  | insert b B _ ih => exact funext (stair_insert b B) ▸ (measurable_weight _ _).sup ih

theorem stair_le (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) : stair φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold weight
    split_ifs with hb
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb))
    · exact zero_le

theorem weight_inf_stair (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) (x : ℝ) : weight (φ b) b x ⊓ stair φ B x = weight (φ b') b x := by
  by_cases hx : b ≤ x
  · have top : stair φ B x = ENNReal.ofReal (Real.exp (φ b')) := by
      refine le_antisymm (Finset.sup_le fun c hc => ?_) (Finset.le_sup_of_le hb' (ite_eq_left (hb.trans hx)).ge)
      rw [weight, ite_eq_left (((last c hc).trans hb).trans hx)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ (last c hc)))
    rw [top, weight, weight, ite_eq_left hx, ite_eq_left hx,
      inf_eq_right.2 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)))]
  · simp [weight, hx]

theorem lintegral_exp_le_iSup (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤ ⨆ t : Finset ℚ, ∫⁻ x, stair φ (t.image (↑)) x ∂μ := by
  have mono : Monotone fun t : Finset ℚ => stair φ (t.image (↑)) :=
    fun _ _ hst _ => Finset.sup_mono (Finset.image_subset_image hst)
  rw [← lintegral_iSup_directed_of_measurable (fun _ => measurable_stair _) mono.directed_le]
  refine lintegral_mono fun x => ?_
  obtain ⟨u, -, lt, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
  have cont : Continuous fun y => ENNReal.ofReal (Real.exp (φ y)) := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto' ((cont.tendsto x).comp lim) fun n => le_iSup_of_le {u n} ?_
  simp [stair, weight, (lt n).le]

end stair

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : HeightedRankFunction E E}

def stack (ρ : LengthRealization r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.part e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem stack_insert (ρ : LengthRealization r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    stack ρ e φ (insert b B) = ρ.part e b ⟨0, φ b⟩ ⊔ stack ρ e φ B := by
  rw [stack, Finset.sup_insert, sup_assoc, stack]

theorem K_le_stack (ρ : LengthRealization r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.K ⟨0, 0⟩ ≤ stack ρ e φ B := le_sup_right

theorem part_le_stack (ρ : LengthRealization r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.part e b ⟨0, φ b⟩ ≤ stack ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.part e b ⟨0, φ b⟩) hb)

variable (h : Framed r) {ρ : LengthRealization r} (W : LevelSubquotient ρ) {φ : ℝ → ℝ}
include h

theorem rel_part_eq (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.part e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, weight c b x ∂(level h W e).law := by
  rw [lintegral_weight, h.rel_part_height, ← ofReal_tail h, ← law_level_Ici h W, ofReal_measureReal]

theorem part_inf_stack (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) : ρ.part e b ⟨0, φ b⟩ ⊓ stack ρ e φ B = ρ.part e b ⟨0, φ b'⟩ := by
  refine le_antisymm (le_trans (inf_le_inf_left _ ?_) (h.part_inf_le ρ e b _ ⟨0, φ b'⟩))
    (le_inf (part_mono ρ e (hφ hb) le_rfl) ((part_mono ρ e le_rfl hb).trans (part_le_stack ρ e φ hb')))
  refine sup_le (Finset.sup_le fun c hc => (part_mono ρ e (hφ (last c hc)) le_rfl).trans ?_) le_sup_right
  exact part_le_plain ρ e c _

theorem rel_stack (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (stack ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, stair φ B x ∂(level h W e).law := by
  induction B using Finset.induction_on_max with
  | empty => simp [stack, stair, ρ.M.rel_self]
  | insert b B hB ih =>
    rcases B.eq_empty_or_nonempty with rfl | ne
    · simp [stack, stair, ρ.M.rel_sup_left, rel_part_eq h W]
    have hb' := B.max'_mem ne
    have lengths := rel_modular (K_le_part ρ e b ⟨0, φ b⟩) (K_le_stack ρ e φ B)
    rw [← stack_insert, part_inf_stack h hφ e hb' B.le_max' (hB _ hb').le, ih, rel_part_eq h W e b (φ b),
      ← lintegral_add_left (measurable_weight _ _)] at lengths
    refine (ENNReal.add_left_inj (rel_part_ne_top h ρ e b (φ (B.max' ne)))).1 (lengths.trans ?_)
    rw [rel_part_eq h W, ← lintegral_add_left (measurable_stair _)]
    refine lintegral_congr fun x => ?_
    rw [stair_insert, ← weight_inf_stair hφ hb' B.le_max' (hB _ hb').le, max_add_min]

theorem rel_eq_lintegral (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit} (hK : ρ.K ⟨0, 0⟩ ≤ T)
    (below : ∀ b, ρ.part e b ⟨0, φ b⟩ ≤ T) (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (stack ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(level h W e).law := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) ?_
  · obtain ⟨B, hB⟩ := span ε (by exact_mod_cast hε)
    refine (ρ.M.rel_triangle T (stack ρ e φ B) _).trans ?_
    rw [add_comm, rel_stack h W hφ]
    exact add_le_add (lintegral_mono (stair_le hφ B)) hB
  · refine (lintegral_exp_le_iSup hφ' _).trans (iSup_le fun t => ?_)
    rw [← rel_stack h W hφ]
    exact ρ.M.rel_mono_left (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem lintegral_exp_level (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(level h W e).law = ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  have := rel_eq_lintegral h W (φ := fun b => 0 + b) (fun _ _ hb => by simpa using hb) (by fun_prop) e
    le_sup_right (fun b => part_le_col ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.part_span ρ e 0 hε
      refine ⟨B, le_trans ?_ hB⟩
      simpa only [stack, sup_assoc, sup_idem] using
        ρ.M.rel_sup_le (ρ.U ⟨e, 0⟩) (stack ρ e (fun b => 0 + b) B) (ρ.K ⟨0, 0⟩)
  simpa only [rel_col h, zero_add] using this.symm

theorem exists_part_near_plain (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.part e b ⟨0, c⟩) ≤ ε := by
  have lim : Tendsto (fun b => ENNReal.ofReal (Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b))) atBot (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_mul (Real.exp c))
  obtain ⟨b, hb⟩ := (lim.eventually (ge_mem_nhds hε)).exists
  refine ⟨b, le_trans ?_ hb⟩
  have add := ρ.M.rel_add (K_le_part ρ e b ⟨0, c⟩) (part_le_plain ρ e b c)
  rw [rel_col h, h.rel_part_height, ← ofReal_tail h, ← ENNReal.ofReal_mul (Real.exp_pos c).le] at add
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top add.symm,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (tail_nonneg ρ e b))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (one_sub_tail_le h ρ e b) (Real.exp_pos c).le
  simpa [mul_sub] using this

theorem rel_two (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(level h W ξ).law := by
  rw [← ρ.M.rel_sup_left]
  refine rel_eq_lintegral h W (φ := fun x => max (x + β) β')
    (fun _ _ hb => max_le_max_right _ (by simpa using hb)) (by fun_prop) ξ le_sup_right (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (part_le_plain ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (part_le_col ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.part_span ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b, hb⟩ := exists_part_near_plain h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b B, ?_⟩
  set φ : ℝ → ℝ := fun x => max (x + β) β'
  have h₁ : ρ.M.rel (ρ.U ⟨ξ, β⟩) (stack ρ ξ φ (insert b B)) ≤ ε / 2 := by
    refine (ρ.M.rel_anti_right _ (sup_le (Finset.sup_le fun c hc => ?_) (K_le_stack ρ ξ φ _))).trans hB
    exact (part_mono ρ ξ ((add_comm β c).trans_le (le_max_left _ _)) le_rfl).trans
      (part_le_stack ρ ξ φ (Finset.mem_insert_of_mem hc))
  have h₂ : ρ.M.rel (ρ.U ⟨0, β'⟩ ⊔ ρ.K ⟨0, 0⟩) (stack ρ ξ φ (insert b B)) ≤ ε / 2 :=
    (ρ.M.rel_anti_right _ ((part_mono ρ ξ (le_max_right _ _) le_rfl).trans
      (part_le_stack ρ ξ φ (Finset.mem_insert_self b B)))).trans hb
  rw [sup_assoc, ← ENNReal.add_halves ε]
  exact (rel_sup_le_add _ _ _).trans (add_le_add h₁ h₂)

end AbcFoundations.Tiling.GaussianLevels
