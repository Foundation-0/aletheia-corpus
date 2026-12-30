module

public import AbcConjecture.Foundations.Tiling.FiltrationPartyEnds
public import AbcConjecture.Foundations.Tiling.EvenCover
public import AbcConjecture.Foundations.Tiling.ModelAtZeroLaws
public import AbcConjecture.Foundations.Tiling.TileCover.DeterministicEnds

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace AbcFoundations.Tiling.TileCover

variable {I I' : Finset Bit} {x x' : LeveledPartitionParty Bit} {j : ℕ} {E E' : Finset ℝ}

private theorem breaksIn_erase (h : BreaksIn x E) (h' : BreaksIn x E') {e : ℝ} (he : e ∉ E') :
    BreaksIn x (E.erase e) := by
  refine ⟨fun u hu => h.1 u (mem_of_mem_erase hu), fun s t hs hst H => ?_⟩
  have hE : ∀ u ∈ E, u ≠ e → u < s ∨ t ≤ u := fun u hu hne => H u (mem_erase.2 ⟨hne, hu⟩)
  by_cases hin : e < s ∨ t ≤ e
  · exact h.2 s t hs hst fun u hu => if hu' : u = e then hu' ▸ hin else hE u hu hu'
  obtain ⟨hse, het⟩ : s ≤ e ∧ e < t := by simpa [not_or] using hin
  obtain ⟨e', he', hmin⟩ := exists_min_image ((insert t E').filter (e < ·)) id ⟨t, by simp [het]⟩
  have hee' : e < e' := (mem_filter.1 he').2
  have he't : e' ≤ t := hmin t (by simp [het])
  have h₁ : x s = x e := h.2 s e hs hse fun u hu =>
    if hu' : u = e then .inr hu'.ge else (hE u hu hu').imp_right (het.le.trans ·)
  have h₂ : x e = x e' := h'.2 e e' (hs.trans_le hse) hee'.le fun u hu =>
    (lt_or_gt_of_ne fun H : u = e => he (H ▸ hu)).imp_right fun H => hmin u (by simp [hu, H])
  have h₃ : x e' = x t := h.2 e' t (hs.trans_le (hse.trans hee'.le)) he't fun u hu =>
    if hu' : u = e then .inl (hu' ▸ hee') else (hE u hu hu').imp_left (·.trans_le (hse.trans hee'.le))
  exact h₁.trans (h₂.trans h₃)

open Classical in
private theorem breaksIn_filter (E : Finset ℝ) (h : BreaksIn x E) :
    BreaksIn x (E.filter fun e => ∀ E', BreaksIn x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hall : ∀ e ∈ E, ∀ E', BreaksIn x E' → e ∈ E'
    · rwa [filter_true_of_mem hall]
    push Not at hall
    obtain ⟨e, heE, E', hE', he⟩ := hall
    have := ih (E.erase e) (erase_ssubset heE) (breaksIn_erase h hE' he)
    rwa [filter_erase, erase_eq_of_notMem] at this
    exact fun H => he ((mem_filter.1 H).2 E' hE')

theorem breaksIn_breakPoints_of_breaksIn (h : BreaksIn x E) : BreaksIn x (breakPoints x) := by
  have h' : ∃ E, BreaksIn x E := ⟨E, h⟩
  rw [breakPoints, dite_eq_left h']
  exact breaksIn_filter _ h'.choose_spec

theorem breaksIn_breakPoints_of_plus (hx : x.Plus) : BreaksIn x (breakPoints x) := breaksIn_breakPoints_of_breaksIn (exists_breaksIn hx).choose_spec

theorem breakPoints_subset_of_breaksIn (h : BreaksIn x E) : breakPoints x ⊆ E := by
  classical
  intro e he
  rw [breakPoints, dite_eq_left ⟨E, h⟩] at he
  exact (mem_filter.1 he).2 E h

theorem pos_of_mem_breakPoints {e : ℝ} (he : e ∈ breakPoints x) : 0 < e := by
  by_cases h : ∃ E, BreaksIn x E
  · exact (breaksIn_breakPoints_of_breaksIn h.choose_spec).1 e he
  · simp [breakPoints, dite_eq_right h] at he

theorem zero_of_pos {t : ℝ} (ht : 0 < t) : (LeveledPartitionParty.zero : LeveledPartitionParty Bit) t = ⊤ := by
  simp [LeveledPartitionParty.zero, LeveledPartitionParty.F, ht.not_ge]

theorem breakPoints_zero : breakPoints LeveledPartitionParty.zero = ∅ :=
  subset_empty.1 (breakPoints_subset_of_breaksIn ⟨by simp, fun _ _ hs hst _ => by rw [zero_of_pos hs, zero_of_pos (hs.trans_le hst)]⟩)

theorem latWt_zero : latWt LeveledPartitionParty.zero I j = 0 := by
  rw [latWt, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => by
    simp only [zero_of_pos ht, logLabelCount_top]]
  simp

private theorem breaksIn_scale (h : BreaksIn x E) {y : ℝ} (hy : 0 < y) :
    BreaksIn (x.scale y) (E.image (y * ·)) := by
  refine ⟨fun u hu => ?_, fun s t hs hst H => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hu
    exact mul_pos hy (h.1 e he)
  · refine h.2 _ _ (div_pos hs hy) (by gcongr) fun e he => ?_
    rw [lt_div_iff₀' hy, div_le_iff₀' hy]
    exact H _ (mem_image_of_mem _ he)

theorem mul_mem_breakPoints_scale_iff (hx : x.Plus) {y : ℝ} (hy : 0 < y) {e : ℝ} : y * e ∈ breakPoints (x.scale y) ↔ e ∈ breakPoints x := by
  have h₁ := breaksIn_scale (breaksIn_breakPoints_of_plus hx) hy
  have h₂ := breaksIn_scale (breaksIn_breakPoints_of_breaksIn h₁) (inv_pos.2 hy)
  have hx' : (x.scale y).scale y⁻¹ = x := funext fun t => by
    rw [LeveledPartitionParty.scale, LeveledPartitionParty.scale, div_inv_eq_mul, mul_div_cancel_right₀ _ hy.ne']
  rw [hx'] at h₂
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e', he', h'⟩ := mem_image.1 (breakPoints_subset_of_breaksIn h₁ h)
    exact mul_left_cancel₀ hy.ne' h' ▸ he'
  · obtain ⟨e', he', rfl⟩ := mem_image.1 (breakPoints_subset_of_breaksIn h₂ h)
    rwa [mul_inv_cancel_left₀ hy.ne']

theorem latWt_scale {y : ℝ} (hy : 0 < y) : latWt (x.scale y) I j = y * latWt x I j := by
  have h := integral_comp_mul_right_Ioi (fun t => logLabelCount (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  simp only [latWt, LeveledPartitionParty.scale, div_eq_mul_inv _ y, h]
  ring

theorem exists_levels (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ), StrictMono e ∧ e 0 = 0 ∧
    univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), ?_, rfl, ?_⟩
  · exact Fin.strictMono_cons.2 ⟨fun α => hE _ (E.orderEmbOfFin_mem rfl α), (E.orderEmbOfFin rfl).strictMono⟩
  · simp only [Fin.cons_succ]
    exact E.image_orderEmbOfFin_univ rfl

theorem wd_pos (j : ℕ) : 0 < wd j := by unfold wd; positivity

theorem wd_sq (j : ℕ) : wd j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_wd_mul : Tendsto (fun j : ℕ => wd j * (j + 1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).comp (tendsto_add_atTop_nat 1)
  have h' := (h.const_mul 4).sqrt
  rw [mul_zero, Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  rw [Real.sqrt_eq_iff_mul_self_eq (by simp only [Function.comp]; positivity) (by have := wd_pos j; positivity),
    ← sq, mul_pow, wd_sq]
  simp only [Function.comp]
  push_cast
  field_simp
  ring

theorem tendsto_wd : Tendsto wd atTop (𝓝 0) :=
  squeeze_zero (fun j => (wd_pos j).le)
    (fun j => le_mul_of_one_le_right (wd_pos j).le (le_add_of_nonneg_left j.cast_nonneg)) tendsto_wd_mul

theorem add_of_pos {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t := ite_eq_right ht.not_ge

theorem latWt_add (hd : Disjoint I I') (hx : ChainPartitionOn I x) (hx' : ChainPartitionOn I' x') : ∃ C : ℝ, ∀ j, #(I ∪ I') ≤ j →
    |latWt (x.add x') (I ∪ I') j - (latWt x I j + latWt x' I' j)| ≤ C * (wd j * (j + 1)) := by
  obtain ⟨C, hC⟩ := logLabelCount_inf I I' hd
  have hp := (hx.add hx').1.1
  have hE : ∀ e ∈ breakPoints x ∪ breakPoints x' ∪ breakPoints (x.add x'), 0 < e := fun e he => by
    simp only [mem_union] at he
    rcases he with (he | he) | he <;> exact pos_of_mem_breakPoints he
  obtain ⟨n, e, he, h0, hEe⟩ := exists_levels hE
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [latWt_eq_sum hp e he h0 (hEe ▸ (breaksIn_breakPoints_of_plus hp).mono subset_union_right hE),
    latWt_eq_sum hx.1.1 e he h0 (hEe ▸ (breaksIn_breakPoints_of_plus hx.1.1).mono (subset_union_left.trans subset_union_left) hE),
    latWt_eq_sum hx'.1.1 e he h0
      (hEe ▸ (breaksIn_breakPoints_of_plus hx'.1.1).mono (subset_union_right.trans subset_union_left) hE),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul, abs_of_pos (half_pos (wd_pos j))]
  calc _ ≤ wd j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (C * (j + 1)) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_))
          (half_pos (wd_pos j)).le
        have hα : 0 < e α.succ := h0 ▸ he α.succ_pos
        have hstep : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he α.castSucc_lt_succ).le
        obtain ⟨h₁, h₂⟩ := hC j hj _ _ (hx.2.pos _ hα) (hx'.2.pos _ hα)
        rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg hstep, add_of_pos hα, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 h₁)]
        exact mul_le_mul_of_nonneg_left (by linarith) hstep
    _ = _ := by rw [← sum_mul]; ring

theorem det_partyEndAtLevels (I : Finset Bit) (j : ℕ) (x : LeveledPartitionParty Bit) (E : Finset ℝ) :
    Det (partyEndAtLevels I j x E) fun ω => Option.rec ω fun e => ω.lab (x e) where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ h := by
    classical
    refine ite_eq_right fun H => h (funext ?_)
    rintro (_ | e)
    exacts [H.1, H.2 e]
  wt _ _ := rfl

theorem norm_level (a : ℝ) : ‖(!₂[a, 0] : E2)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem rad_partyEndAtLevels_le {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) : (partyEndAtLevels I j x E).rad ≤ R * wd j := by
  refine Real.iSup_le ?_ (mul_nonneg hR (wd_pos j).le)
  rintro (_ | e)
  · exact norm_zero.trans_le (mul_nonneg hR (wd_pos j).le)
  · refine (norm_level _).trans_le ?_
    rw [abs_mul, abs_of_pos (wd_pos j)]
    exact mul_le_mul_of_nonneg_right (h e e.2) (wd_pos j).le

theorem tendsto_rad_partyEnd (I : Finset Bit) (x : LeveledPartitionParty Bit) :
    Tendsto (fun j => (partyEnd I j x).rad) atTop (𝓝 0) := by
  have h := tendsto_wd.const_mul (∑ e ∈ breakPoints x, |e|)
  rw [mul_zero] at h
  exact squeeze_zero (fun j => End.rad_nonneg _) (fun j => rad_partyEndAtLevels_le (sum_nonneg fun _ _ => abs_nonneg _)
    fun e he => single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he) h

private theorem plain_of_zero {e : End (Words I j)} {ψ} (he : Det e ψ) (hd : ∀ l, e.d l = 0) (hw : e.w0 = 0)
    (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.Plain :=
  ⟨det_img he (Det.plain _) (fun l => .inl (hd l)) (fun l _ _ h => by rw [h () (hd l).symm]) hw.le,
    det_img (Det.plain _) he (fun _ => .inl rfl) (fun _ _ _ h => h₀ _ _ (h l₀ (hd l₀))) hw.ge⟩

theorem partyEnd_zero : (partyEnd I j LeveledPartitionParty.zero).Plain := by
  refine plain_of_zero (det_partyEndAtLevels _ _ _ _) ?_ (neg_eq_zero.2 latWt_zero) none fun _ _ h => h
  rintro (_ | ⟨e, he⟩)
  · rfl
  · simp [breakPoints_zero] at he

theorem partyEnd_flip : (partyEnd I j x).flip.Eqv (partyEnd I j x) := by
  have hd : ∀ l, (partyEnd I j x).flip.d l = (partyEnd I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [End.flip, partyEnd, partyEndAtLevels, refl2]
  exact ⟨det_img (det_partyEndAtLevels _ _ _ _).flip (det_partyEndAtLevels _ _ _ _) (fun l => .inr ⟨l, (hd l).symm⟩)
      (fun l _ _ h => h l (hd l).symm) le_rfl,
    det_img (det_partyEndAtLevels _ _ _ _) (det_partyEndAtLevels _ _ _ _).flip (fun l => .inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem partyEnd_pray (hx : x.Plus) {y : ℝ} (hy : 0 ≤ y) : (partyEnd I j (partitionRay x y)).Eqv ((partyEnd I j x).scale y) := by
  rcases hy.eq_or_lt with rfl | hy
  · have h : ((partyEnd I j x).scale 0).Plain :=
      plain_of_zero ((det_partyEndAtLevels _ _ _ _).scale 0) (fun l => zero_smul ℝ _) (zero_mul _) none fun _ _ h => h
    rw [partitionRay, ite_eq_left le_rfl]
    exact ⟨partyEnd_zero.1.trans h.2, h.1.trans partyEnd_zero.2⟩
  rw [partitionRay, ite_eq_right hy.not_ge]
  have hw : (partyEnd I j (x.scale y)).w0 = ((partyEnd I j x).scale y).w0 :=
    (congrArg Neg.neg (latWt_scale hy)).trans (mul_neg _ _).symm
  have hd : ∀ (e : breakPoints x) (e' : breakPoints (x.scale y)), y * e = e' →
      ((partyEnd I j x).scale y).d (some e) = (partyEnd I j (x.scale y)).d (some e') := fun e e' h => by
    ext i
    fin_cases i <;> simp [End.scale, partyEnd, partyEndAtLevels, ← h, mul_assoc]
  have hx' : ∀ (e e' : ℝ), y * e = e' → x.scale y e' = x e := fun e e' h => by
    rw [← h, LeveledPartitionParty.scale, mul_div_cancel_left₀ _ hy.ne']
  have h₀ : ((partyEnd I j x).scale y).d none = 0 := smul_zero y
  have down : ∀ e' : breakPoints (x.scale y), ∃ e : breakPoints x, y * e = e' := fun e' =>
    have h : y * (e' / y) = e' := mul_div_cancel₀ _ hy.ne'
    ⟨⟨e' / y, (mul_mem_breakPoints_scale_iff hx hy).1 (h.symm ▸ e'.2)⟩, h⟩
  refine ⟨det_img (det_partyEndAtLevels _ _ _ _) ((det_partyEndAtLevels _ _ _ _).scale y) ?_ ?_ hw.le,
    det_img ((det_partyEndAtLevels _ _ _ _).scale y) (det_partyEndAtLevels _ _ _ _) ?_ ?_ hw.ge⟩
  · rintro (_ | e')
    · exact .inl rfl
    · exact .inr ⟨some _, hd _ _ (down e').choose_spec⟩
  · rintro (_ | e') ω ω' h
    · exact h none h₀
    · obtain ⟨e, he⟩ := down e'
      change ω.lab (x.scale y e') = ω'.lab (x.scale y e')
      rw [hx' _ _ he]
      exact h (some e) (hd _ _ he)
  · rintro (_ | e)
    · exact .inl h₀
    · exact .inr ⟨some ⟨_, (mul_mem_breakPoints_scale_iff hx hy).2 e.2⟩, (hd _ _ rfl).symm⟩
  · rintro (_ | e) ω ω' h
    · exact h none h₀.symm
    · change ω.lab (x e) = ω'.lab (x e)
      rw [← hx' e _ rfl]
      exact h (some ⟨_, (mul_mem_breakPoints_scale_iff hx hy).2 e.2⟩) (hd _ _ rfl).symm

end AbcFoundations.Tiling.TileCover
