module

public import AbcConjecture.Foundations.Tiling.Splitting
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength
public import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Domination

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.GaussianLevels

section len
variable {M : Len.{0} ℚ}

theorem rel_modular {A B K : M.toPP.Sub Unit} (hA : K ≤ A) (hB : K ≤ B) :
    M.rel (A ⊔ B) K + M.rel (A ⊓ B) K = M.rel A K + M.rel B K := by
  rw [M.rel_add hB le_sup_right, M.rel_add (le_inf hA hB) (inf_le_left : A ⊓ B ≤ A), M.rel_sup_left, M.rel_inf]
  ring

theorem rel_sup_le_add (A B S : M.toPP.Sub Unit) : M.rel (A ⊔ B) S ≤ M.rel A S + M.rel B S := by
  refine (M.rel_triangle _ (S ⊔ B) _).trans (add_le_add (M.rel_sup_le A S B) ?_)
  rw [M.rel_sup_left']

variable {A B S T : M.toPP.Sub Unit} (W : Window M A B)

theorem rel_read (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.N.rel (W.read Unit S) (W.read Unit T) = M.rel S T :=
  W.rel_read Unit S T (by rwa [PP.Sub.pow_unit]) (by rwa [PP.Sub.pow_unit]) (by rwa [PP.Sub.pow_unit])
    (by rwa [PP.Sub.pow_unit])

theorem read_inf (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T :=
  W.read_inf Unit S T (by rwa [PP.Sub.pow_unit]) (by rwa [PP.Sub.pow_unit]) (by rwa [PP.Sub.pow_unit])
    (by rwa [PP.Sub.pow_unit])

theorem val_read (hS : B ≤ S) (hS' : S ≤ A) : val (W.read Unit S) = (M.rel S B).toReal := by
  have bot : W.read Unit B = ⊥ := by simpa only [PP.Sub.pow_unit] using W.read_bot Unit
  rw [FiniteLengthSystem.val_eq_length, FiniteLengthSystem.lg, ← bot, rel_read W hS hS' le_rfl (hS.trans hS')]

theorem mass_window (h : B ≤ A) : mass (W.N.Sub Unit) = (M.rel A B).toReal := by
  have top : W.read Unit A = ⊤ := by simpa only [PP.Sub.pow_unit] using W.read_top Unit
  rw [mass, ← top, val_read W h le_rfl]

theorem le_of_read_le (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A)
    (h : W.read Unit S ≤ W.read Unit T) : S ≤ T :=
  M.strict (by rw [← rel_read W hS hS' hT hT', W.N.rel_of_le h])

end len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : HeightedRankFunction E E}

section order
variable (ρ : LengthRealization r)

theorem K_le_part (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.part e b a :=
  (ρ.isGLB_cut _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem part_le_member (e : E) (b c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ρ.part e b ⟨0, c⟩ ≤ ρ.U ⟨y • e, c - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa [ray] using (ρ.isGLB_cut ⟨0, 0⟩ (ray 0 e) c b).1 ⟨y, hy, rfl⟩

theorem part_le_plain (e : E) (b c : ℝ) : ρ.part e b ⟨0, c⟩ ≤ ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using part_le_member ρ e b c le_rfl

theorem part_le_col (e : E) (b c : ℝ) : ρ.part e b ⟨0, c + b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using part_le_member ρ e b (c + b) zero_le_one

theorem part_mono (e : E) {b b' c c' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.part e b ⟨0, c⟩ ≤ ρ.part e b' ⟨0, c'⟩ :=
  ρ.cut_mono _ _ hc hb

theorem part_smul (e : E) {y : ℝ} (hy : 0 < y) (b c : ℝ) : ρ.part (y • e) (y * b) ⟨0, c⟩ = ρ.part e b ⟨0, c⟩ := by
  refine (ρ.isGLB_cut _ _ _ _).unique ?_
  convert ρ.isGLB_cut ⟨0, 0⟩ (ray 0 e) c b using 1
  ext A
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z * y, mul_nonneg hz hy.le, by simp only [ray, smul_smul, mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / y, div_nonneg hz hy.le, ?_⟩
    simp only [ray, smul_smul, ← mul_assoc, div_mul_cancel₀ z hy.ne']

def tail (e : E) (b : ℝ) : ℝ := (ρ.M.rel (ρ.part e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal

theorem tail_nonneg (e : E) (b : ℝ) : 0 ≤ tail ρ e b := ENNReal.toReal_nonneg

abbrev LevelSubquotient : Type 1 := Window ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)

end order

variable (h : Framed r) (ρ : LengthRealization r)
include h

theorem rel_col (ξ : E) (c : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2 / 2)) := by
  rw [ρ.M.rel_sup_left, ρ.rel_one, h.one_eq, sub_zero, sub_zero]

theorem rel_plain : ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by simp [rel_col h]

theorem nonempty_window₂ : Nonempty (LevelSubquotient ρ) := exists_window _ _ _ le_sup_right (by simp [rel_plain h])

theorem rel_part_ne_top (e : E) (b c : ℝ) : ρ.M.rel (ρ.part e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [rel_col h]; exact ENNReal.ofReal_ne_top) (ρ.M.rel_mono_left (part_le_plain ρ e b c) _)

theorem ofReal_tail (e : E) (b : ℝ) : ENNReal.ofReal (tail ρ e b) = ρ.M.rel (ρ.part e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (rel_part_ne_top h ρ e b 0)

theorem tail_anti (e : E) : Antitone (tail ρ e) := fun _ _ hb =>
  ENNReal.toReal_mono (rel_part_ne_top h ρ e _ 0) (ρ.M.rel_mono_left (part_mono ρ e le_rfl hb) _)

theorem tail_le_one (e : E) (b : ℝ) : tail ρ e b ≤ 1 := by
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← rel_plain h ρ]
  exact ρ.M.rel_mono_left (part_le_plain ρ _ _ _) _

theorem tail_le (e : E) (b : ℝ) : tail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b) := by
  have := ρ.M.rel_mono_left (part_le_col ρ e b (-b)) (ρ.K ⟨0, 0⟩)
  rw [neg_add_cancel, rel_col h, add_comm, Real.exp_add] at this
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this

private theorem tail_add (e : E) (b b' : ℝ) : tail ρ e b + tail ρ (-e) b' =
    (ρ.M.rel (ρ.part e b ⟨0, 0⟩ ⊔ ρ.part (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) +
      ρ.M.rel (ρ.part e b ⟨0, 0⟩ ⊓ ρ.part (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal := by
  rw [rel_modular (K_le_part ρ _ _ _) (K_le_part ρ _ _ _),
    ENNReal.toReal_add (rel_part_ne_top h ρ _ _ _) (rel_part_ne_top h ρ _ _ _), tail, tail]

theorem one_le_tail_add (e : E) (b : ℝ) : 1 ≤ tail ρ e b + tail ρ (-e) (-b) := by
  rw [tail_add h, h.part_sup, rel_plain h, ENNReal.toReal_add ENNReal.one_ne_top
    (ne_top_of_le_ne_top (rel_part_ne_top h ρ _ _ _) (ρ.M.rel_mono_left inf_le_left _))]
  simp

theorem tail_add_le_one (e : E) {b b' : ℝ} (hb : b' < b) : tail ρ e b + tail ρ (-e) (-b') ≤ 1 := by
  have indep : ρ.part e b ⟨0, 0⟩ ⊓ ρ.part (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.part_indep ρ e hb (fun _ : Unit => ⟨0, 0⟩) (fun _ : Unit => ⟨0, 0⟩)
  rw [tail_add h, ρ.M.rel_of_le indep, add_zero]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← rel_plain h ρ]
  exact ρ.M.rel_mono_left (sup_le (part_le_plain ρ _ _ _) (part_le_plain ρ _ _ _)) _

theorem one_sub_tail_le (e : E) (b : ℝ) : 1 - tail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp b := by
  have h₁ := one_le_tail_add h ρ e b
  have h₂ := tail_le h ρ (-e) (-b)
  rw [norm_neg, neg_neg] at h₂
  linarith

variable {ρ} (W : LevelSubquotient ρ)

theorem mass_sub_unit_eq_one : mass (W.N.Sub Unit) = 1 := by rw [mass_window W le_sup_right, rel_plain h, ENNReal.toReal_one]

omit h in
theorem val_read_part (e : E) (b : ℝ) : val (W.read Unit (ρ.part e b ⟨0, 0⟩)) = tail ρ e b :=
  val_read W (K_le_part ρ _ _ _) (part_le_plain ρ _ _ _)

omit h in
private theorem steps_anti (e : E) : Antitone fun b => W.read Unit (ρ.part e b ⟨0, 0⟩) :=
  fun _ _ hb => (W.read Unit).mono (part_mono ρ e le_rfl hb)

private theorem steps_left (e : E) (b : ℝ) :
    W.read Unit (ρ.part e b ⟨0, 0⟩) = ⨅ b' ∈ Iio b, W.read Unit (ρ.part e b' ⟨0, 0⟩) := by
  refine le_antisymm (le_iInf₂ fun b' hb => steps_anti W e (le_of_lt hb)) ?_
  obtain ⟨S, hS, hS', eq⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.part e b' ⟨0, 0⟩))
  rw [PP.Sub.pow_unit] at hS hS'
  refine eq ▸ (W.read Unit).mono ((ρ.cut_left h.shifts _ _ _ _).2 ?_)
  rintro _ ⟨b', hb, rfl⟩
  exact le_of_read_le W hS hS' (K_le_part ρ e b' ⟨0, 0⟩) (part_le_plain ρ _ _ _) (eq ▸ iInf₂_le b' hb)

private theorem steps_top (e : E) : ⨆ b, W.read Unit (ρ.part e b ⟨0, 0⟩) = ⊤ := by
  refine RkLat.eq_top_of_le_val ?_
  have lim : Tendsto (fun b => 1 - Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) atBot (𝓝 1) := by
    simpa using (Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_sub 1
  rw [mass_sub_unit_eq_one h]
  refine le_of_tendsto' lim fun b => le_trans ?_ (ValLat.val_le_val (le_iSup _ b))
  rw [val_read_part]
  linarith [one_sub_tail_le h ρ e b]

private theorem steps_bot (e : E) : ⨅ b, W.read Unit (ρ.part e b ⟨0, 0⟩) = ⊥ := by
  refine RkLat.eq_bot_of_val_le ?_
  have lim : Tendsto (fun b => Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp (‖e‖ ^ 2 / 2))
  refine ge_of_tendsto' lim fun b => le_trans (ValLat.val_le_val (iInf_le _ b)) ?_
  rw [val_read_part]
  exact tail_le h ρ e b

omit h in
private theorem integrableOn_mul_exp_neg (C : ℝ) : IntegrableOn (fun a : ℝ => a * (C * Real.exp (-a))) (Ioi 0) := by
  have := (Real.GammaIntegral_convergent (s := 2) two_pos).const_mul C
  refine IntegrableOn.congr_fun this (fun a _ => ?_) measurableSet_Ioi
  norm_num
  ring

private theorem steps_sqPos (e : E) : IntegrableOn (fun a => a * tail ρ e a) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_mul_exp_neg (Real.exp (‖e‖ ^ 2 / 2)))
    (measurable_id.mul (tail_anti h ρ e).measurable).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (tail_nonneg ρ e a))]
  exact mul_le_mul_of_nonneg_left (tail_le h ρ e a) (le_of_lt ha)

private theorem steps_sqNeg (e : E) : IntegrableOn (fun a => a * (1 - tail ρ e a)) (Iio 0) := by
  have int : IntegrableOn (fun a : ℝ => -a * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp a)) (Iio 0) := by
    simpa using (integrableOn_mul_exp_neg (Real.exp (‖e‖ ^ 2 / 2))).comp_neg
  refine Integrable.mono' int
    (measurable_id.mul ((tail_anti h ρ e).measurable.const_sub 1)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
  rw [norm_mul, Real.norm_of_nonpos (le_of_lt ha), Real.norm_of_nonneg (sub_nonneg.2 (tail_le_one h ρ e a))]
  exact mul_le_mul_of_nonneg_left (one_sub_tail_le h ρ e a) (neg_nonneg.2 (le_of_lt ha))

theorem isFil_level (e : E) : IsFil fun b => W.read Unit (ρ.part e b ⟨0, 0⟩) where
  anti := steps_anti W e
  left := steps_left h W e
  top := steps_top h W e
  bot := steps_bot h W e
  sqPos := by simpa only [val_read_part] using steps_sqPos h e
  sqNeg := by simpa only [val_read_part, mass_sub_unit_eq_one h] using steps_sqNeg h e

def level (e : E) : Fil (W.N.Sub Unit) := Fil.of _ (isFil_level h W e)

theorem level_step (e : E) (b : ℝ) : (level h W e).step b = W.read Unit (ρ.part e b ⟨0, 0⟩) := rfl

theorem law_level_Ici (e : E) (b : ℝ) : (level h W e).law.real (Ici b) = tail ρ e b := by
  rw [Fil.law_Ici, level_step, val_read_part]

instance (e : E) : IsProbabilityMeasure (level h W e).law :=
  isProbabilityMeasure_iff_real.2 (by rw [Fil.law_univ, mass_sub_unit_eq_one h])

instance (ξ η : E) : IsProbabilityMeasure (Fil.law2 (level h W ξ) (level h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [Fil.jointLaw_univ, mass_sub_unit_eq_one h])

end AbcFoundations.Tiling.GaussianLevels
