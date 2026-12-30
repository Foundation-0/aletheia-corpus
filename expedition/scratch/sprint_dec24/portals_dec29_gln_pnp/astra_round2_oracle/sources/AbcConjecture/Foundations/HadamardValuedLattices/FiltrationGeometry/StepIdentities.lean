module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationSum

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Fil.FilGeometry
variable {L : Type*} [RkLat L]

theorem inf_le_sum (x y : Fil L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (sum x y).step (a + b) := by
  rw [sum_step]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem sum_le {x y z : Fil L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : sum x y ≤ z := fun c => by
  rw [sum_step, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem sum_mono {x x' y y' : Fil L} (h : x ≤ x') (h' : y ≤ y') : sum x y ≤ sum x' y' :=
  sum_le fun a b => (inf_le_inf (h a) (h' b)).trans (inf_le_sum x' y' a b)

theorem sum_const (x : Fil L) (c : ℝ) : sum x (const c) = x.addConst c := by
  refine le_antisymm (sum_le fun a b => ?_) fun a => ?_
  · rcases le_or_gt b c with h | h
    · exact inf_le_left.trans (x.anti (by linarith))
    · rw [const_step_of_lt h, inf_bot_eq]; exact bot_le
  · have := inf_le_sum x (const c) (a - c) c
    rwa [const_step_of_le le_rfl, inf_top_eq, sub_add_cancel] at this

theorem addConst_sum_le (x y : Fil L) (c : ℝ) : sum (x.addConst c) y ≤ (sum x y).addConst c :=
  sum_le fun a b => by
    rw [addConst_step, addConst_step, ← sub_add_eq_add_sub]
    exact inf_le_sum x y (a - c) b

theorem addConst_sum (x y : Fil L) (c : ℝ) : sum (x.addConst c) y = (sum x y).addConst c := by
  refine le_antisymm (addConst_sum_le x y c) fun a => ?_
  have := addConst_sum_le (x.addConst c) y (-c) (a - c)
  rwa [addConst_addConst, add_neg_cancel, addConst_zero, addConst_step, sub_neg_eq_add, sub_add_cancel] at this

section Comp
variable {φ : ℝ → ℝ} (h : Lev φ) (x : Fil L) {a : ℝ}

theorem step_le_comp {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a :=
  le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb

theorem comp_step_of_iff {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c :=
  le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb)) (step_le_comp h x ((hc c).2 le_rfl))

theorem comp_step_of_forall (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ :=
  top_le_iff.1 (x.top ▸ iSup_le fun b => step_le_comp h x (ha b))

theorem comp_step_of_forall_lt (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun b hb => absurd hb (ha b).not_ge)

theorem comp_step_inf_le {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) : (comp φ h x).step a ⊓ S ≤ T := by
  rw [comp_step, iSup_subtype']
  rcases isEmpty_or_nonempty {b // b ∈ {b | a ≤ φ b}} with he | hne
  · simp
  · have dir : Directed (· ≤ ·) fun b : {b // b ∈ {b | a ≤ φ b}} => x.step b :=
      (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [inf_comm, RkLat.inf_iSup_of_directed dir]
    exact iSup_le fun b => (inf_comm S _).trans_le (hS b b.2)

end Comp

theorem comp_id (h : Lev id) (x : Fil L) : comp id h x = x := by
  ext a; exact comp_step_of_iff h x fun _ => Iff.rfl

theorem scale_eq_comp (t : ℝ≥0) (h : Lev fun a => t * a) (x : Fil L) : scale t x = comp _ h x := by
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · rw [scale_step, ite_eq_left rfl]
    rcases le_or_gt a 0 with ha | ha
    · rw [const_step_of_le ha, comp_step_of_forall h x fun b => by simpa using ha]
    · rw [const_step_of_lt ha, comp_step_of_forall_lt h x fun b => by simpa using ha]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [scale_step_of_ne ht, comp_step_of_iff h x fun b => (div_le_iff₀' pos).symm]

theorem clip_eq_comp (A : ℝ≥0) (h : Lev fun a => max (-A) (min A a)) (x : Fil L) : clip A x = comp _ h x := by
  ext a
  rw [step_clip_eq_ite]
  split_ifs with h₁ h₂
  · rw [comp_step_of_forall h x fun b => h₁.trans (le_max_left _ _)]
  · rw [comp_step_of_iff h x (c := a) fun b => by simp [h₁, h₂]]
  · rw [comp_step_of_forall_lt h x fun b =>
      max_lt (not_le.1 h₁) ((min_le_left _ _).trans_lt (not_le.1 h₂))]

theorem round_eq_comp {δ θ : ℝ} (hδ : 0 < δ) (h : Lev fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : Fil L) :
    round δ θ hδ x = comp _ h x := by
  ext a
  rw [round_step, comp_step_of_iff h x fun b => ?_]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ, le_sub_iff_add_le']

theorem ae_fst_le_snd_add {x y : Fil L} {δ : ℝ} (h : x ≤ y.addConst δ) : ∀ᵐ p ∂law2 x y, p.1 ≤ p.2 + δ := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂law2 x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a - δ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      jointLaw_Ici_prod_univ, jointLaw_Ici_prod_Ici, ← addConst_step, inf_eq_left.2 (h a), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge (sub_le_iff_le_add.1 hmem.2)⟩

theorem integrable_fst (x y : Fil L) : Integrable (fun p : ℝ × ℝ => p.1) (law2 x y) :=
  (memLp_fst x y).integrable one_le_two

theorem integrable_snd (x y : Fil L) : Integrable (fun p : ℝ × ℝ => p.2) (law2 x y) :=
  (memLp_snd x y).integrable one_le_two

theorem mean_eq_fst (x y : Fil L) : x.mean = ∫ p, p.1 ∂law2 x y := by
  rw [mean, ← map_fst_jointLaw x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem mean_eq_snd (x y : Fil L) : y.mean = ∫ p, p.2 ∂law2 x y := by
  rw [mean, ← map_snd_jointLaw x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem eq_of_le_of_mean {x y : Fil L} (h : x ≤ y) (hm : y.mean ≤ x.mean) : x = y := by
  have le : ∀ᵐ p ∂law2 x y, p.1 ≤ p.2 := by
    simpa using ae_fst_le_snd_add (δ := 0) (by rwa [addConst_zero])
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[law2 x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_fst x y) (integrable_snd x y) le]
    refine le_antisymm (integral_mono_ae (integrable_fst x y) (integrable_snd x y) le) ?_
    rwa [← mean_eq_fst, ← mean_eq_snd]
  have laws : x.law = y.law := by
    rw [← map_fst_jointLaw x y, ← map_snd_jointLaw x y]
    exact Measure.map_congr eq
  ext a
  exact ValLat.eq_of_le_of_val_le (h a) (by rw [← law_Ici, ← law_Ici, laws])

theorem mean_sum (x y : Fil L) : (sum x y).mean = x.mean + y.mean := by
  rw [mean, law_sum, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_fst x y) (integrable_snd x y), ← mean_eq_fst, ← mean_eq_snd]

theorem law_comp {φ : ℝ → ℝ} (h : Lev φ) (x : Fil L) : (comp φ h x).law = x.law.map φ := by
  have m := h.mono.measurable
  rw [law, law2_comp, law, Measure.map_map measurable_fst (by fun_prop), Measure.map_map m measurable_fst]
  rfl

theorem integrable_lev {φ : ℝ → ℝ} (h : Lev φ) (x : Fil L) : Integrable φ x.law := by
  have := (memLp_law (comp φ h x)).integrable one_le_two
  rw [law_comp] at this
  exact this.comp_measurable h.mono.measurable

theorem mean_comp {φ : ℝ → ℝ} (h : Lev φ) (x : Fil L) : (comp φ h x).mean = ∫ a, φ a ∂x.law := by
  rw [mean, law_comp, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

theorem comp_sum_assoc (φ ψ : ℝ → ℝ) (hφ : Lev φ) (hψ : Lev ψ) (h : Lev (φ + ψ)) (V x : Fil L) :
    sum (comp φ hφ V) (sum (comp ψ hψ V) x) = sum (comp (φ + ψ) h V) x := by
  refine (eq_of_le_of_mean (sum_le fun u v => comp_step_inf_le h V fun b hb => ?_) (le_of_eq ?_)).symm
  · calc V.step b ⊓ x.step v = V.step b ⊓ (V.step b ⊓ x.step v) := by rw [← inf_assoc, inf_idem]
      _ ≤ (comp φ hφ V).step (φ b) ⊓ ((comp ψ hψ V).step (ψ b) ⊓ x.step v) :=
        inf_le_inf (step_le_comp hφ V le_rfl) (inf_le_inf_right _ (step_le_comp hψ V le_rfl))
      _ ≤ (comp φ hφ V).step (φ b) ⊓ (sum (comp ψ hψ V) x).step (ψ b + v) := inf_le_inf_left _ (inf_le_sum ..)
      _ ≤ (sum (comp φ hφ V) (sum (comp ψ hψ V) x)).step (φ b + (ψ b + v)) := inf_le_sum ..
      _ ≤ (sum (comp φ hφ V) (sum (comp ψ hψ V) x)).step (u + v) :=
        Fil.anti _ (by rw [Pi.add_apply] at hb; linarith)
  · simp only [mean_sum, mean_comp, Pi.add_apply]
    rw [integral_add (integrable_lev hφ V) (integrable_lev hψ V), add_assoc]

theorem comp_sum_comp (φ ψ : ℝ → ℝ) (hφ : Lev φ) (hψ : Lev ψ) (h : Lev (φ + ψ)) (x : Fil L) :
    sum (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  simpa only [sum_const, addConst_zero] using comp_sum_assoc φ ψ hφ hψ h x (const 0)

end Fil.FilGeometry
end AbcFoundations
