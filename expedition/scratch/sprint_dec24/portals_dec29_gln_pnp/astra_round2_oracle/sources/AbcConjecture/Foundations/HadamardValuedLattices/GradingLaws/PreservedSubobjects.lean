module

public import AbcConjecture.Foundations.HadamardValuedLattices.GradingLaws.OppositeFiltrations

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.Fil.GradingLaws
open HCone
variable {L : Type*} [RkLat L]

variable {x x' : Fil L}

theorem keeps_iff (h : Opp x x') (z : Fil L) : Keeps x x' z ↔ ip z x + ip z x' = 0 := by
  have split : ∀ a, (ip (ind (z.step a)) x - if a ≤ 0 then x.mean else 0) +
      (ip (ind (z.step a)) x' - if a ≤ 0 then x'.mean else 0) =
      ip (ind (z.step a)) x + ip (ind (z.step a)) x' := fun a => by
    rw [opp_mean h]
    split_ifs <;> ring
  have int : Integrable fun a => ip (ind (z.step a)) x + ip (ind (z.step a)) x' :=
    ((integrable_layer z x).add (integrable_layer z x')).congr (.of_forall split)
  have hlayerCake : ip z x + ip z x' = ∫ a, (ip (ind (z.step a)) x + ip (ind (z.step a)) x') := by
    rw [inner_eq_integral_steps z x, inner_eq_integral_steps z x', ← integral_add (integrable_layer z x) (integrable_layer z x')]
    simp only [split]
  rw [hlayerCake]
  refine ⟨fun k => integral_eq_zero_of_ae (.of_forall k), fun e a => ?_⟩
  have ae := ae_eq_of_integral_le int (integrable_zero ..) (.of_forall fun a => ip_add_ip_nonpos_of_box_eq_zero h _) (by simp [e])
  exact eq_of_ae_of_left ae ((tendsto_inner_indicator_step_left z x a).add (tendsto_inner_indicator_step_left z x' a))
    tendsto_const_nhds

private theorem defect_eq (x x' : Fil L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    ip (ind S) x + ip (ind S) x' = ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have int := integrable_val_inf_step S x
  have int' := (integrable_val_inf_step S x').comp_neg
  have ae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
    · rw [ite_eq_left h.le, ite_eq_right (by linarith)]
      ring
    · rw [ite_eq_right h.not_ge, ite_eq_left (by linarith)]
      ring
  refine ⟨(int.add int').congr ae, ?_⟩
  rw [← integral_congr_ae ae, integral_add int int', inner_indicator_eq_integral, inner_indicator_eq_integral,
    integral_neg_eq_self fun a => val (S ⊓ x'.step a) - if a ≤ 0 then val S else 0]

private theorem val_sup_parts (h : Opp x x') (S : L) {a : ℝ} (ha : x.law {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  rw [← ValLat.modular, ← inf_inf_distrib_left, (opp_isCompl h ha).inf_eq_bot, inf_bot_eq, RkLat.val_bot, add_zero]

theorem keepsSub_iff_val (h : Opp x x') (S : L) :
    KeepsSub x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨int, eq⟩ := defect_eq x x' S
  refine ⟨fun k a => ?_, fun k => (ip_add_ip_nonpos_of_box_eq_zero h _).antisymm (eq ▸ integral_nonneg fun a => sub_nonneg.2 (k a))⟩
  have le : ∀ᵐ b, val (S ⊓ x.step b) + val (S ⊓ x'.step (-b)) - val S ≤ (0 : ℝ → ℝ) b := by
    filter_upwards [ae_law_singleton x] with b hb
    rw [← val_sup_parts h S hb]
    exact sub_nonpos.2 (val_mono (sup_le inf_le_left inf_le_left))
  have ae := ae_eq_of_integral_le int (integrable_zero ..) le (by rw [← eq, k]; simp)
  refine le_of_ae_of_left ?_ tendsto_const_nhds ((tendsto_val_inf_step_left S x a).add_const _)
  filter_upwards [ae] with b hb hba
  have := val_mono (inf_le_inf_left S (x'.anti (neg_le_neg hba.le)))
  rw [Pi.zero_apply] at hb
  linarith

theorem keepsSub_iff (h : Opp x x') (S : L) : KeepsSub x x' S ↔
    ∀ a, x.law {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  refine ⟨fun k a ha => ?_, fun k => (ip_add_ip_nonpos_of_box_eq_zero h _).antisymm ?_⟩
  · refine (ValLat.eq_of_le_of_val_le (sup_le inf_le_left inf_le_left) ?_).symm
    rw [val_sup_parts h S ha]
    exact (keepsSub_iff_val h S).1 k a
  · rw [(defect_eq x x' S).2]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_law_singleton x] with a ha
    rw [← val_sup_parts h S ha, ← k a ha, sub_self]
    rfl

theorem keepsSub_sup_inf (h : Opp x x') {S T : L} (hS : KeepsSub x x' S) (hT : KeepsSub x x' T) :
    KeepsSub x x' (S ⊔ T) ∧ KeepsSub x x' (S ⊓ T) := by
  have h₁ := inner_indicator_supermodular x S T
  have h₂ := inner_indicator_supermodular x' S T
  have h₃ := ip_add_ip_nonpos_of_box_eq_zero h (ind (S ⊔ T))
  have h₄ := ip_add_ip_nonpos_of_box_eq_zero h (ind (S ⊓ T))
  simp only [KeepsSub] at *
  constructor <;> linarith

theorem keepsSub_lattice (h : Opp x x') : KeepsSub x x' ⊥ ∧ KeepsSub x x' ⊤ ∧
    SupClosed {S | KeepsSub x x' S} ∧ InfClosed {S | KeepsSub x x' S} ∧
    ValLat.cl {S | KeepsSub x x' S} ⊆ {S | KeepsSub x x' S} := by
  refine ⟨by simp [KeepsSub, ind_bot], by simp [KeepsSub, inner_indicator_top₂, opp_mean h],
    fun _ hS _ hT => (keepsSub_sup_inf h hS hT).1, fun _ hS _ hT => (keepsSub_sup_inf h hS hT).2, fun S hS => ?_⟩
  refine (isClosed_par x x').closure_subset (a := ind S) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨T, hT, d⟩ := hS (ε ^ 2) (by positivity)
  exact ⟨ind T, hT, by rwa [dist_ind, Real.sqrt_lt' hε]⟩

private theorem val_le_of_cut (h : Opp x x') {S A B : L} (hS : KeepsSub x x' S) {t : ℝ} (hA : x.step t ≤ A)
    (hB : ∀ c < t, x'.step (-c) ≤ B) : val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
  refine le_trans ?_ (add_le_add_left (val_mono (inf_le_inf_left S hA)) _)
  refine le_of_ae_of_left (.of_forall fun c hc => ?_) tendsto_const_nhds
    ((tendsto_val_inf_step_left S x t).add_const _)
  exact ((keepsSub_iff_val h S).1 hS c).trans (add_le_add_right (val_mono (inf_le_inf_left S (hB c hc))) _)

theorem keepsSub_comp (h : Opp x x') (φ : ℝ → ℝ) (hφ : Lev φ) (hφ' : Lev fun a => -φ (-a))
    {S : L} (hS : KeepsSub x x' S) : KeepsSub (Fil.comp φ hφ x) (Fil.comp _ hφ' x') S := by
  refine (keepsSub_iff_val (opp_comp h φ hφ hφ') S).2 fun a => ?_
  have up : ∀ b, a ≤ φ b → x.step b ≤ (Fil.comp φ hφ x).step a := fun b hb =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb
  have down : ∀ c, φ c ≤ a → x'.step (-c) ≤ (Fil.comp _ hφ' x').step (-a) := fun c hc =>
    le_iSup₂ (f := fun b (_ : b ∈ {b | -a ≤ -φ (-b)}) => x'.step b) (-c) (by simpa using hc)
  by_cases all : ∀ b, a ≤ φ b
  · rw [top_le_iff.1 (x.top.ge.trans (iSup_le fun b => up b (all b))), inf_top_eq]
    exact le_add_of_nonneg_right (val_nonneg _)
  by_cases all' : ∀ c, φ c ≤ a
  · have top : ⊤ ≤ (Fil.comp _ hφ' x').step (-a) :=
      x'.top.ge.trans (iSup_le fun b => by simpa using down (-b) (all' _))
    rw [top_le_iff.1 top, inf_top_eq]
    exact le_add_of_nonneg_left (val_nonneg _)
  push Not at all all'
  obtain ⟨c₀, hc₀⟩ := all
  obtain ⟨b₀, hb₀⟩ := all'
  have bdd : BddBelow {b | a ≤ φ b} := ⟨c₀, fun b hb => (hφ.mono.reflect_lt (hc₀.trans_le hb)).le⟩
  have below : ∀ c < sInf {b | a ≤ φ b}, φ c ≤ a := fun c hc =>
    (not_le.1 fun hac => hc.not_ge (csInf_le bdd hac)).le
  have above : ∀ b, sInf {b | a ≤ φ b} < b → a ≤ φ b := fun b hb => by
    obtain ⟨b', hb', lt⟩ := exists_lt_of_csInf_lt ⟨b₀, hb₀.le⟩ hb
    exact hb'.trans (hφ.mono lt.le)
  rcases le_total a (φ (sInf {b | a ≤ φ b})) with ht | ht
  · exact val_le_of_cut h hS (up _ ht) fun c hc => down c (below c hc)
  · rw [add_comm]
    exact val_le_of_cut ((box_comm _ _).trans h) ((add_comm _ _).trans hS) (down _ ht)
      fun c hc => up _ (above _ (lt_neg.1 hc))

end AbcFoundations.Fil.GradingLaws
