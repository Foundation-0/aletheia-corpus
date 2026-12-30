module

public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizingCurve.BoundedRange

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Fil ValLat

variable {L : Type*} [RkLat L]

structure Incr (R : ℝ) (g : L → ℝ) : Prop where
  bot : g ⊥ = 0
  abs_le : ∀ {V W}, V ≤ W → |g W - g V| ≤ R * (val W - val V)

theorem InRange.incr {z : Fil L} {R : ℝ} (hz : InRange z R) (hR : 0 ≤ R) : Incr R fun V => ip z (ind V) where
  bot := by simp [hz.inner_ind_eq_integral hR, RkLat.val_bot]
  abs_le {V W} h := by
    have hR' : -R ≤ R := by linarith
    have hi := (intervalIntegrable_val_step_inf z W (-R) R).sub (intervalIntegrable_val_step_inf z V (-R) R)
    have h₁ : 0 ≤ ∫ a in -R..R, (val (z.step a ⊓ W) - val (z.step a ⊓ V)) :=
      intervalIntegral.integral_nonneg hR' fun a _ => sub_nonneg.2 (ValLat.val_mono (inf_le_inf_left _ h))
    have h₂ := intervalIntegral.integral_mono_on hR' hi (intervalIntegrable_const (c := val W - val V))
      fun a _ => val_inf_sub_le (z.step a) h
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [intervalIntegral.integral_sub (intervalIntegrable_val_step_inf z W _ _)
      (intervalIntegrable_val_step_inf z V _ _)] at h₁ h₂
    rw [hz.inner_ind_eq_integral hR, hz.inner_ind_eq_integral hR, abs_le]
    constructor <;> linarith

namespace Incr
variable {R : ℝ} {g : L → ℝ}

theorem abs_sub_le_d1 (hg : Incr R g) (V W : L) : |g V - g W| ≤ R * d1 V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [d1_eq_add_sub, _root_.abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def defect (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem defect_mono (hg : Incr R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    defect R g V S ≤ defect R g V T := by
  rw [defect, defect, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).2]

private theorem defect_anti (hg : Incr R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    defect R g V T ≤ defect R g V S := by
  rw [defect, defect, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith [(_root_.abs_le.1 (hg.abs_le hST)).1]

private theorem defect_bot (hg : Incr R g) (V : L) : defect R g V ⊥ = 0 := by
  simp [defect, hg.bot, RkLat.val_bot]

private theorem exists_defect (hg : Incr R g) {n : ℕ} {S : Fin n → L} (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) :
    ∃ V, c * defect R g V ⊤ ≤ ∑ i, w i * defect R g V (S i) := by
  by_cases h : ∃ k, (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)
  · obtain ⟨k, hk, hmin⟩ := (wellFounded_lt (α := Fin n)).has_min {k | (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)} h
    have low : ∑ i ∈ Finset.Iio k, (w i : ℝ) ≤ c := by
      rcases (Finset.Iio k).eq_empty_or_nonempty with e | ne
      · simp [e]
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id ne
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_Iic.2 (hmax i hi))
          fun i _ _ => (w i).coe_nonneg) (le_of_not_ge fun hc => hmin m hc (Finset.mem_Iio.1 hm))
    have nonneg : ∀ i, k ≤ i → 0 ≤ defect R g (S k) (S i) := fun i hi =>
      (hg.defect_bot (S k)).ge.trans (hg.defect_mono bot_le (hS hi))
    have top_le : ∀ i, i ≤ k → defect R g (S k) ⊤ ≤ defect R g (S k) (S i) := fun i hi =>
      hg.defect_anti le_top (hS hi)
    rw [mem_ofPred_eq, ← Finset.Iio_insert, Finset.sum_insert (by simp)] at hk
    refine ⟨S k, le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.Iic k))
      fun i _ hi => mul_nonneg (w i).coe_nonneg (nonneg i (le_of_not_ge (by simpa using hi))))⟩
    have h₁ : (∑ i ∈ Finset.Iio k, (w i : ℝ)) * defect R g (S k) ⊤ ≤
        ∑ i ∈ Finset.Iio k, w i * defect R g (S k) (S i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (top_le i (Finset.mem_Iio.1 hi).le) (w i).coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (top_le k le_rfl) (sub_nonneg.2 low)
    have h₃ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.2 hk) (nonneg k le_rfl)
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
    linarith
  · have hsum : ∑ i, (w i : ℝ) ≤ c := by
      rcases n with _ | n
      · simp
      · simpa using le_of_not_ge fun hc => h ⟨⊤, hc⟩
    have nonpos : defect R g ⊥ ⊤ ≤ 0 := (hg.defect_anti le_top le_rfl).trans (hg.defect_bot ⊥).le
    refine ⟨⊥, (mul_le_mul_of_nonpos_right hsum nonpos).trans ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg.defect_anti le_top bot_le) (w i).coe_nonneg

theorem bound (hg : Incr R g) (hR : 0 ≤ R) (hm : mass L = 1) {n : ℕ} {S : Fin n → L} (hS : Antitone S)
    (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : Fil L) (hx : ∀ z, ip z x = ∑ i, w i * ip z (ind (S i)) - c * z.mean) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * nrm x := by
  obtain ⟨V, hV⟩ := hg.exists_defect hS w c
  have bd : ∀ U : L, |ip (ind U) x| ≤ nrm x := fun U => by
    refine (abs_coneInner_le _ _).trans (mul_le_of_le_one_left (nrm_nonneg x) ?_)
    rw [← sq_le_one_iff₀ (nrm_nonneg _), nrm_ind_sq, ← hm]
    exact val_le_mass U
  have h₁ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (bd V)).2 hR
  have h₂ := mul_le_mul_of_nonneg_left (_root_.abs_le.1 (bd ⊤)).1 hR
  simp only [hx, inner_indicator_indicator₂, mean_ind, top_inf_eq, mul_sub, Finset.mul_sum] at h₁ h₂
  simp only [defect, inf_top_eq, mul_sub, Finset.sum_sub_distrib] at hV
  have e₁ : ∑ i, (w i : ℝ) * (2 * R * val (V ⊓ S i)) = 2 * ∑ i, R * (w i * val (V ⊓ S i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e₂ : ∑ i, (w i : ℝ) * (R * val (S i)) = ∑ i, R * (w i * val (S i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem inRange (hg : Incr R g) {h : Fil L} (htop : g ⊤ ≤ ip (ind ⊤) h)
    (hstep : ∀ a, ip (ind (h.step a)) h ≤ g (h.step a)) : InRange h R := by
  refine ⟨?_, fun a ha => RkLat.eq_bot_of_val_le ?_⟩
  · rw [h.left, eq_top_iff]
    refine le_iInf₂ fun a ha => (RkLat.eq_top_of_le_val ?_).ge
    have h₁ := inner_ind_top_sub_le h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step a ≤ ⊤))).1
    have h₃ : 0 ≤ (a + R) * (mass L - val (h.step a)) := by
      rw [mass] at *
      linarith [hstep a]
    exact sub_nonpos.1 (nonpos_of_mul_nonneg_right h₃ (by linarith [mem_Iio.1 ha]))
  · have h₁ := mul_val_le_inner_ind_step h a
    have h₂ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, RkLat.val_bot] at h₂
    have h₃ : (a - R) * val (h.step a) ≤ 0 := by linarith [hstep a]
    exact nonpos_of_mul_nonpos_right h₃ (sub_pos.2 ha)

end Incr

end AbcFoundations.JetTheory
