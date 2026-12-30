module

public import AbcConjecture.Foundations.Places.JoinSpan.Span
public import AbcConjecture.Foundations.Preliminaries.Filtrations.MeanIntegral

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone JoinSpan
universe u

variable {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem isFil_join (hv : HasUnits v) (y : κ → M.F) (β : κ → ℝ) :
    IsFil fun b => colSpan v fun i => (y i).step (b - β i) :=
  Fil.isFil_of_short (colSpan_mono v) (colSpan_top hv) (colSpan_bot v) (length_colSpan_sub_le v)
    fun i => (y i).addConst (β i)

def joinFil (hv : HasUnits v) (y : κ → M.F) (β : κ → ℝ) : Fil (M.Sub ρ) :=
  Fil.of (fun b => colSpan v fun i => (y i).step (b - β i)) (isFil_join hv y β)

theorem joinFil_step (hv : HasUnits v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (joinFil hv y β).step b = colSpan v fun i => (y i).step (b - β i) := rfl

theorem joinFil_step_le (hv : HasUnits v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (joinFil hv y β).step b ≤ S ↔ ∀ i, PP.Sub.col (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S :=
  iSup_le_iff

omit [DecidableEq ρ] in
theorem mass_sub (hm : M.mass = 1) : mass (M.Sub ρ) = Fintype.card ρ := by
  rw [← mul_one (Fintype.card ρ : ℝ), ← hm]
  exact FiniteLengthSystem.length_top_eq

theorem joinDegreeIntegrand_eq (hm : M.mass = 1) (hv : HasUnits v) (y : κ → M.F) (β : κ → ℝ) :
    joinDegreeIntegrand v y β = fun b => val ((joinFil hv y β).step b) - if b < 0 then mass (M.Sub ρ) else 0 := by
  rw [mass_sub hm]
  rfl

theorem joinDegree_eq_mean (hm : M.mass = 1) (hv : HasUnits v) (y : κ → M.F) (β : κ → ℝ) :
    jd v y β = (joinFil hv y β).mean := by
  rw [jd, joinDegreeIntegrand_eq hm hv, Fil.mean_eq_integral_val]

theorem joinFil_raise (hv : HasUnits v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    joinFil hv y (fun i => β i + c) = (joinFil hv y β).addConst c := by
  ext1
  funext b
  simp only [joinFil_step, Fil.addConst_step, sub_sub, add_comm c]

theorem joinFil_smul (hv : HasUnits v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    joinFil hv (fun i => ξ • y i) (fun i => ξ * β i) = ξ • joinFil hv y β := by
  ext1
  funext b
  rcases eq_or_ne ξ 0 with rfl | h
  · simp only [joinFil_step, HCone.zero_smul, NNReal.coe_zero, zero_mul, sub_zero, Fil.zero_step]
    split_ifs
    exacts [colSpan_top hv, colSpan_bot v]
  · simp only [joinFil_step, Fil.smul_step h, sub_div, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 h)]

theorem joinFil_le_box (hv : HasUnits v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (joinFil hv y fun i => s * β i + t * β' i).step c ≤
      (s • joinFil hv y β ⊞₂ t • joinFil hv y β').step c := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs.bot_lt
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht.bot_lt
  rw [Fil.box_step]
  refine le_iInf₂ fun c' hc' => (joinFil_step_le hv).2 fun i => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = c - (s * β i + t * β' i) := ⟨_, rfl⟩
  rw [← ha]
  refine le_iSup_of_le (s * (a + β i)) (le_inf ?_ ?_)
  · rw [Fil.smul_step hs, mul_div_cancel_left₀ _ hs'.ne']
    simpa only [add_sub_cancel_right] using (joinFil_step_le hv (y := y) (β := β) (b := a + β i)).1 le_rfl i
  · rw [Fil.smul_step ht]
    refine le_trans (PP.Sub.col_mono _ ((y i).anti ?_)) ((joinFil_step_le hv).1 le_rfl i)
    have e : c = s * (a + β i) + t * (a + β' i) := by linear_combination -ha - a * hst
    rw [sub_le_iff_le_add, div_le_iff₀ ht']
    linarith [Set.mem_Iio.1 hc']

end AbcFoundations
