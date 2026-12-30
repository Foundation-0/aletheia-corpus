module

public import AbcConjecture.Foundations.WittJets.LevelOperators.FunctionalCalculus
public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules
public import AbcConjecture.Foundations.JetTheory.GradedStructure.Contact
import AbcConjecture.Foundations.WittJets.LevelOperators.CurveFiber.Fibers
import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory AbcFoundations.HarderNarasimhan
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)} {N : Lvl M} {y : M.F}

def curveFiber₂ (N : Lvl M) (y : M.F) (s : OnePoint (Kb p)) : M.F := hInf p (nodes3 p) (labelsAtZeroOneInfty N.up y N.dn) s

variable (atomless : ∀ a, N.up.law {a} = 0) (fix : curveFiber₂ N y (1 : Kb p) = y)
include atomless fix

theorem contact (j i : ℕ) :
    Shifts (N.fn fun a => binomFn (Kb p) (-1) (-1) i (flr p j a)) y y (i / (p : ℝ) ^ j) := fun β => by
  obtain ⟨G, -, fn, ge, lt⟩ := N.exists_intGrading (Fact.out : p.Prime).ne_zero j
  have compl := fun a => FiniteLengthSystem.isCompl_step N.opp (atomless a)
  have lt' : ∀ l : ℤ, G.lt l = N.dn.step (-(l / (p : ℝ) ^ j)) := fun l => by
    refine FiniteLengthSystem.eq_of_le_of_length_le₂ ((lt l).trans_le (iSup₂_le fun b hb => N.dn.anti (le_of_lt hb))) ?_
    linarith [FiniteLengthSystem.length_add_of_isCompl (compl (l / (p : ℝ) ^ j)), FiniteLengthSystem.length_add_of_isCompl (ge l ▸ G.isCompl l)]
  let S : TripodContact.ComplementaryFiltrationTriple M := ⟨N.up, N.dn, y, G, 1 / p ^ j, compl, fun l => by rw [ge, mul_one_div],
    fun l => by rw [lt', mul_one_div]⟩
  have fixed : ∀ e, S.Fixed (1, 1) ((p : ℝ≥0) ^ e) := fun e T => by
    have h := CurveFiber.dist_hInf_le T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y) ((p : ℝ≥0) ^ e • N.dn)
      (1 : Kb p)
    rwa [CurveFiber.curve_labelsAtZeroOneInfty_eq_data_fib, CurveFiber.fiber_smul_pow_frobenius, one_pow, show hInf p _ _ _ = y from fix] at h
  rw [← fn, ← mul_one_div]
  exact S.contact p rfl atomless (v := (1, 1)) (by simp) fixed i β

private theorem near_smul (D : ℕ) {t : (Kb p)ˣ} (ht : t ≠ 1) :
    Near ((p : ℝ≥0) ^ D • curveFiber₂ N y ((t : Kb p) ^ p ^ D : Kb p)) (ofUnit (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, -, fn, ge, lt⟩ := N.exists_intGrading hp D
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have step : ∀ (z : M.F) a, ((p : ℝ≥0) ^ D • z).step a = z.step (a / p ^ D) := fun z a => by
    rw [Fil.smul_step hΛ, NNReal.coe_pow, NNReal.coe_natCast]
  have anti : ∀ (z : M.F) {a a' : ℝ}, a ≤ a' → z.step (a' / p ^ D) ≤ z.step (a / p ^ D) := fun z _ _ h =>
    z.anti (div_le_div_of_nonneg_right h pos.le)
  have ceil : ∀ a : ℝ, (⌈a - 1⌉ : ℝ) ≤ a := fun a => by
    linarith [Int.ceil_lt_add_one (a - 1)]
  set b : M.F := ((p : ℝ≥0) ^ D • y).round 1 0 one_pos
  have b_step : ∀ a, b.step a = y.step (⌈a⌉ / p ^ D) := fun a => by simp [b, step]
  have low : ∀ n, TripodContact.Lowers (fun l : ℤ => b.step l) n (G.fn (binomFn (Kb p) (-1) (-1) n)) := fun n l => by
    simp only [b_step, Int.ceil_intCast, fn]
    rw [Int.cast_sub, Int.cast_natCast, sub_div]
    exact contact atomless fix D n _
  have fib : hInf p (nodes3 p) (labelsAtZeroOneInfty (CurveFiber.lv G) b (CurveFiber.lv' G)) (t : Kb p) = autFiltration (N.tor p D t)⁻¹ b :=
    CurveFiber.fiber_eq_aut_smul G (fun a => by rw [b_step, b_step, Int.ceil_intCast]) low t.ne_zero
      (fun h => ht (Units.ext h)) (by rw [← map_inv, N.tor_val, fn, Units.val_inv_eq_inv_val])
  rw [curveFiber₂, ← CurveFiber.fiber_smul_pow_frobenius]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine (CurveFiber.hInf_step_le (a' := CurveFiber.lv G) (b' := b) (c' := CurveFiber.lv' G) (α := 1) (β := 1) (γ := 0)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ a).trans ?_
    · rw [step, CurveFiber.level_step₂, ge]
      exact anti _ (ceil r)
    · rw [step, b_step]
      exact anti _ (ceil r)
    · rw [step, CurveFiber.lv'_step, lt, sub_zero]
      refine le_iSup₂_of_le (r / p ^ D) ?_ le_rfl
      rw [← neg_div, gt_iff_lt, div_lt_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.ceil_lt_add_one r]
    · rw [fib, autFiltration_step, ofUnit_step, b_step, step]
      exact PP.Sub.mapEnd_mono _ (anti _ (le_trans (by linarith) (Int.le_ceil _)))
  · refine le_trans ?_ ((CurveFiber.hInf_step_le (a := CurveFiber.lv G) (b := b) (c := CurveFiber.lv' G) (α := 0) (β := 0) (γ := 1)
      (fun r => ?_) (fun r => ?_) (fun r => ?_) _ (a - 1)).trans (Fil.anti _ (by linarith)))
    · rw [fib, autFiltration_step, ofUnit_step, b_step, step]
      exact PP.Sub.mapEnd_mono _ (anti _ (ceil a))
    · rw [step, CurveFiber.level_step₂, ge, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, b_step, sub_zero]
      exact anti _ (Int.le_ceil r)
    · rw [step, CurveFiber.lv'_step, lt]
      refine iSup₂_le fun c hc => N.dn.anti (le_trans ?_ (le_of_lt hc))
      rw [← neg_div, div_le_div_iff_of_pos_right pos]
      push_cast
      linarith [Int.le_ceil r]

theorem near_wfib_pow_torus_inv_smul (D : ℕ) (t : (Kb p)ˣ) :
    Near (curveFiber₂ N y ((t : Kb p) ^ p ^ D : Kb p)) (ofUnit (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp := (Fact.out : p.Prime).pos
  rcases eq_or_ne t 1 with rfl | ht
  · rw [map_one, inv_one, map_one, one_smul, Units.val_one, one_pow, fix]
    exact Near.refl y (by positivity)
  have hΛ : (p : ℝ≥0) ^ D ≠ 0 := by positivity
  have pos : (0 : ℝ) < p ^ D := by positivity
  have up : ∀ a : ℝ, a * p ^ D / ((p : ℝ≥0) ^ D : ℝ≥0) = a := fun a => by push_cast; field_simp
  have down : ∀ a : ℝ, a - 3 / (p : ℝ) ^ D ≤ (a * p ^ D - 2) / ((p : ℝ≥0) ^ D : ℝ≥0) := fun a => by
    rw [sub_div, up]
    push_cast
    gcongr
    norm_num
  obtain ⟨h₁, h₂⟩ := near_smul atomless fix D ht
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := h₁ (a * p ^ D)
    rw [ofUnit_step, Fil.smul_step hΛ, Fil.smul_step hΛ, up] at this
    exact this.trans (PP.Sub.mapEnd_mono _ (y.anti (down a)))
  · have := h₂ (a * p ^ D)
    rw [ofUnit_step, Fil.smul_step hΛ, Fil.smul_step hΛ, up] at this
    exact this.trans (Fil.anti _ (down a))

end AbcFoundations.WittJets
