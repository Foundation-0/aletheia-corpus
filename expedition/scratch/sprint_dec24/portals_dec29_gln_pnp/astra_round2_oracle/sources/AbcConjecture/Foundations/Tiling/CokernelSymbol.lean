module

public import AbcConjecture.Foundations.Tiling.FiltrationPartyEnds
public import AbcConjecture.Foundations.Tiling.Cuts
import AbcConjecture.Foundations.Tiling.CokernelSymbol.Columns

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling
open CokernelSymbol
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : End A) (n : ℕ) {δ h R : ℝ}

theorem rad_cokernelSymbolEnd (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (cokernelSymbolEnd c n δ h).rad ≤ δ + h + c.rad := by
  have h0 := c.rad_nonneg
  refine Real.iSup_le ?_ (by positivity)
  rintro ((_ | _) | p)
  · exact norm_zero.trans_le (by positivity)
  · exact (norm_axis hh).trans_le (by linarith)
  · refine (norm_sub_le (c.d p.2) !₂[0, δ]).trans ?_
    linarith [c.norm_le_rad p.2, norm_axis hδ]

theorem pair_cokernelSymbolEnd_ne (hc : ∃ ω, c.T ω ≠ 0) {u : End A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (pair s (cokernelSymbolEnd c n δ h) u).T ≠ 0 := sym_ne n 0 0 hc hu

private theorem cost_pi_mul_log_le_seven_mul_log (hR : c.rad ≤ R) : Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (c.rad_nonneg.trans hR))
    (Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg))

theorem gain_cokernelSymbolEnd_le (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (cokernelSymbolEnd c n δ h).gain F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((pair (δ + h) (End.plain A) c).rv F + (δ + h) * Real.log (Fintype.card A)) := by
  have _ := hδ
  have hu : ∃ ω, ((End.plain A).shift !₂[0, δ]).T ω ≠ 0 := plain_ne
  have hd : dist (!₂[0, δ + h] : E2) !₂[0, δ] = h := by
    rw [dist_eq_norm, ← axis_add, add_sub_cancel_left, norm_axis hh]
  have hyp508 : raw (δ + h) (End.plain A) ((End.plain A).shift !₂[0, δ]) =
      (raw h (End.plain A) (End.plain A)).shift !₂[0, δ] := by
    refine at_congr (raw h (End.plain A) (End.plain A)) (funext ?_) rfl rfl
    rintro (v | v)
    · change (0 : E2) + !₂[0, δ + h] = 0 + !₂[0, h] + !₂[0, δ]
      rw [add_assoc, axis_add, add_comm h]
    · rfl
  have h₀ := rawValue_pair_add_eq_raw F 0 (cokernelSymbolEnd c n δ h) (End.plain A)
  have h₁ := rawValue_symbol_le_add_dist F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h₂ := rawValue_symbol_top_le F n (δ + h) hc hu
  have hne : (raw 0 (cokernelSymbolEnd c n δ h) (End.plain A)).T ≠ 0 := sym_ne n 0 0 hc plain_ne
  rw [← raw_cokernelSymbolEnd_shift, WeightedPlacedTensor.value_shift_eq F _ hne, hd] at h₁
  rw [hyp508, WeightedPlacedTensor.value_shift_eq F _ (raw_plain_tensor_ne_zero h plain_ne), rawValue_raw_plain F hh] at h₂
  rw [rawValue_pair_add_eq_raw, End.gain]
  linarith

open Classical in
theorem le_pair_cokernelSymbolEnd (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.rad ≤ R) :
    (pencil (δ + h) (fun _ : Unit => End.pi fun _ : Fin (n + 1) => End.plain A)
        (fun i : Fin (n + 1) => End.pi fun p => if p = i then End.plain A else c) fun _ _ => 1).rv F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (pair δ (cokernelSymbolEnd c n δ h) (End.plain A)).rv F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have _ := hh
  have h₁ := rawValue_row_le F n (δ + h) hc hR
  have h₂ := rawValue_symbol_le_add_dist F n (δ + h) !₂[0, δ] hc plain_ne 0
  rw [dist_zero_right, norm_axis hδ] at h₂
  rw [rawValue_pair_add_eq_raw, raw_cokernelSymbolEnd]
  refine h₁.trans ?_
  linarith [cost_pi_mul_log_le_seven_mul_log c n hR]

theorem pair_cokernelSymbolEnd_le (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.rad ≤ R) :
    (pair δ (cokernelSymbolEnd c n δ h) (c.scale (h / (δ + h)))).rv F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) * ((n + 1) * ((pair (δ + h) (End.plain A) c).rv F + (δ + h) * Real.log (Fintype.card A)) +
        7 * R * Real.log (n + 1)) +
      δ / (δ + h) * (n * ((pair (δ + h) (End.plain A) c).rv F + (δ + h) * Real.log (Fintype.card A)) +
        ((pair (δ + h) (End.plain A) (c.scale 0)).rv F + (δ + h) * Real.log (Fintype.card A))) := by
  have hl : 0 < δ + h := add_pos_of_pos_of_nonneg hδ hh
  have hs : 0 ≤ h / (δ + h) := div_nonneg hh hl.le
  have ht : 0 ≤ δ / (δ + h) := div_nonneg hδ.le hl.le
  have h₁ := rawValue_symbol_convex F n (δ + h) hc hs ht (by rw [← add_div, add_comm h, div_self hl.ne'])
  have hA := (rawValue_symbol_zero_le F n (δ + h) hc hR).trans (add_le_add_right (cost_pi_mul_log_le_seven_mul_log c n hR) _)
  have hB := (rawValue_symbol_top_le F n (δ + h) (u := c.scale 0) hc hc).trans_eq (add_comm ..)
  rw [div_mul_cancel₀ _ hl.ne'] at h₁
  rw [rawValue_pair_add_eq_raw, rawValue_pair_add_eq_raw, rawValue_pair_add_eq_raw, raw_cokernelSymbolEnd]
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht))

end AbcFoundations.Tiling
