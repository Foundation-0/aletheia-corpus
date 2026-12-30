module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Parameters.Choice

@[expose] public section

namespace AbcFoundations.Diagonal.Choice
open Log SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)

variable {k : Cst} {k4 : CstBox} {P : Num} {g : Logs} (h : Choice k k4 P g)
include h

theorem small {x : ℕ} (hx : x ≤ g.μ) : Up x g.ν := h.pw.μ.of_le hx

structure Small (k : Cst) (k4 : CstBox) (P : Num) (g : Logs) : Prop where
  a : Up k.a g.ν
  e : Up k.e g.ν
  K : Up k.K g.ν
  n₀ : Up k.n₀ g.ν
  cp : Up k.cp g.ν
  x : Up k4.x g.ν
  C : Up k4.C g.ν
  C₂ : Up k4.C₂ g.ν
  C₃ : Up k4.C₃ g.ν
  n₄ : Up k4.n₀ g.ν
  β : Up k4.β g.ν
  K₄ : Up k4.K g.ν
  ζ : Up g.ζ g.ν
  τ : Up g.τ g.ν
  I₁ : Up P.I₁ g.ν
  I₂ : Up P.I₂ g.ν
  l : Up P.l g.ν
  l₂ : Up P.l₂ g.ν
  kb₁ : Up P.kb₁ g.ν
  q₁ : Up P.q₁ g.ν
  d : Up P.d g.ν
  Λ : Up P.Λ g.ν

theorem smalls : Small k k4 P g := by
  have := h.sc.consts
  constructor <;> exact h.small (by par_lin h)

macro "par_choice " h:ident : tactic => `(tactic| (cases Choice.pw $h; cases Choice.smalls $h))

theorem lo_K : Lo k.K 0 := h.K
theorem up_T : Up P.T (g.τ + 16) := by
  refine Up.of_le (y := 16 * P.kk) ?_ (by par_lin h)
  par_choice h
  par_up h
theorem lo_T : Lo P.T g.τ := by
  exact h.pw.kk.lo.of_le (by par_lin h)
theorem up_T₃ : Up (P.T + P.T + P.T) (2 * g.τ) := by
  have := h.up_T
  par_choice h
  par_up h
theorem log_T : Nat.log 2 P.T + 2 ≤ g.μ := by
  have := h.up_T.log_le
  par_lin h
theorem up_log_T : Up (Nat.log 2 P.T + 2) g.ν := h.small h.log_T
theorem upperBound_threeBoxBound : Up P.ThreeBoxBound g.ν := h.up_log_T.of_le (Nat.le_succ _)
theorem up_H : Up P.H P.b := h.pw.H.up.of_le (Nat.le_succ _)
theorem up_h : Up P.h (g.Ω + P.T + 22 * g.ζ + 1) := by
  par_choice h
  rw [h.h]
  par_up h
theorem up_α : Up (P.α k) (12 * g.A₁ + 10 * g.ζ + 2 * g.ν) := by
  par_choice h
  par_up h
theorem up_kb₂ : Up P.kb₂ g.α₀ := by
  have := h.up_α
  rw [h.lin.kb₂]
  par_choice h
  par_up h
theorem up_lg₁ : Up (lg (2 ^ (P.l + 1))) (3 * g.ν) := (Up.two_pow _).lg (h.small (by par_lin h))
theorem up_lg₂ : Up (lg (2 ^ P.l₂)) (3 * g.ν) := (Up.two_pow _).lg (h.small (by par_lin h))

macro "par_small " h:ident : tactic => `(tactic|
  (par_choice $h
   have := Choice.lo_K $h; have := Choice.up_T $h; have := Choice.lo_T $h; have := Choice.up_log_T $h
   have := Choice.upperBound_threeBoxBound $h; have := Choice.up_H $h; have := Choice.up_h $h; have := Choice.up_α $h
   have := Choice.up_kb₂ $h; have := Choice.up_lg₁ $h; have := Choice.up_lg₂ $h))

omit h in
theorem card_bits (n : ℕ) : card (Bits n) = 2 ^ n := by simp

theorem up_Sl₁ : Up (card (P.Sl₁ k)) (g.A₁ + 3 * g.ν) := by
  rw [card_slot₂ le_rfl]
  par_small h
  par_up h
theorem up_Ls₁ : Up (card (P.Ls₁ k)) (2 * g.A₁ + g.Γ + 7 * g.ν) := by
  refine Up.of_le ?_ (card_lists_le le_rfl)
  par_small h
  par_up h
theorem up_Wn₁ : Up (card (P.Wn₁ k)) (g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.up_Sl₁
  have := h.up_Ls₁
  rw [Fintype.card_sum, Fintype.card_prod (P.Sl₁ k), card_bits]
  par_small h
  par_up h
omit h in
theorem lo_Wn₁ : Lo (card (P.Wn₁ k)) (P.l + 1) := by
  rw [Fintype.card_sum, Fintype.card_prod (P.Sl₁ k), card_bits, card_slot₂ le_rfl]
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left ..)
theorem up_Wn₂ : Up (card (P.Wn₂ k)) (g.A₂ + P.l₂ + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (Slo _ _), card_bits, card_slot₂ le_rfl]
  refine Up.of_le ?_ (Nat.add_le_add_right (card_lists_le le_rfl) _)
  par_small h
  par_up h
theorem isPowTwo_card_cellWindowIndex : Is2 (card P.CellWindowIndex) (g.w₀ + P.T₂ + P.l₂) := by
  rw [Fintype.card_prod, card_bits, Fintype.card_fin, h.pw.W₀, ← pow_add, add_assoc]
  rfl

end AbcFoundations.Diagonal.Choice
