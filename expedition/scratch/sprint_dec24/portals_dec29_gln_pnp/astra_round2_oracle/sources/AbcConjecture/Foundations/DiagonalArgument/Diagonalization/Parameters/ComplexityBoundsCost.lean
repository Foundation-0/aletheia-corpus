module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Parameters.Constants

@[expose] public section

namespace AbcFoundations.Diagonal.Choice
open Log SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)

variable {k : Cst} {k4 : CstBox} {P : Num} {g : Logs} (h : Choice k k4 P g)
include h

theorem up_n₁ : Up P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold Num.n₁
  par_small h
  par_up h
theorem lo_n₁ : Lo P.n₁ (g.Γ + g.p + P.T) := by
  have : Lo (0 + 3) 0 := .of_pos (by omega)
  unfold Num.n₁
  par_small h
  par_lo h
theorem up_y₂ : Up (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold Num.y₂
  par_small h
  par_up h
theorem lo_y₂ : Lo (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  have : Lo (k.a * P.I₁ + 2) 0 := .of_pos (by omega)
  have : Lo P.q₁ 0 := .of_pos (by par_lin h)
  have := Lo.lg (2 ^ (P.l + 1))
  unfold Num.y₂
  par_small h
  par_lo h
theorem up_mw₁ : Up (P.mw₁ k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold Num.mw₁
  par_small h
  par_up h

theorem up_n₂ : Up (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.up_y₂
  unfold Num.n₂
  par_small h
  par_up h
theorem lo_n₂ : Lo (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  have := h.lo_y₂
  have : Lo (P.α k + 3) 0 := .of_pos (by omega)
  unfold Num.n₂
  par_lo h
theorem up_nR₂ : Up (P.nR₂ k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  have := h.up_n₂
  unfold Num.nR₂
  par_up h
theorem up_mw₂ : Up (P.mw₂ k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold Num.mw₂
  par_small h
  par_up h
theorem up_q₂ : Up (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold Num.q₂
  par_small h
  par_up h
theorem upperBound_wordCrossingSize : Up (P.xw k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.up_Wn₁
  unfold Num.xw
  par_up h
theorem up_u₂ : Up (P.u₂ k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  have := h.upperBound_wordCrossingSize
  have := h.up_nR₂
  unfold Num.u₂
  par_up h
omit h in
theorem lo_u₂ : Lo (P.u₂ k) (P.l + 1) := by
  unfold Num.u₂ Num.xw
  exact lo_Wn₁.of_le ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (Nat.le_add_left ..))
theorem upperBound_log_secondUseSize : Up (lg (P.u₂ k)) (3 * g.ν) := h.up_u₂.lg (h.small (by par_lin h))
theorem up_sz₀ : Up (P.sz k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  have := h.up_q₂; have := h.up_nR₂; have := h.up_Wn₂; have := h.upperBound_wordCrossingSize
  simp only [Num.sz, Num.cap, Bool.cond_false]
  par_small h
  par_up h
theorem up_sz₁ : Up (P.sz k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  have := h.up_q₂; have := h.up_nR₂; have := h.up_Wn₂; have := h.upperBound_wordCrossingSize
  simp only [Num.sz, Num.cap, Bool.cond_true]
  par_small h
  par_up h
theorem up_J₃ : Up P.J₃ (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold Num.J₃
  par_small h
  par_up h
theorem upperBound_auxNetSize : Up (P.sv k) (g.Ω + g.ζ + 3 * g.ν) := by
  have := h.isPowTwo_card_cellWindowIndex; have := h.up_Sl₁
  unfold Num.sv
  par_up h

macro "par_sizes " h:ident : tactic => `(tactic|
  (par_small $h
   have := Choice.up_Sl₁ $h; have := Choice.up_Ls₁ $h; have := Choice.up_Wn₁ $h; have := Choice.up_Wn₂ $h
   have := Choice.isPowTwo_card_cellWindowIndex $h; have := Choice.up_n₁ $h; have := Choice.lo_n₁ $h; have := Choice.up_y₂ $h
   have := Choice.lo_y₂ $h; have := Choice.up_mw₁ $h; have := Choice.up_n₂ $h; have := Choice.lo_n₂ $h
   have := Choice.up_nR₂ $h; have := Choice.up_mw₂ $h; have := Choice.up_q₂ $h; have := Choice.upperBound_wordCrossingSize $h
   have := Choice.up_u₂ $h; have := Choice.up_J₃ $h; have := Choice.upperBound_auxNetSize $h))

theorem up_p₂_s : Up (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  have := h.up_sz₀; have := h.up_sz₁
  simp only [Num.p₂]
  par_sizes h
  par_up h
theorem up_p₂_α : Up (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [Num.p₂]
  par_sizes h
  par_up h
theorem up_p₂_S : Up (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [Num.p₂]
  par_sizes h
  par_up h
theorem up_pre_cm : Up (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  change Up (0 + (0 + P.J₃ * P.kk)) _
  par_sizes h
  par_up h
theorem up_pre_s : Up (P.pre k).s (g.Ω + 4 * g.ζ) := by
  have := h.up_p₂_s
  change Up (P.sv k + ((P.p₂ k).s + 10 * (P.J₃ * P.kk + 1))) _
  par_sizes h
  par_up h
theorem up_pre_α : Up (P.pre k).α (g.w₀ + 9 * g.τ) := by
  have := h.up_p₂_α
  change Up (0 + ((P.p₂ k).α + 0)) _
  par_up h
theorem up_pre_S : Up (P.pre k).S (g.Ω + 4 * g.ζ) := by
  have := h.up_p₂_S
  change Up (P.sv k + ((P.p₂ k).S + (P.J₃ * P.kk + 1))) _
  par_sizes h
  par_up h

theorem upperBound_boxParameter_epsilon : Up (P.p k k4).ep (g.ζ + g.ν) := by
  change Up (3 * P.ThreeBoxBound + 0 + (3 * P.ThreeBoxBound + 0 + P.lam) + 0) _
  par_small h
  par_up h
theorem up_p_cm : Up (P.p k k4).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  have := h.up_pre_S; have := h.up_pre_cm; have := h.upperBound_log_secondUseSize
  change Up (k4.C₂ * k4.K * P.ThreeBoxBound * P.v * lg (2 ^ (P.l + 1)) + 0 + (k4.C₂ * k4.K * P.ThreeBoxBound * P.v * lg (P.u₂ k) + 0 +
    P.z ^ 2 * P.lam * k4.K * P.v) + ((P.pre k).S + (P.pre k).cm)) _
  par_small h
  par_up h
theorem up_p_s : Up (P.p k k4).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  have := h.up_pre_S; have := h.up_pre_s; have := h.upperBound_log_secondUseSize
  change Up (k4.C₂ * k4.K * P.ThreeBoxBound * P.v * lg (2 ^ (P.l + 1)) + 0 + (k4.C₂ * k4.K * P.ThreeBoxBound * P.v * lg (P.u₂ k) + 0 +
    P.z ^ 2 * P.lam * k4.K * P.v * (P.kt + 1) ^ 2) + ((P.pre k).s + (P.pre k).S)) _
  par_small h
  par_up h
theorem up_p_α : Up (P.p k k4).α (g.p + 12 * g.τ) := by
  have := h.up_pre_α
  have : Up (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) := (h.pw.v.up.div (.two_pow _)).mono (by par_lin h)
  have : Up (P.v / P.u₂ k) (g.p + 5 * g.ζ) := (h.pw.v.up.div lo_u₂).mono (by par_lin h)
  change Up (0 + P.v / 2 ^ (P.l + 1) * (P.T + P.T + P.T) ^ 11 + (0 + P.v / P.u₂ k * (P.T + P.T + P.T) ^ 11 + 0) +
    (P.pre k).α) _
  par_small h
  par_up h
theorem up_p_S : Up (P.p k k4).S (g.Ω + 9 * g.ζ) := by
  change Up (k4.C₂ * P.ThreeBoxBound * P.v + 0 + (k4.C₂ * P.ThreeBoxBound * P.v + 0 + P.z ^ 2 * P.lam * P.v) + 0) _
  par_small h
  par_up h

theorem up_iD : Up (P.iD k) (10 * g.ζ + 3 * g.ν) := by
  unfold Num.iD Num.i₁ Num.k₁
  par_small h
  par_up h
theorem up_r : Up (P.r k k4) (12 * g.ζ) := by
  have := h.up_iD; have := h.upperBound_boxParameter_epsilon
  unfold Num.r
  par_small h
  par_up h

end AbcFoundations.Diagonal.Choice
