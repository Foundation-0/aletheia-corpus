module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Parameters.ComplexityBoundsCost

@[expose] public section

namespace AbcFoundations.Diagonal.Choice
open Log SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)

variable {k : Cst} {k4 : CstBox} {P : Num} {g : Logs} (h : Choice k k4 P g)
include h

theorem x1 : 1 ≤ P.C₀ := h.pw.C₀.lo.pos
theorem x2 : 32 * (k4.x + 1 + 1) * (P.C₀ + k4.β) ≤ P.C₀' := by
  par_sizes h
  par_le h
theorem x3 : k4.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  par_sizes h
  par_le h
theorem x4 : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  par_sizes h
  par_le h
theorem x5 : 0 < P.n := h.pw.n.lo.pos
theorem x6 : P.n ≤ P.T := by
  par_sizes h
  par_le h
theorem x7 : 256 * k4.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  par_sizes h
  par_le h
theorem x8 : 512 * k4.C ^ 2 ≤ P.C₀ := by
  par_sizes h
  par_le h
theorem x9 : 256 * k4.C ^ 2 * (k4.x + 2) * (P.C₀ + k4.β) ≤ P.C₀' := by
  par_sizes h
  par_le h
theorem x10 : (P.C₀ + P.C₀' + k4.β) * P.n ≤ P.D := by
  par_sizes h
  par_le h
theorem x11 : (P.T + P.T + P.T) ^ k4.C₂ ≤ 2 ^ (P.l + 1) := le_of (h.up_T₃.pow _) (.two_pow _) (by rw [h.lin.l]; omega)
theorem x12 : (card P.CellWindowIndex * card (P.Sl₁ k) + (P.π + (P.Rm + (P.Rt * 2 + P.qa)))) * 2 ^ (P.l + 1) ≤ P.v := by
  par_sizes h
  par_le h
theorem x13 : 2 ^ (3 * P.T / 4 + k4.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  have := h.sc.consts
  exact le_of ((Up.two_pow _).mul (.two_pow _)) h.pw.v.lo (by par_lin h)
theorem x14 : k4.C₂ * P.v₀ ≤ P.v := by
  par_sizes h
  par_le h
theorem x15 : k4.C₂ * P.v ≤ 2 ^ P.T := by
  par_sizes h
  par_le h
theorem x16 : (P.T + P.T + P.T) ^ k4.C₂ ≤ P.u₂ k := le_of (h.up_T₃.pow _) lo_u₂ (by rw [h.lin.l]; omega)
theorem x17 : (P.W₀ + P.Wb) * P.u₂ k ≤ P.v := by
  par_sizes h
  par_le h
theorem x18 : 2 ^ (3 * P.T / 4 + k4.C₂) * P.u₂ k ≤ P.v := by
  have := h.sc.consts
  exact le_of ((Up.two_pow _).mul h.up_u₂) h.pw.v.lo (by par_lin h)
theorem x19 : P.kk ≤ P.T := by par_lin h
theorem x20 : P.kk ^ 2 ≤ P.z ^ k4.e' := le_of (h.pw.kk.up.pow _) (h.pw.z.lo.pow _) h.sc.τ
theorem x21 : k4.C₃ ≤ P.z := by
  par_sizes h
  par_le h
theorem x22 : (Nat.log 2 P.T + 2) ^ k4.C₃ ≤ P.lam := le_of (h.up_log_T.pow _) h.pw.lam.lo h.sc.ζ
theorem x23 : k4.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  par_sizes h
  par_le h
theorem x24 : P.W₃ * 2 ^ (2 * P.kk) * (P.kk + 1) ≤ P.v := by
  have := h.sc.w₃
  exact le_of ((h.pw.W₃.up.mul (.two_pow _)).mul (h.pw.kk.up.add .one)) h.pw.v.lo (by par_lin h)
theorem x25 : 2 ^ (P.T / 2 + 2 * P.kk + P.kt) * P.T ^ k4.C₃ ≤ P.v := by
  have := h.sc.consts
  have := h.sc.kt
  exact le_of ((Up.two_pow _).mul ((h.up_T₃.of_le (by omega)).pow _)) h.pw.v.lo (by par_lin h)
theorem x26 : k4.C₃ * P.v₀ ≤ P.v := by
  par_sizes h
  par_le h
theorem x27 : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  par_sizes h
  par_le h
theorem x28 : 2 ≤ P.kk := by par_lin h

end AbcFoundations.Diagonal.Choice
