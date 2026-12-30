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

theorem o1 : 1 ≤ P.I₁ := by par_lin h
theorem o2 : 0 + 3 ≤ 2 ^ P.I₁ := by
  par_sizes h
  par_le h
theorem o3 : 1 ≤ P.Co := h.pw.Co.lo.pos
theorem o4 : k.K * P.Co ≤ P.Co' := by
  par_sizes h
  par_le h
theorem o5 : k.n₀ * (P.Co + P.Co') ^ 3 ≤ P.no := by
  par_sizes h
  par_le h
theorem o6 : P.no ∣ 2 ^ (P.l + 1) := by
  rw [h.pw.no]
  exact pow_dvd_pow _ (by par_lin h)
theorem o7 : k.K * P.no ≤ 2 ^ (P.l + 1) := by
  par_sizes h
  par_le h
theorem o8 : k.K * (P.Co + P.Co') * P.no ≤ P.D₁ := by
  par_sizes h
  par_le h
theorem o9 : 1 ≤ P.γ₁ := h.pw.γ₁.lo.pos
theorem o10 : P.γ₁ ≤ 2 ^ P.I₁ := by
  par_sizes h
  par_le h
theorem o11 : 6561 + k.a * P.I₁ < 2 ^ P.kb₁ := by
  par_sizes h
  par_le h
theorem o12 : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1) := by
  par_sizes h
  par_le h
theorem o13 : 6561 + k.a * P.I₁ + P.kb₁ ≤ P.q₁ := by par_lin h
theorem o14 : 0 + k.a + 1000 ≤ P.q₁ := by
  have := h.sc.consts
  par_lin h
theorem o15 : P.l + 1 ≤ P.q₁ := by par_lin h
theorem o16 : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.qa) ≤ P.y := by
  par_sizes h
  par_le h
theorem o17 : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T' := by
  par_sizes h
  par_le h
theorem o18 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁ := by
  par_sizes h
  par_le h
theorem o19 :
    P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * lg (2 ^ (P.l + 1))) + 3) + P.s ≤ P.Hb₁ := by
  par_sizes h
  par_le h
theorem o20 : (gadgetUseSizes k.K P.Co P.Co' (P.l + 1)).Fits P.Hb₁ (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁ := by
  have : Lo (P.Co * 2 ^ (P.l + 1) / k.K) (2 * g.A₁ + 2 * g.ζ + (P.l + 1) - g.ν) :=
    (h.pw.Co.lo.mul (.two_pow _)).div h.smalls.K h.K (by par_lin h)
  have : Lo (P.Co' * 2 ^ (P.l + 1) / k.K) (4 * g.A₁ + 3 * g.ζ + (P.l + 1) - g.ν) :=
    (h.pw.Co'.lo.mul (.two_pow _)).div h.smalls.K h.K (by par_lin h)
  simp only [UseSizes.Fits, gadgetUseSizes]
  par_sizes h
  constructor <;> par_le h
theorem o21 : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.qa) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.CellWindowIndex) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁) := by
  par_sizes h
  par_le h
theorem y1 : 1 ≤ P.y := h.pw.y.lo.pos
theorem D0 : 0 < P.D₁ := h.pw.D₁.lo.pos
theorem D1 : P.D₁ ≤ P.D := by
  par_sizes h
  par_le h
theorem hH : P.h ≤ P.Hb₁ := by
  par_sizes h
  par_le h
theorem firstBound_le_secondBound : P.Hb₁ ≤ P.Hb₂ := by
  par_sizes h
  par_le h

theorem l1 : 0 < P.q := h.pw.q.lo.pos
theorem l2 : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π := by
  par_sizes h
  par_le h
theorem l3 : (P.H + 1) * P.π + P.Rt * 2 + P.qa ≤ 2 ^ P.T := by
  par_sizes h
  par_le h
theorem l4 : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.Rm := by
  have : Up (Nat.log 2 P.q + 1) g.ν := h.small ((Nat.succ_le_succ h.pw.q.up.log_le).trans (by par_lin h))
  par_sizes h
  par_le h
theorem l5 : P.Rm ≤ (P.H + 1) * P.π := by
  par_sizes h
  par_le h
theorem l6 : P.H + 1 ≤ 2 ^ P.b := by
  par_sizes h
  par_le h
theorem l7 : P.b ≤ P.T := by par_lin h
theorem T0 : 10 ^ 8 ≤ P.T := by
  par_sizes h
  par_le h
theorem b1 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T := by
  par_sizes h
  par_le h
theorem b2 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.Rt * 2 ^ P.T) := by
  par_sizes h
  par_le h
theorem b3 : card (P.Sl₁ k) ≤ 2 ^ P.T := by
  par_sizes h
  par_le h
theorem b4 : (P.k₀ + k.e * P.I₁ + P.Rt + P.qa + (P.H + 1) * (P.π + card P.CellWindowIndex *
      (2 ^ (k.a * P.I₁ + 1) + card (P.Ls₁ k) + card (P.Sl₁ k)) + 1)) *
      (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.kb₁ +
        (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.xc := by
  par_sizes h
  par_le h
theorem b5 : P.xc ≤ 2 ^ P.T := by
  par_sizes h
  par_le h

end AbcFoundations.Diagonal.Choice
