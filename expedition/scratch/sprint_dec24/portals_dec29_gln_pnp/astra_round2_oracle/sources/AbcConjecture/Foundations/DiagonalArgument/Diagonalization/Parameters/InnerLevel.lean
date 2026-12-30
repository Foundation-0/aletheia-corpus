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

theorem i1 : 1 ≤ P.I₂ := by par_lin h
theorem i2 : P.α k + 3 ≤ 2 ^ P.I₂ := by
  par_sizes h
  par_le h
theorem i3 : 1 ≤ P.Ci := h.pw.IsPowerOfTwoSecond.lo.pos
theorem i4 : k.K * P.Ci ≤ P.Ci' := by
  par_sizes h
  par_le h
theorem i5 : k.n₀ * (P.Ci + P.Ci') ^ 3 ≤ P.ni := by
  par_sizes h
  par_le h
theorem i6 : P.ni ∣ 2 ^ P.l₂ := by
  rw [h.pw.ni]
  exact pow_dvd_pow _ (by par_lin h)
theorem i7 : k.K * P.ni ≤ 2 ^ P.l₂ := by
  par_sizes h
  par_le h
theorem i8 : k.K * (P.Ci + P.Ci') * P.ni ≤ P.D₁ := by
  par_sizes h
  par_le h
theorem i9 : 1 ≤ P.γ₂ := h.pw.γ₂.lo.pos
theorem i10 : P.γ₂ ≤ 2 ^ P.I₂ := by
  par_sizes h
  par_le h
theorem i11 : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.kb₂ := by
  rw [h.lin.kb₂]
  par_sizes h
  par_le h
theorem i12 : 1 ≤ P.y₂ k := h.lo_y₂.pos
theorem i13 : card (P.Wn₁ k) ≤ P.y₂ k := by
  par_sizes h
  par_le h
theorem i14 : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂ := by
  par_sizes h
  par_le h
theorem i15 : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k := by
  par_sizes h
  par_le h
theorem i16 : P.c₂ + P.W₀ * 2 ^ P.T * P.nR₂ k * (4 * (k.K * 2 ^ P.l₂ * lg (2 ^ P.l₂)) + 3) + P.s ≤ P.Hb₂ := by
  par_sizes h
  par_le h
theorem i17 : (gadgetUseSizes k.K P.Ci P.Ci' P.l₂).Fits P.Hb₂ (P.W₀ * 2 ^ P.T * P.nR₂ k) P.σ₂ := by
  have : Lo (P.Ci * 2 ^ P.l₂ / k.K) (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ + P.l₂ - g.ν) :=
    (h.pw.IsPowerOfTwoSecond.lo.mul (.two_pow _)).div h.smalls.K h.K (by par_lin h)
  have : Lo (P.Ci' * 2 ^ P.l₂ / k.K) (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ + P.l₂ - g.ν) :=
    (h.pw.Ci'.lo.mul (.two_pow _)).div h.smalls.K h.K (by par_lin h)
  simp only [UseSizes.Fits, gadgetUseSizes]
  par_sizes h
  constructor <;> par_le h
theorem i18 :
    2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.Wn₁ k) * 2 ^ P.T₂)) ≤ P.cap₀ * (2 ^ (k.a * P.I₂ + 1) * P.γ₂) := by
  par_sizes h
  par_le h
theorem i19 : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.cap₁ * 2 ^ (k.a * P.I₂ + 1) := by
  par_sizes h
  par_le h
theorem i20 : ∀ b, 2 * (P.cap b * (2 ^ (k.a * P.I₂ + 1) + card (P.Wn₂ k)) + P.xw k + 1) ≤ 2 ^ P.Λ := by
  par_sizes h
  rintro (_ | _) <;> simp only [Num.cap, Bool.cond_false, Bool.cond_true] <;> par_le h
theorem i21 : P.nR₂ k < 2 ^ P.Λ := by
  par_sizes h
  par_le h
theorem i22 : P.q₂ k ≤ 2 ^ P.Λ := by
  par_sizes h
  par_le h
theorem i23 : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.Wb * 2 ^ P.T) := by
  par_sizes h
  par_le h
theorem i24 : (P.W₀ + P.Wb + 1) * P.T ^ 5 ≤ P.x₂ := by
  par_sizes h
  par_le h
theorem i25 : P.x₂ ≤ 2 ^ P.T := by
  par_sizes h
  par_le h
theorem i26 : P.W₀ * P.nR₂ k ≤ 2 ^ P.T := by
  par_sizes h
  par_le h
theorem i27 : P.c + P.sv k * 2 ^ P.T ≤ P.c₂ := by
  par_sizes h
  par_le h

theorem d1 : P.D₁ * P.mw₂ k + P.mw₂ k < 2 ^ P.d := by
  par_sizes h
  par_le h
theorem d2 : 2 ^ P.d ≤ P.D := h.pw.D.lo
theorem d3 : card (P.Wn₂ k) + (P.iD k + 1) * (P.d + 1) + 3 ≤ P.kk := by
  have := h.up_iD
  par_sizes h
  par_le h
theorem d4 : 2 * P.J₃ ≤ P.W₃ * 2 ^ (2 * P.kk) := by
  have := h.sc.w₃
  exact le_of (Up.two.mul h.up_J₃) (h.pw.W₃.lo.mul (.two_pow _)) (by par_lin h)
theorem d5 : P.c + (P.sv k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.J₃ * P.kk + 1) * 2 ^ P.T + P.s ≤ P.Hb₂ := by
  have := h.up_p₂_S
  par_sizes h
  par_le h

end AbcFoundations.Diagonal.Choice
