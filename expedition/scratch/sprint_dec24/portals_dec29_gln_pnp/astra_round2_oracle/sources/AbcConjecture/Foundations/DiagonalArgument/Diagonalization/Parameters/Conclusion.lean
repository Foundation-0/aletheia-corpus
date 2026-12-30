module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Parameters.OuterLevel

@[expose] public section

namespace AbcFoundations.Diagonal.Choice
open Log SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)

variable {k : Cst} {k4 : CstBox} {P : Num} {g : Logs} (h : Choice k k4 P g)
include h

section
variable (ε ψ cn)

theorem upperBound_card_wordIndex : Up (card (P.lay k ε ψ cn).StrandWordIndex) (P.b + g.p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact h.pw.H.up.mul h.pw.π.up
theorem up_Bus : Up (card (P.lay k ε ψ cn).Bus) (g.R + 2) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  change Up (P.Rm + (P.Rt + P.qa)) _
  par_choice h
  par_up h
omit h in
theorem card_cellBitIndex : card (P.lay k ε ψ cn).CellFaceIndex = P.H * (P.π * 2 ^ P.l) := by simp
theorem upperBound_card_cellBitIndex : Up (card (P.lay k ε ψ cn).CellFaceIndex) (g.Ω + 10 * g.ζ) := by
  rw [card_cellBitIndex]
  par_small h
  par_up h
theorem lowerBound_card_cellBitIndex : Lo (card (P.lay k ε ψ cn).CellFaceIndex) (g.Ω + 9 * g.ζ + g.ν) := by
  have : Lo P.H (P.b - 1) := by
    have e : P.H + 1 = 2 ^ (P.b - 1) * 2 := by rw [h.pw.H, ← pow_succ, Nat.sub_add_cancel (by par_lin h)]
    have := Nat.two_pow_pos (P.b - 1)
    unfold Lo
    omega
  rw [card_cellBitIndex]
  par_choice h
  par_lo h
theorem upperBound_card_copyInputBit : Up (card (P.lay k ε ψ cn).CopyInputBit) (g.Ω + 11 * g.ζ) := by
  have e : card (P.lay k ε ψ cn).CopyInputBit = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.qa) := by simp
  rw [e]
  par_choice h
  par_up h
theorem up_Cc : Up (card (P.lay k ε ψ cn).CellControlIndex) (g.p + 2 * g.τ) := by
  have e : card (P.lay k ε ψ cn).CellControlIndex = card P.CellWindowIndex * card (P.Ls₁ k) +
      (card P.CellWindowIndex * card (P.Sl₁ k) + (P.π + (P.Rm + (P.Rt * 2 + P.qa)))) * (2 + (P.T + P.T)) := by
    simp only [Fintype.card_sum, Fintype.card_prod P.CellWindowIndex, Fintype.card_prod (P.lay k ε ψ cn).CellPairCheckItem,
      Fintype.card_prod (Fin P.Rt), Fintype.card_fin, Fintype.card_bool]
  rw [e]
  par_sizes h
  par_up h
end

omit h in
theorem iD_lt_r : P.iD k < P.r k k4 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..)

omit h in
theorem window_eq_h_of_iD_le {j : ℕ} (hj : P.iD k ≤ j) : (P.Fr k).H j = P.h := by
  have : P.i₁ k ≤ P.iD k := Nat.le_add_right ..
  simp only [Num.Fr]
  split_ifs <;> omega

theorem window_lt (j : ℕ) : (P.Fr k).H j < 2 ^ P.w := by
  simp only [Num.Fr]
  par_small h
  split_ifs <;> par_le h

omit h in
theorem abs_binT_le (d : ℕ) (v : Fin (d + 1) → F) : |(binaryWeightTable d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  have : (Comp.nv v : ℤ) < 2 ^ (d + 1) := by exact_mod_cast Comp.nv_lt_two_pow v
  rw [binaryWeightTable, abs_le]
  push_cast
  omega

theorem Vs_ok_of_abs_le {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.SimulatingNetMenu k k4 φ).IsBoundedValues P.D 0 (P.r k k4) :=
  (Val.tabs_ok_of_abs_le hφ (Nat.zero_le _) le_rfl).sum
    (Val.tabs_ok_of_abs_le (fun v => h.pw.D ▸ abs_binT_le P.d v) le_rfl ((Nat.zero_add _).trans_le iD_lt_r))

theorem menu_bits (φ) : card (P.SimulatingNetMenu k k4 φ).Tb * 2 ^ (P.SimulatingNetMenu k k4 φ).a ≤ 2 ^ P.bb := by
  have tables : card (P.SimulatingNetMenu k k4 φ).Tb = P.r k k4 := by
    change card (Fin ((P.H + 1) * (P.p k k4).ep) ⊕ Fin (P.iD k + 1)) = _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm, Num.r]
  refine le_of ((tables ▸ h.up_r).mul (.two_pow _)) (.two_pow _) ?_
  change 12 * g.ζ + (8 * P.n + 8 + (P.d + 1)) ≤ _
  rw [h.lin.bb]
  par_choice h
  par_le h

theorem up_h_div : Up (P.h / P.D) (g.Ω + P.T) := (h.up_h.div h.pw.D.lo).mono (by par_lin h)
theorem up_bb : Up P.bb (74 * g.ζ) := h.lin.bb ▸ h.pw.kt.up
theorem upperBound_two_pow_auxExponent : Up (2 ^ P.bb) g.Ω := (Up.two_pow _).mono (by have := h.sc.kt; par_lin h)
theorem up_w : Up P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  par_small h
  par_up h

section
variable (ε ψ cn)

local macro "par_end" : tactic => `(tactic|
  (par_sizes h
   have := h.upperBound_card_wordIndex ε ψ cn; have := h.up_Bus ε ψ cn; have := h.upperBound_card_cellBitIndex ε ψ cn; have := h.upperBound_card_copyInputBit ε ψ cn
   have := h.up_Cc ε ψ cn; have := h.up_h_div; have := h.up_bb; have := h.upperBound_two_pow_auxExponent; have := h.up_w
   have := h.up_pre_S; have := h.up_pre_cm; have := h.up_p_cm; have := h.up_p_s; have := h.up_p_α; have := h.up_r))

theorem end_x1 : (P.k₀ + (P.H + 1) * (card (P.lay k ε ψ cn).CellControlIndex + 1) +
    (k.cp * P.q ^ 2 + 1) * (card (P.lay k ε ψ cn).StrandWordIndex + 1)) * P.T ^ 5 ≤ P.xc := by
  par_end
  par_le h
theorem end_faces : (P.p k k4).S ≤ card (P.lay k ε ψ cn).CellFaceIndex := le_of h.up_p_S (h.lowerBound_card_cellBitIndex ε ψ cn) (by omega)
theorem end_size : 20 * P.xc * P.T ^ 4 + (P.H + 1) * ((P.p k k4).s + card (P.lay k ε ψ cn).CellFaceIndex) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.lay k ε ψ cn).StrandWordIndex +
      (P.l + 2) * card (P.lay k ε ψ cn).Bus) ≤ P.sS := by
  par_end
  par_le h
theorem end_w1 : (10 ^ 5 * (P.sS + 2 ^ P.bb) * (P.bb + 1) ^ 3 + 1) * 2 ^ (P.bb + P.T) + P.D < 2 ^ P.w := by
  have kt := h.sc.kt
  have := h.up_bb; have := h.upperBound_two_pow_auxExponent
  par_choice h
  apply lt_of
  · log_up
  · log_lo
  · clear * - h kt
    par_lin h
theorem end_net : 10 ^ 7 * (10 ^ 5 * (P.sS + 2 ^ P.bb) * (P.bb + 1) ^ 4 +
    P.r k k4 * (P.T + P.r k k4 + 1) * (P.w + P.r k k4 + 1) + P.h₀ + card (P.lay k ε ψ cn).CopyInputBit + P.T) ≤ P.y := by
  par_end
  par_le h
theorem parameters_sum_le_two_pow_mul_qa : 3 * P.xc * P.T ^ 2 + (P.H + 1) * (P.p k k4).α + P.T ≤ 2 ^ (P.l + 1) * P.qa := by
  have := h.up_p_α
  par_small h
  par_le h
theorem end_c1 : P.h / P.D + 1 ≤ P.c₁ := le_of (h.up_h_div.add .one) h.pw.c₁.lo (by par_lin h)
theorem end_g1 : (P.k₀ + card (P.lay k ε ψ cn).Bus * 2 ^ (P.l + 1) + card (P.lay k ε ψ cn).StrandWordIndex * 2 ^ P.l) * 2 ^ P.T ≤
    P.g := by
  par_end
  par_le h
theorem card_mul_two_pow_add_m3_le_m1 : card P.CellWindowIndex * (card (P.Sl₁ k) * 2 ^ (P.l + 1) + P.mw₁ k) * 2 ^ P.T + P.m₃ ≤ P.m₁ := by
  par_sizes h
  par_le h
theorem mul_g_add_m1_le_c : (P.H + 3) * (P.g + P.m₁) ≤ P.c := by
  par_small h
  par_le h
theorem mul_two_pow_add_div_lt_m3 : ((P.pre k).S + (P.pre k).cm + (P.p k k4).cm) * 2 ^ P.T + P.h / P.D + 1 ≤ P.m₃ := by
  have := h.up_pre_S; have := h.up_pre_cm; have := h.up_p_cm; have := h.up_h_div
  par_choice h
  par_le h
theorem mul_g_add_m3_add_s_le_h : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  have : Lo P.h (g.Ω + 22 * g.ζ + P.T) := (h.pw.h₀.lo.mul (.two_pow _)).of_le (h.h ▸ Nat.le_succ _)
  par_small h
  par_le h
theorem end_acc : 64 * P.r k k4 * 2 ^ (card (P.lay k ε ψ cn).StrandWordIndex * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  refine le_of (((Up.lit _ : Up 64 64).mul h.up_r).mul (.two_pow _)) (.two_pow _) ?_
  par_end
  par_le h
theorem end_gain : 4 * P.r k k4 * (2 * (P.D * P.h) + 1) ^ P.r k k4 *
    2 ^ ((P.k₀ + card (P.lay k ε ψ cn).Bus * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k k4 + card (P.lay k ε ψ cn).StrandWordIndex * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  par_end
  have range : Up (2 * (P.D * P.h) + 1) P.w := by par_up h
  have count : Up (P.h + P.r k k4 + card (P.lay k ε ψ cn).StrandWordIndex * 2 ^ P.l * 2 ^ P.T + 9) P.w := by par_up h
  refine lt_of (((((Up.lit _ : Up 4 4).mul h.up_r).mul (range.pow _)).mul (.two_pow _)).mul count) (.two_pow _) ?_
  par_le h
end

theorem endP (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : EndP (P.lay k ε ψ cn) (P.SimulatingNetMenu k k4 φ) (P.Fr k) (P.p k k4) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k k4) P.h P.h₀ P.xc (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.mw₁ k)
    P.g P.m₁ P.m₃ P.bb P.w P.sS where
  hr := rfl
  hh := h.h
  H0 := by simp [Num.Fr]
  H1 := window_eq_h_of_iD_le le_rfl
  H2 := window_eq_h_of_iD_le (Nat.le_sub_one_of_lt iD_lt_r)
  Hw := h.window_lt
  ok := h.Vs_ok_of_abs_le hφ
  b1 := h.menu_bits φ
  b2 := lt_of (Up.two.mul h.pw.D.up) (.two_pow _) (by have := h.sc.kt; par_lin h)
  cells := h.l6
  T0 := h.T0
  bT := h.l7
  x1 := h.end_x1 ε ψ cn
  x2 := h.b5
  faces := h.end_faces ε ψ cn
  size := h.end_size ε ψ cn
  w1 := h.end_w1
  net := h.end_net ε ψ cn
  adv := h.parameters_sum_le_two_pow_mul_qa
  c1 := h.end_c1
  g1 := h.end_g1 ε ψ cn
  m11 := h.card_mul_two_pow_add_m3_le_m1
  m12 := h.mul_g_add_m1_le_c
  m31 := h.mul_two_pow_add_div_lt_m3
  m32 := h.mul_g_add_m3_add_s_le_h
  acc := h.end_acc ε ψ cn
  gain := h.end_gain ε ψ cn

end AbcFoundations.Diagonal.Choice
