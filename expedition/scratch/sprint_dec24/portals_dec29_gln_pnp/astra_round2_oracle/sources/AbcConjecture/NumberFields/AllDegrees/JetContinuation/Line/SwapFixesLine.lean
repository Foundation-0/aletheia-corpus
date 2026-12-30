import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA)

namespace SwapBase

variable {p m : ℕ}

theorem apply_eq_self {g : FinitaryGLZModPow p m} {i : ℕ} {a : AA p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : IsSwap g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have hl0 : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • eA (p := p) (j := m) l := by simp [eA]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne hl0 hli]

theorem move_line_of_isSwap {g : FinitaryGLZModPow p m} {i : ℕ} {a : AA p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : IsSwap g i) (j : ℕ) :
    mv g (ln a j) = ln a j := by
  rw [mv, ln, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul, apply_eq_self h0 hi hg]

end SwapBase

theorem swapBase : SwapBase := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.a_zeta g (Or.inl (fg_line a j)), SwapBase.move_line_of_isSwap h0 hi hg]

end AbcNumberFields.DegreeFree.Continued.Line
