module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Cells

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open Splitting

theorem diagonal (h₁ : RatedCrossingExpansion) (h₂ : RatedCayleyRouting) : False := by
  obtain ⟨a, e, K, n₀, a1, e1, K1, L⟩ := level h₁ h₂
  obtain ⟨cp, hp⟩ := place_words
  obtain ⟨e', e8, par⟩ := par_exists ⟨a, e, K, n₀, cp⟩ a1 e1 K1
  obtain ⟨x, c, c₂, C, c2, cx, c3, c4, xC, W⟩ := shrink e'
  have c8 : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) e8).trans cx
  obtain ⟨C₁, th⟩ := thick c2 c8 c4 xC c3 W
  obtain ⟨C₂, X⟩ := thick_across_copies (c2.trans ((Nat.le_self_pow (by omega) c).trans c8)) th
  obtain ⟨C₃, Y⟩ := thin (by omega) c2 cx c4 xC c3 W th
  obtain ⟨n₁, β, K', K0, q⟩ := quad_of h₁ (x + 1)
  obtain ⟨P, h⟩ := par ⟨e', x, C, C₂, C₃, n₁, β, K'⟩ rfl K0
  obtain ⟨φ, hφ⟩ := q _ _ _ h.x1 h.x2 h.x3
  obtain ⟨ε⟩ := exists_eps P.T' (P.l + 1)
  obtain ⟨ψ, p1, p2⟩ := hp P.T (P.H + 1) P.π P.q P.b P.Rm h.l1 P.H.succ_pos h.l6 h.l7 h.l2
    (le_trans (by omega) h.l3) h.l4 h.l5
  obtain ⟨cn⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (P.H + 1) × Fin P.π ⊕ Fin P.Rt × Bool ⊕ Fin P.qa)
    (β := Bits P.T) (by simpa [add_assoc] using h.l3)
  have c0 : card Val.nil.Tb = 0 := Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))
  have cf : card (@Fac Val.nil) = 6561 := by rw [card_fac, c0]; rfl
  obtain ⟨V₁, E, v1, v2, v3, -, v5, v6, v7⟩ := L Val.nil P.D₁ 1 (P.l + 1) P.I₁ P.Co P.Co' P.no (a * P.I₁ + 1) P.γ₁ P.kb₁
    Val.nil_isBoundedValues h.o1 h.o2 h.o3 h.o4 h.o5 h.o6 h.o7 h.o8 h.o9 h.o10 le_rfl (cf ▸ h.o11)
  have cP : card (P.lay ⟨a, e, K, n₀, cp⟩ ε ψ cn).CopyInputBit = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.qa) := by simp
  refine ending (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.x10)) (E := E) p1
    (fun Kv _ => by simpa using p2 Kv) (fun z => ⟨(nrm_anti h.D0 h.D1 _).trans (v5 z).1, (v5 z).2⟩) (fun f hf => ?_)
    fun j => cells h L X Y K0 hφ v1 v2 (by rwa [c0, Nat.zero_add] at v3) (v6 P.q₁ h.o12 (cf ▸ h.o13) h.o14 h.o15) ε ψ cn j
  exact balance (𝓛 := P.lay ⟨a, e, K, n₀, cp⟩ ε ψ cn) (P := ⟨P.Fr _, P.Hb₁, 1, 1, P.c₁, P.σ₁⟩)
    (v7 P.T' P.T P.y P.n₁ P.σ₁ ε _ _ (cond · (16 * a * 2 ^ (a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.CellWindowIndex))) h.y1
      (cP ▸ h.o16) rfl h.o17 h.o18 h.D1 rfl (flat₁ h) h.o19 h.o20 (cP ▸ h.o21)
      (Nat.le_mul_of_pos_right _ (by positivity)) f hf) le_rfl (by simp) h.b1 h.b2 (by positivity) h.b3 h.l6 h.T0 h.l7
    h.b4 h.b5

end
end AbcFoundations.Diagonal
