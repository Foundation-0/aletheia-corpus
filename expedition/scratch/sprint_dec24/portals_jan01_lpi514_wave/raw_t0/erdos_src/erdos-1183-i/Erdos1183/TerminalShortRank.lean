import Erdos1183.TerminalPrefix
import Erdos1183.TerminalMultiplicity
import Mathlib.Data.Nat.ModEq

/-! A rectangle cap and width bound suffice for a uniform estimate
on every weighted rank fibre. Chain lengths are used only modulo
the rectangle cap. -/

namespace Erdos1183.Terminal
open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {I J : Finset α} {S : Finset ℕ} {K w a : ℕ} {c : α → Fin w}

omit [Fintype α] in
theorem RectangleFree.same_rank (hr : RectangleFree S K) (hw : ∀ x, 0 < wt x)
    (hs : ∀ X, IsIdeal X → a+weight wt X ∈ S)
    (hc : ChainCover c) (hi : IsIdeal I) (hj : IsIdeal J)
    (hl : I.card ≤ J.card) (he : weight wt I = weight wt J)
    (hm : ∀ i, plen c I i ≡ plen c J i [MOD K]) : I = J := by
  have hd := hr.difference hw hs hi hj hl
  have hsub : I ⊆ J := by
    intro x hx
    have hle : plen c I (c x) ≤ plen c J (c x) :=
      (hm _).le_of_lt_add (lt_of_le_of_lt (plen_difference c I J _) (Nat.add_lt_add_left hd _))
    exact (prefix_mem.mp (hc.prefix_sub hi hj hle (prefix_mem.mpr ⟨hx,rfl⟩))).1
  refine Subset.antisymm hsub ?_
  intro x hx
  by_contra hn
  exact (weight_strict wt hw hsub ⟨x,hx,hn⟩).ne he

theorem RectangleFree.rank_card (hr : RectangleFree S K) (hw : ∀ x, 0 < wt x)
    (hs : ∀ X, IsIdeal X → a+weight wt X ∈ S) (hwidth : WidthLE α w) (t : ℕ) :
    (rankFamily wt t).card ≤ K^w := by
  have hi : IsIdeal (∅ : Finset α) := by intro _ _ _ h; simp at h
  have hk : 0 < K := lt_of_le_of_lt (Nat.zero_le _) (hr.difference hw hs hi hi le_rfl)
  obtain ⟨c,hc⟩ := hwidth.chain_cover
  let f (I : Finset α) (i : Fin w) : Fin K := ⟨plen c I i % K,Nat.mod_lt _ hk⟩
  have hle : (rankFamily wt t).card ≤ (univ : Finset (Fin w → Fin K)).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro I hI J hJ he
    obtain ⟨hI,hi⟩ := mem_filter.mp hI
    obtain ⟨hJ,hj⟩ := mem_filter.mp hJ
    have hm : ∀ i, plen c I i ≡ plen c J i [MOD K] :=
      fun i => congrArg Fin.val (congrFun he i)
    rcases le_total I.card J.card with hl | hl
    · exact hr.same_rank hw hs hc (mem_ideals.mp hI) (mem_ideals.mp hJ) hl
        (hi.trans hj.symm) hm
    exact (hr.same_rank hw hs hc (mem_ideals.mp hJ) (mem_ideals.mp hI) hl
      (hj.trans hi.symm) (fun i => (hm i).symm)).symm
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin] using hle

end Erdos1183.Terminal
