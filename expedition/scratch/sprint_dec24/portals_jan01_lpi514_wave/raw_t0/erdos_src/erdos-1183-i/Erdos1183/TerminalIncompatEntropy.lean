import Erdos1183.TerminalIncompatDirect
import Erdos1183.TerminalCarry

/-! In the active factor the local cube exclusion suffices, and
in the carried factor we use only the number of distinct shifts.
Their product controls all antichain subset sums. -/

namespace Erdos1183.Terminal
open Finset Run
open scoped Classical

variable {α β : Type*} [DecidableEq α] [Fintype α] [PartialOrder α]
  [DecidableEq β] [Fintype β] [PartialOrder β]
variable {wt : α → ℕ} {v : β → ℕ}
variable {S : Finset ℕ} {a p D E k : ℕ}

theorem SparseAnti.of_cube (hc : CubeFree S k) (hb : ProductBound 2 p k D)
    (hw : ∀ x, 0 < wt x) (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) :
    SparseAnti wt p D := by
  intro Y ha hy
  exact (cube_support (binary_norm (fun x _ => hw x)) (by decide : 0 < 2)
    (fun _ _ => binary_card _ _) hc (ha.expose hs)).trans (hb.lower hy)

theorem SparseAnti.of_shifts (h : S.card ≤ 2^D)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) :
    SparseAnti wt p D := by
  intro Y ha _
  exact (card_le_card_of_injOn _ (fun _ hz => ha.expose hs _ hz)
    (fun _ _ _ _ he => Nat.add_left_cancel he)).trans h

omit [Fintype α] [Fintype β] in
theorem SparseAnti.combine (hl : SparseAnti wt p D) (hr : SparseAnti v p E) :
    SparseAnti (combined wt v) p (D+E) := by
  intro Y ha hy
  have ha₁ : Anti Y.toLeft := fun _ _ hx hz hxz => Sum.inl.inj
    (ha (mem_toLeft.mp hx) (mem_toLeft.mp hz) (Sum.inl_le_inl_iff.mpr hxz))
  have ha₂ : Anti Y.toRight := fun _ _ hx hz hxz => Sum.inr.inj
    (ha (mem_toRight.mp hx) (mem_toRight.mp hz) (Sum.inr_le_inr_iff.mpr hxz))
  have hsum : Y.toLeft.card + Y.toRight.card ≤ p := card_toLeft_add_card_toRight.le.trans hy
  let U := sums (binary wt) Y.toLeft
  let V := sums (binary v) Y.toRight
  have hs : sums (binary (combined wt v)) Y ⊆
      (U ×ˢ V).image (fun z => z.1+z.2) := by
    intro z hz
    obtain ⟨X,hx,rfl⟩ := binary_sums.mp hz
    have hh := weight_combined wt v X.toLeft X.toRight
    rw [toLeft_disjSum_toRight] at hh
    exact mem_image.mpr ⟨(weight wt X.toLeft,weight v X.toRight),mem_product.mpr
      ⟨binary_sums.mpr ⟨_,fun _ h => mem_toLeft.mpr (hx (mem_toLeft.mp h)),rfl⟩,
       binary_sums.mpr ⟨_,fun _ h => mem_toRight.mpr (hx (mem_toRight.mp h)),rfl⟩⟩,hh.symm⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_product,pow_add]
  exact Nat.mul_le_mul (hl _ ha₁ (by omega)) (hr _ ha₂ (by omega))

end Erdos1183.Terminal
