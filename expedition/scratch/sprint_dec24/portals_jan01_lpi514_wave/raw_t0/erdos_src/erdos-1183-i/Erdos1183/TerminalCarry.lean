import Erdos1183.TerminalRunPiece
import Mathlib.Order.Sum.Order

/-! Exact lift through an independent incoming factor. All local
maximal items keep their order and maximality. The extra ideal
count belongs to the same projected family. -/

namespace Erdos1183.Terminal.Run

open Finset
open scoped Classical

variable {α β : Type*} [PartialOrder α] [PartialOrder β]
variable {wt : α → ℕ} {v : β → ℕ}
variable {I F Y G : Finset α} {J : Finset β} {U : Finset (α ⊕ β)}
variable {a d : ℕ} {S : Finset ℕ}

def combined (wt : α → ℕ) (v : β → ℕ) := Sum.elim wt v

omit [PartialOrder α] [PartialOrder β] in
theorem combined_pos (hw : ∀ x, 0 < wt x) (hv : ∀ y, 0 < v y) :
    ∀ x, 0 < combined wt v x := by
  rintro (x | y)
  · exact hw x
  · exact hv y

omit [PartialOrder α] [PartialOrder β] in
theorem weight_combined (wt : α → ℕ) (v : β → ℕ) (I : Finset α) (J : Finset β) :
    weight (combined wt v) (I.disjSum J) = weight wt I + weight v J :=
  sum_disjSum _ _ _

theorem ideal_left (hi : IsIdeal U) : IsIdeal U.toLeft :=
  fun _ _ hxy hy => mem_toLeft.mpr (hi (Sum.inl_le_inl_iff.mpr hxy) (mem_toLeft.mp hy))

theorem ideal_right (hi : IsIdeal U) : IsIdeal U.toRight :=
  fun _ _ hxy hy => mem_toRight.mpr (hi (Sum.inr_le_inr_iff.mpr hxy) (mem_toRight.mp hy))

theorem disj_ideal (hi : IsIdeal I) (hj : IsIdeal J) : IsIdeal (I.disjSum J) := by
  rintro (x | x) (y | y) hxy hy
  · exact inl_mem_disjSum.mpr (hi (Sum.inl_le_inl_iff.mp hxy) (inl_mem_disjSum.mp hy))
  · exact (Sum.not_inl_le_inr hxy).elim
  · exact (Sum.not_inr_le_inl hxy).elim
  · exact inr_mem_disjSum.mpr (hj (Sum.inr_le_inr_iff.mp hxy) (inr_mem_disjSum.mp hy))

theorem disj_peaks (hp : Peaks wt d I G) (hj : IsIdeal J) (v : β → ℕ) :
    Peaks (combined wt v) d (I.disjSum J) (G.disjSum ∅) := by
  refine ⟨disj_ideal hp.ideal hj,disjSum_mono hp.sub (empty_subset _),?_,?_⟩
  · rintro (x | x) hx
    · exact hp.equal x (inl_mem_disjSum.mp hx)
    · exact (notMem_empty _ (inr_mem_disjSum.mp hx)).elim
  · rintro (x | x) (y | y) hx hy hxy
    · exact congrArg Sum.inl
        (hp.maximal (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy) (Sum.inl_le_inl_iff.mp hxy))
    · exact (Sum.not_inl_le_inr hxy).elim
    · exact (notMem_empty _ (inr_mem_disjSum.mp hx)).elim
    · exact (notMem_empty _ (inr_mem_disjSum.mp hx)).elim

theorem disj_support
    (h : ∀ I J, IsIdeal I → IsIdeal J → a+weight v J+weight wt I ∈ S) :
    ∀ U, IsIdeal U → a+weight (combined wt v) U ∈ S := by
  intro U hu
  have hw := weight_combined wt v U.toLeft U.toRight
  rw [toLeft_disjSum_toRight] at hw
  rw [hw,Nat.add_comm (weight wt U.toLeft),← Nat.add_assoc]
  exact h _ _ (ideal_left hu) (ideal_right hu)

theorem disj_convex (hf : ConvexPart F) (hj : ConvexPart J) :
    ConvexPart (F.disjSum J) := by
  rintro (x | x) (y | y) (z | z) hx hz hxy hyz
  · exact inl_mem_disjSum.mpr (hf (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hz)
      (Sum.inl_le_inl_iff.mp hxy) (Sum.inl_le_inl_iff.mp hyz))
  · exact (Sum.not_inl_le_inr hyz).elim
  · exact (Sum.not_inl_le_inr hxy).elim
  · exact (Sum.not_inl_le_inr hxy).elim
  · exact (Sum.not_inr_le_inl hxy).elim
  · exact (Sum.not_inr_le_inl hxy).elim
  · exact (Sum.not_inr_le_inl hyz).elim
  · exact inr_mem_disjSum.mpr (hj (inr_mem_disjSum.mp hx) (inr_mem_disjSum.mp hz)
      (Sum.inr_le_inr_iff.mp hxy) (Sum.inr_le_inr_iff.mp hyz))

theorem disj_apart (ha : Apart F Y) (J : Finset β) :
    Apart (F.disjSum J) (Y.disjSum ∅) := by
  rintro (x | x) (y | y) hx hy h
  · exact ha (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy)
      (h.imp Sum.inl_le_inl_iff.mp Sum.inl_le_inl_iff.mp)
  · exact notMem_empty _ (inr_mem_disjSum.mp hy)
  · exact h.elim Sum.not_inr_le_inl Sum.not_inl_le_inr
  · exact notMem_empty _ (inr_mem_disjSum.mp hy)

variable [DecidableEq α] [DecidableEq β] [Fintype β] {E : Finset (Finset α)}

noncomputable def withCarry (E : Finset (Finset α)) (β : Type*) [PartialOrder β]
    [DecidableEq β] [Fintype β] :=
  (E ×ˢ ideals β).image fun p => p.1.disjSum p.2

omit [PartialOrder α] in
theorem withCarry_card (E : Finset (Finset α)) (β : Type*) [PartialOrder β]
    [DecidableEq β] [Fintype β] :
    (withCarry E β).card = (ideals β).card*E.card := by
  have hin : Function.Injective (fun p : Finset α × Finset β => p.1.disjSum p.2) :=
    fun _ _ h => Prod.ext (disjSum_inj.mp h).1 (disjSum_inj.mp h).2
  rw [withCarry,card_image_of_injective _ hin,card_product,Nat.mul_comm]

theorem withCarry_peaks {D : Finset ℕ} {h : ℕ} (v : β → ℕ)
    (hp : HasPeaks wt E F D h) :
    HasPeaks (combined wt v) (withCarry E β) (F.disjSum univ) D h := by
  intro U hu
  obtain ⟨⟨I,J⟩,hm,rfl⟩ := mem_image.mp hu
  obtain ⟨hI,hJ⟩ := mem_product.mp hm
  obtain ⟨d,hd,G,hG,hp,hc⟩ := hp I hI
  exact ⟨d,hd,G.disjSum ∅,disjSum_mono hG (empty_subset _),
    disj_peaks hp (mem_ideals.mp hJ) v,by simpa using hc⟩

omit [PartialOrder α] in
theorem withCarry_varies {B : Finset α}
    (hv : Varies E ((F ∪ B) ∪ Y)) :
    Varies (withCarry E β) ((F.disjSum univ ∪ B.disjSum ∅) ∪ Y.disjSum ∅) := by
  intro I hi J hj x hx hn
  obtain ⟨⟨A,B'⟩,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨⟨L,R⟩,hl,rfl⟩ := mem_image.mp hj
  rcases x with x | x
  · have h := hv A (mem_product.mp ha).1 L (mem_product.mp hl).1
      (inl_mem_disjSum.mp hx) (fun hm => hn (inl_mem_disjSum.mpr hm))
    simpa using h
  · simp

end Erdos1183.Terminal.Run
