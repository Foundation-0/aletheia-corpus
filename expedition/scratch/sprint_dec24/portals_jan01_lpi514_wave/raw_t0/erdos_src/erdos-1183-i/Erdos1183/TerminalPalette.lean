import Erdos1183.TerminalPhysical
import Erdos1183.TerminalCorrection

/-! The combined colour, physical and dot-product palette. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {J : Type*} [Fintype J] {S : Finset ℕ} {k N n s l : ℕ}
variable {m D radix u v : J → ℕ} {c C : ℕ → Fin k → ℤ}
variable {g : J → ℕ → ℤ} {L : ℕ → ℤ} {A : ∀ j, ℕ → Fin (m j) → ℤ}
variable {E : J → Finset ℤ} {P : Correction S k N}

omit [Fintype J] in
theorem slotVector_preserves (h : ∀ j, Preserves S (A j)) : Preserves S (slotVector A) := by
  intro q hq
  funext i
  exact congrFun (h i.1 q hq) i.2

theorem slotVector_dot (A : ∀ j, ℕ → Fin (m j) → ℤ) (q : Quad) :
    (slotVector A q.y - slotVector A q.x) ⬝ᵥ (slotVector A q.z - slotVector A q.x) =
      ∑ j, (A j q.y - A j q.x) ⬝ᵥ (A j q.z - A j q.x) := by
  rw [dotProduct,Fintype.sum_sigma]
  rfl

theorem dot_palette (ht : ∀ j, SlotInput P C (radix j) (g j) (A j) (E j))
    (hu : ∀ j, (E j).card ≤ u j) (hv : ∀ j, ∀ z ∈ E j, z.natAbs ≤ v j) :
    ∃ B : Finset ℤ, B.card ≤ ∏ j, u j ∧ (∀ z ∈ B, z.natAbs ≤ ∑ j, v j) ∧
      ∀ q : Quad, q.In S → C q.x = C q.y → C q.x = C q.z → C q.x = C q.t →
        (slotVector A q.y - slotVector A q.x) ⬝ᵥ (slotVector A q.z - slotVector A q.x) ∈ B := by
  let R := Fintype.piFinset E
  refine ⟨R.image (fun f => ∑ j, f j),?_,?_,?_⟩
  · apply card_image_le.trans
    rw [Fintype.card_piFinset]
    exact prod_le_prod fun j _ => hu j
  · intro z hz
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    exact (Int.natAbs_sum_le _ _).trans (sum_le_sum fun j _ =>
      hv j _ (Fintype.mem_piFinset.mp hf j))
  · intro q hq hy hz ht'
    rw [slotVector_dot]
    exact mem_image.mpr ⟨_,Fintype.mem_piFinset.mpr
      (fun j => (ht j).dots q hq hy hz ht'),rfl⟩

theorem combine_palette (hc : ∀ x ∈ S, ∀ i, (c x i).natAbs ≤ s)
    (hval : Preserves S (P.apply c))
    (ht : ∀ j, SlotInput P (P.apply c) (radix j) (g j) (A j) (E j))
    (hid : PhysicalIdentity P (P.apply c) D g L) (hl : (S.image L).card ≤ l)
    (hn : ∀ x ∈ S, ∀ y ∈ S, ((x:ℤ)-y).natAbs ≤ n)
    (hu : ∀ j, (E j).card ≤ u j) (hv : ∀ j, ∀ z ∈ E j, z.natAbs ≤ v j) :
    ∃ B : Finset ℤ, Palette S (P.apply c) (slotVector A) B ∧
      B.card ≤ paletteCount N s l (Fintype.card J) (∏ j, u j) ∧
      ∀ z ∈ B, z.natAbs ≤ paletteHeight N s n (∑ j, v j) := by
  obtain ⟨B,hb,hbz,hphys⟩ := physical_palette ht hid hl hn
  obtain ⟨F,hf,hfz,hdot⟩ := dot_palette ht hu hv
  let G := signedRange (2*(N*s))
  refine ⟨G ∪ B ∪ F,⟨hval,slotVector_preserves (fun j => (ht j).vectors),?_,?_,?_⟩,?_,?_⟩
  · intro x hx y hy i
    refine mem_union_left _ (mem_union_left _ (mem_signedRange.mpr ?_))
    have := P.apply_bound hc hx i
    have := P.apply_bound hc hy i
    omega
  · intro x hx y hy hc' ha
    exact mem_union_left _ (mem_union_right _ (hphys x hx y hy hc' ha))
  · intro q hq hy hz ht'
    exact mem_union_right _ (hdot q hq hy hz ht')
  · have hG : G.card = 4*(N*s)+1 := by rw [card_signedRange]; omega
    have h1 := card_union_le G B
    have h2 := card_union_le (G ∪ B) F
    unfold paletteCount
    omega
  · intro z hz
    unfold paletteHeight
    rcases mem_union.mp hz with h | h
    · rcases mem_union.mp h with h | h
      · have := mem_signedRange.mp h
        omega
      · have := hbz _ h
        omega
    · have := hfz _ h
      omega

end Erdos1183.Terminal
