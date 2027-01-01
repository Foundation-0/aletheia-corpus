import Erdos1183.TerminalFibre

/-! Use the actual successful vertical bases as horizontal support.
The sparse-triple centers have a genuine positive displacement in
the enlarged box and twice that displacement fits in the window. -/

namespace Erdos1183.Terminal

open Finset Neighbourhood
open scoped Classical

variable {S : Finset ℕ} {M j y q i : ℕ} {v : RunRow} {D : Neighbourhood}

def verticalPositions (S : Finset ℕ) (M : ℕ) (v : RunRow) :=
  (success S M [v]).image (v.base+·)

theorem verticalPositions_card (S : Finset ℕ) (M : ℕ) (v : RunRow) :
    (verticalPositions S M v).card = (success S M [v]).card :=
  card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)

theorem verticalPositions_mem : y ∈ verticalPositions S M v ↔
    v.base ≤ y ∧ y ≤ v.base+M ∧ row y v.step v.gaps ⊆ S := by
  constructor
  · intro hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨hj,hh⟩ := mem_success.mp hj
    exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left hj _,hh _ (by simp)⟩
  · rintro ⟨hlo,hhi,hr⟩
    refine mem_image.mpr ⟨y-v.base,mem_success.mpr ⟨by omega,?_⟩,by omega⟩
    intro u hu
    have he : u = v := by simpa using hu
    rw [he,RunRow.sites,Nat.add_sub_of_le hlo]
    exact hr

theorem verticalPositions_diameter {x : ℕ}
    (hx : x ∈ verticalPositions S M v) (hy : y ∈ verticalPositions S M v) :
    ((x:ℤ)-y).natAbs ≤ M := by
  obtain ⟨hx0,hx1,_⟩ := verticalPositions_mem.mp hx
  obtain ⟨hy0,hy1,_⟩ := verticalPositions_mem.mp hy
  omega

noncomputable def rareCenters (D : Neighbourhood) (S : Finset ℕ)
    (M : ℕ) (v : RunRow) (q i : ℕ) :=
  (success S M [v]).filter fun j =>
    ∃ t : ℕ, 0 < t ∧ 2*t ≤ M ∧ D.Near q i t ∧
      row (v.base+j-t) v.step v.gaps ⊆ S ∧ row (v.base+j+t) v.step v.gaps ⊆ S

theorem rareCenters_card (D : Neighbourhood) (S : Finset ℕ)
    (M : ℕ) (v : RunRow) (q i : ℕ) :
    (D.exceptional (verticalPositions S M v) q i).card ≤ (rareCenters D S M v q i).card := by
  refine card_le_card_of_injOn (fun y => y-v.base) ?_ ?_
  · intro y hy
    obtain ⟨hy,⟨t,ht,hn,hle,hminus,hplus⟩⟩ := mem_filter.mp hy
    obtain ⟨hlo,hhi,hr⟩ := verticalPositions_mem.mp hy
    obtain ⟨hl,_,hm⟩ := verticalPositions_mem.mp hminus
    obtain ⟨_,hu,hp⟩ := verticalPositions_mem.mp hplus
    change y-v.base ∈ rareCenters D S M v q i
    refine mem_filter.mpr ⟨mem_success.mpr ⟨by omega,?_⟩,t,ht,by omega,hn,?_,?_⟩
    · intro u hu
      have he : u = v := by simpa using hu
      rw [he,RunRow.sites,Nat.add_sub_of_le hlo]
      exact hr
    · rwa [Nat.add_sub_of_le hlo]
    · rwa [Nat.add_sub_of_le hlo]
  · intro x hx y hy he
    change x-v.base = y-v.base at he
    have h1 := (verticalPositions_mem.mp (mem_filter.mp hx).1).1
    have h2 := (verticalPositions_mem.mp (mem_filter.mp hy).1).1
    omega

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {Y : Finset α} {k R w : ℕ}

theorem AllStarts.positions (h : AllStarts S wt Y v) :
    ∀ Z ∈ Tree.traces Y, v.base+weight wt Z ∈ verticalPositions S (weight wt Y) v := by
  intro Z hz
  exact verticalPositions_mem.mpr ⟨Nat.le_add_right _ _,
    Nat.add_le_add_left (weight_mono _ (Tree.mem_traces.mp hz).1) _,h Z hz⟩

theorem AllStarts.main_count (h : AllStarts S wt Y v)
    (hg : D.Guard (verticalPositions S (weight wt Y) v) k) (hk : 0 < k)
    (hpos : ∀ x, 0 < wt x) (hq : ∀ i, 0 < i → i ≤ k*k*k → i ∣ q)
    (hw : WidthLE ↥Y w)
    (hr : D.FibreInput (verticalPositions S (weight wt Y) v) q
      (latticeRadius w (D.errorSize k)) R ↥Y) :
    LightCap wt Y (fibreCost k R) ∧
      (Tree.traces Y).card ≤ (success S (weight wt Y) [v]).card*fibreCost k 1 +
        (rareCenters D S (weight wt Y) v q (pairRadius (D.errorSize k))).card*fibreCost k R := by
  obtain ⟨h1,h2⟩ := hg.light hk hpos h.positions hq hw hr
  rw [verticalPositions_card] at h2
  exact ⟨h1,h2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (rareCenters_card _ _ _ _ _ _)) _)⟩

end Erdos1183.Terminal
