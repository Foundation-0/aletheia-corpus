import Erdos1183.WordRequest

/-! Simultaneous auxiliary assignment on all physically admissible
rows of a strip. The earlier-target charge is a menu and two residues. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout

variable {U : Layout} {a b c e i j k H : ℕ} {x y : ℤ}


variable {α β : Type*} {s r : Finset α} {X Y : α → ℤ} {M g : ℕ}

open Erdos1183.Auxiliary

variable {ι : Type*} [DecidableEq ι] {I : α → Finset ℕ} {K : α → ℕ → ι}
   {T : α → ℕ → Bool} {n l : ℕ}


namespace Posted
variable (h : U.Posted H a i g M b s X Y I K)
include h

open Law Near
variable [Fintype ι] {d Z : ℕ}

theorem assign (he : e ≤ i) (p : Bank ι)
    (hp : ∀ x ∈ s, ∀ j ∈ I x, (p (K x j)).1 = 1/2)
    (ht : ∀ r ⊆ s, Fixed r (fun x => line (U.W H e) M (X x) (Y x)) →
      Few r (fun x => (I x,T x)) n)
    (h1 : 8*(4*(U.variation a i+1)) ≤ b) (h2 : 8192*d ≤ b) (h3 : 32 ≤ b)
    (hl : 4*b ≤ 2^l) (hu : 4*(Lines.charge U a e i g M * n)*2^l ≤ 2^(3*b/8)) :
    ∃ μ : Law (ι → Bool),
      (∀ y, 0 < μ.mass y → ∀ x ∈ s, y ∉ (U.post H a i M X Y I K T x).bad b d) ∧
      Priced μ p.law (1/2^l) := by
  let P := U.post H a i M X Y I K T
  have hv : ∀ r ∈ s.image P, r.Valid b (4*(U.variation a i+1)) := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact h.valid hx T
  have hf : ∀ r ∈ s.image P, ∀ j ∈ r.times, (p (r.key j)).1 = 1/2 := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact hp x hx
  obtain ⟨μ,hm,hq⟩ := Request.solve p _ hv hf h1 h2 h3 (h.through he (by omega) ht) hl hu
  exact ⟨μ,fun y hy x hx => hm y hy _ (mem_image_of_mem P hx),hq⟩

omit h [Fintype ι] [DecidableEq ι] in
theorem menu {tag : α → β} (hb : Few s tag n) (hz : 0 < Z)
    (hf : ∀ x ∈ s, ∀ y ∈ s, tag x = tag y →
      line (U.W H e) M (X x) (Y x) = line (U.W H e) M (X y) (Y y) →
      (∀ j, posAt (X x) (Y x) j ≡ posAt (X y) (Y y) j [ZMOD (Z:ℤ)]) →
      (I x,T x) = (I y,T y))
    (r : Finset α) (hr : r ⊆ s) (hW : Fixed r (fun x => line (U.W H e) M (X x) (Y x))) :
    Few r (fun x => (I x,T x)) (n*(Z*Z)) := by
  refine ((hb.restrict hr).pair ((few_residue X hz).pair (few_residue Y hz))).of_fibers ?_
  intro x hx y hy he
  obtain ⟨ht,he⟩ := Prod.mk.inj he
  obtain ⟨hX,hY⟩ := Prod.mk.inj he
  apply hf x (hr hx) y (hr hy) ht (hW _ hx _ hy)
  intro j
  exact Int.ModEq.add hX (Int.ModEq.mul_left _ hY)

end Posted
end Layout
end
end Erdos1183.Word
