import Erdos1183.AuxTable
import Erdos1183.WordRepeat

/-! Physical requests on a finite bank. Labels need only be represented
on the positions actually occurring in the finite construction. -/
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

abbrev Alphabet (U : Layout) (H a : ℕ) :=
  ℤ × ((j : ↥(Ico a H)) → ℤ × MainKey (U.slot j).m × Option (MainKey (U.slot j).m) × ℤ)

def post (U : Layout) (H a i M : ℕ) (X Y : α → ℤ) (I : α → Finset ℕ)
    (K : α → ℕ → ι) (T : α → ℕ → Bool) (x : α) : Request (U.Alphabet H a) ι :=
  ⟨I x,line (U.V H a i) M (X x) (Y x),K x,T x⟩

structure Posted (U : Layout) (H a i g M b : ℕ) (s : Finset α)
    (X Y : α → ℤ) (I : α → Finset ℕ) (K : α → ℕ → ι) : Prop extends
    U.Lines H a i g M s X Y where
  move : U.Moving H i M
  smooth : U.Smooth a i M
  within : ∀ x ∈ s, ∀ j ∈ I x, j ≤ M
  deficit : ∀ x ∈ s, ((I x).image (line (U.V H a i) M (X x) (Y x))).card+b ≤ (I x).card
  codes : ∀ x ∈ s, ∀ y ∈ s, ∀ j k, K x j = K y k ↔
    line (U.plus H a i) M (X x) (Y x) j = line (U.plus H a i) M (X y) (Y y) k

namespace Posted
variable (h : U.Posted H a i g M b s X Y I K)
include h

theorem valid {x : α} (hx : x ∈ s) (T : α → ℕ → Bool) :
    (U.post H a i M X Y I K T x).Valid b (4*(U.variation a i+1)) := by
  refine ⟨h.deficit x hx,?_⟩
  change ∀ S ⊆ I x, (S.image (line (U.V H a i) M (X x) (Y x))).card + b ≤ S.card →
    2*(S.image (line (U.V H a i) M (X x) (Y x))).card+b ≤ 2*(S.image (K x)).card+_
  intro S hS hd
  have hm (j : ℕ) (hj : j ∈ S) := h.within x hx j (hS hj)
  have he (j : ℕ) (hj : j ∈ S) := min_eq_left (hm j hj)
  have hf : S.image (line (U.V H a i) M (X x) (Y x)) =
      S.image (fun j => U.V H a i (posAt (X x) (Y x) j)) :=
    image_congr (fun j hj => by rw [line,he j hj])
  rw [hf] at hd ⊢
  have hc : (S.image (fun j => U.plus H a i (posAt (X x) (Y x) j))).card ≤
      (S.image (K x)).card := by
    apply Few.card
    refine (few_iff.mpr (show (S.image (K x)).card ≤ (S.image (K x)).card from le_rfl)).of_fibers ?_
    intro j hj k hk hjk
    simpa only [line,he j hj,he k hk] using (h.codes x hx x hx j k).mp hjk
  exact (h.move.saved h.smooth h.low (h.band _ hx) hm hd).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _)

theorem pair (hb : 0 < b) {x : α} (hx : x ∈ s) :
    ∃ u ≤ M, ∃ v ≤ M, u ≠ v ∧ Lines.hit U H a i M (X x) (Y x) u v := by
  have hd := h.deficit x hx
  let F := line (U.V H a i) M (X x) (Y x)
  by_contra he
  have hi : Set.InjOn F ↑(I x) := by
    intro u hu v hv huv
    exact of_not_not (fun hn => he ⟨u,h.within x hx _ hu,v,h.within x hx _ hv,hn,huv⟩)
  rw [card_image_of_injOn hi] at hd
  omega

end Posted
end Layout
end
end Erdos1183.Word
