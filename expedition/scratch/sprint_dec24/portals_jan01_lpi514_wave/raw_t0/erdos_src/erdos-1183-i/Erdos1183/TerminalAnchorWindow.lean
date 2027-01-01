import Erdos1183.TerminalAnchorAPI
import Erdos1183.WordIncidence
import Erdos1183.CapReserve

/-! Physical windows for a fixed slow anchor, shifted to the fast
coordinates of the arithmetic channel. -/

namespace Erdos1183.Terminal.Run.Anchor
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open Word.Layout.Rows
open scoped Classical
noncomputable section

variable {P : World} {i n d t : ℕ} {J Y : Finset ℕ}

def fast (P : World) (J : Finset ℕ) := J.image (P.fast+·)

def drift (P : World) (d t : ℕ) : ℤ := P.shift + ((t*d:ℕ):ℤ) - (P.fast:ℤ)

def slow (P : World) (i d : ℕ) :=
  factor P.book i (P.book.tier i d)

def coeff (i d : ℕ) := (channels (group i)).U ((channels (group i)).index d)
def length (P : World) (i d : ℕ) :=
  cap P.book i (P.book.tier i d) ((channels (group i)).index d)

theorem fast_card (P : World) (J : Finset ℕ) : (fast P J).card = J.card :=
  card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)

structure FixedAt (P : World) (i d t : ℕ) (J : Finset ℕ) : Prop where
  active : P.B < i
  top : i < P.top
  band : P.book.Band i d
  span : ∀ x ∈ J, ∀ y ∈ J, x ≤ y+d
  common : ∀ x ∈ J, ∀ y ∈ J, anchorKey P i (x+t*d) = anchorKey P i (y+t*d)

namespace FixedAt
variable (h : FixedAt P i d t J)
include h

theorem sub (hy : Y ⊆ J) : FixedAt P i d t Y :=
  ⟨h.active,h.top,h.band,fun x hx y hy' => h.span x (hy hx) y (hy hy'),
    fun x hx y hy' => h.common x (hy hx) y (hy hy')⟩

theorem sized : Length (length P i d) i d (slow P i d * coeff i d) :=
  (P.ready i h.active).classSize d h.band _

theorem window :
    P.book.Window (back i) i (P.book.tier i d)
      (Layout.footprint (drift P d t) (fast P J)) := by
  have hb := Layout.tier_spec h.band
  let R := Layout.footprint (drift P d t) (fast P J)
  have hp (z : ℤ) (hz : z ∈ R) : ∃ x ∈ J, P.atPos (x+t*d) = z := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨x,hx,by
      change P.shift+((x+t*d:ℕ):ℤ) = drift P d t+((P.fast+x:ℕ):ℤ)
      unfold drift
      omega⟩
  have hd : ∀ x ∈ R, ∀ y ∈ R, |x-y| ≤ (d:ℤ) := by
    intro x hx y hy
    obtain ⟨r,hr,rfl⟩ := hp x hx
    obtain ⟨s,hs,rfl⟩ := hp y hy
    have := h.span _ hr _ hs
    have := h.span _ hs _ hr
    rw [abs_le]
    change _ ≤ P.shift+((r+t*d:ℕ):ℤ)-(P.shift+((s+t*d:ℕ):ℤ)) ∧
      P.shift+((r+t*d:ℕ):ℤ)-(P.shift+((s+t*d:ℕ):ℤ)) ≤ _
    omega
  refine Layout.Window.of_key (b := i) (e := 0) (P.ready i h.active).back
    h.top hb.span ?_ ?_ (fun j _ => P.kit.sparse j) ?_
  · intro x hx y hy
    refine (hd x hx y hy).trans ?_
    exact_mod_cast hb.cover.le.trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ))))
  · intro x hx y hy
    refine (hd x hx y hy).trans ?_
    exact_mod_cast hb.upper.le.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < (2:ℕ)))
  intro x hx y hy
  obtain ⟨r,hr,rfl⟩ := hp x hx
  obtain ⟨s,hs,rfl⟩ := hp y hy
  exact h.common _ hr _ hs

end FixedAt
end
end Erdos1183.Terminal.Run.Anchor
