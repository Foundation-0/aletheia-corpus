import Erdos1183.TerminalAnchorSupport
import Erdos1183.TerminalAnchorPay
import Erdos1183.TerminalFairRow

/-! A visible row in the local step range has the common class
height as a strict cap and a near-injective fair reading. -/

namespace Erdos1183.Terminal.Run.Anchor
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open scoped Classical
noncomputable section

variable {P : World} {i d l u N x j m : ℕ} {S X A : Finset ℕ}

abbrev fair (P : World) (l : ℕ) := P.book.plus P.top (back l) l

structure Field (P : World) (S A : Finset ℕ) (N l u : ℕ) : Prop where
  active : P.B < l
  top : border u ≤ P.top
  origin : P.shift = 0
  collar : Collar P S A N l

structure Step (P : World) (N l u i d : ℕ) : Prop where
  lo : l ≤ i
  hi : i ≤ u
  band : P.book.Band i d
  bound : pad i*d ≤ N^4

namespace Field
variable (h : Field P S A N l u) (s : Step P N l u i d)
include h s

theorem fits (hx : x ∈ A) (hm : 0 < m) (hp : m ≤ pad i) :
    (World.Ray.mk i x d m).Fits P S := by
  have hk (j : ℕ) (hj : j ≤ pad i) := h.collar x hx (j*d)
    ((Nat.mul_le_mul_right d hj).trans s.bound)
  exact ⟨h.active.trans_le s.lo,(border_mono s.hi).trans h.top,s.band,hm,hp,
    fun j hj => (hk j hj).1,fun j hj =>
      P.book.Q_higher (border_mono s.lo) (hk j hj).2⟩

theorem refines (a b : ℕ) (he : fair P l a = fair P l b) :
    anchorKey P i a = anchorKey P i b := by
  have hz (z : ℕ) : P.atPos z = z := by
    change P.shift+(z:ℤ) = z
    rw [h.origin,zero_add]
  unfold anchorKey
  rw [hz,hz]
  exact Layout.key_eq.mpr ((Layout.key_eq.mp he).mono (back_mono s.lo) s.lo le_rfl)

theorem length_lt (hg : Guarded P S X l u) (ha : X ⊆ A) (hm : 0 < m)
    (hx : ∀ j < m, x+j*d ∈ X) : m < length P i d := by
  have hc := (P.ready i (h.active.trans_le s.lo)).classSize d s.band
    ((channels (group i)).index d)
  have ht : 2^i ≤ 2*length P i d := hc.early
  have hp : 0 < length P i d := by
    have : 0 < 2^i := by positivity
    omega
  have hx' : x ∈ X := by simpa using hx 0 hm
  by_contra! he
  exact hg.cap _ s.lo s.hi ⟨h.fits s (ha hx') hp hc.late,rfl⟩
    (fun j hj => hx j (lt_of_lt_of_le hj he))

theorem read (hg : Guarded P S X l u) (ha : X ⊆ A) (hm : 0 < m)
    (hx : ∀ j < m, x+j*d ∈ X) :
    (World.Ray.mk i x d m).Fits P S ∧ ¬ (World.Ray.mk i x d m).Deficient P := by
  have hh := h.length_lt s hg ha hm hx
  have hc := (P.ready i (h.active.trans_le s.lo)).classSize d s.band
    ((channels (group i)).index d)
  have hx' : x ∈ X := by simpa using hx 0 hm
  have hf := h.fits s (ha hx') hm (hh.le.trans hc.late)
  exact ⟨hf,fun hd => hg.few _ s.lo s.hi hf hd hx⟩

end Field
end
end Erdos1183.Terminal.Run.Anchor
