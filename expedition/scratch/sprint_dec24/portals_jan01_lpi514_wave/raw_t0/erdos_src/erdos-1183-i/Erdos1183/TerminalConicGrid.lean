import Erdos1183.TerminalConicMoment
import Erdos1183.AnglePair

/-! Grid coordinates, the two reference increments, and a common
integer affine model of the unwrapped floor digits. -/

namespace Erdos1183.Terminal.Conic
open Angle Row Slot
open scoped Classical

structure Sheet where
  base : ℤ
  tilt : ℤ
  rise : ℤ

def det (u v : Point) := u.1*v.2-u.2*v.1
def at0 : Point := (0,0)
def dot (u v : Point) := u.1*v.1+u.2*v.2
def area (a b : Line) := det (direction a) (direction b)

namespace Sheet
variable {γ : Type*} {s N : ℕ} {key : ℤ → γ} {x : Point}
variable (W : Sheet) (D : ℕ) (a b e : Line)

def slope : Point := (W.tilt,W.rise)
def site (x : Point) := W.base + dot W.slope x
def pair (e : Line) : Pair := ⟨W.site e.1,W.site e.2⟩
def digit (D : ℕ) (x : Point) := W.site x / (D:ℤ)
def diff (D : ℕ) (e : Line) := (W.pair e).g D
def model (D : ℕ) (a b : Line) : Sheet where
  base := area a b * W.digit D at0
  tilt := W.diff D a * (direction b).2 - W.diff D b * (direction a).2
  rise := (direction a).1 * W.diff D b - (direction b).1 * W.diff D a

def Match (s : ℕ) (key : ℤ → γ) (e : Line) :=
  Bounded s e.1 ∧ Bounded s e.2 ∧ key (W.site e.1) = key (W.site e.2)

def error (D : ℕ) (a b : Line) (x : Point) :=
  area a b * W.digit D x - (W.model D a b).site x

theorem physical :
    area a b * (W.pair e).offset =
      det (direction e) (direction b) * (W.pair a).offset +
      det (direction a) (direction e) * (W.pair b).offset := by
  simp only [pair,Pair.offset,site,dot,slope,area,det,direction]
  ring

theorem expansion : dot (W.model D a b).slope (direction e) =
    det (direction e) (direction b)*W.diff D a + det (direction a) (direction e)*W.diff D b := by
  simp only [dot,slope,model,det]
  ring

theorem aff (x y : Point) : W.site y - W.site x = dot W.slope (direction (x,y)) := by
  simp only [site,direction,dot]
  ring

theorem digit_diff : W.digit D e.2 - W.digit D e.1 = W.diff D e := rfl

theorem at_zero (x : Point) : W.error D a b x =
    area a b * W.diff D (at0,x) - dot (W.model D a b).slope (direction (at0,x)) := by
  rw [← digit_diff]
  simp only [error,site,model,dot,direction,at0]
  ring

end Sheet
end Erdos1183.Terminal.Conic
