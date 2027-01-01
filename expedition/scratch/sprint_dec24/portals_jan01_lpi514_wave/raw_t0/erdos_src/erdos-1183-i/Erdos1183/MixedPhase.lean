import Erdos1183.CRTProduct
import Erdos1183.TerminalSlotInput
import Erdos1183.ReturnOrigin

/-! One error per occupied site suffices. A common translation of an
additive quadruple has zero effect on its mixed quadratic difference. -/
namespace Erdos1183.Metric
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row

open Erdos1183.Slot
variable {m : ℕ} {p : Fin m → ℕ} {b : Choice p} {v w : Fin m → ℤ}
    {q H W : ℤ}

open Erdos1183.Terminal
variable {S : Finset ℕ} {G u e : ℕ → ℤ} {A : ℕ → Fin m → ℤ}
    {d D E J B L : ℤ} {Q Q' : Quad} {P : ℕ}


def energy (J d : ℤ) (u e : ℕ → ℤ) (x : ℕ) := J*(d*u x + e x)^2

def vdot (A : ℕ → Fin m → ℤ) (Q : Quad) :=
  (A Q.y - A Q.x) ⬝ᵥ (A Q.z - A Q.x)

def vinner (p : Fin m → ℕ) (A : ℕ → Fin m → ℤ) (Q : Quad) :=
  inner p (A Q.y-A Q.x) (A Q.z-A Q.x)

theorem rep_sub {g h : ℤ} (hv : Represents b v g) (hw : Represents b w h) :
    Represents b (v-w) (g-h) := by
  intro i
  rw [Pi.sub_apply,Int.cast_sub,hv i,hw i]
  unfold coord
  rw [Int.cast_sub,mul_sub]

theorem mixed_identity {R : Type*} [CommRing R] (x y z t a : R) (h : x+t = y+z) :
    (x-a)^2+(t-a)^2-((y-a)^2+(z-a)^2) = 2*((y-x)*(z-x)) := by
  rw [show t = y+z-x by rw [← h]; ring]
  ring

theorem mix_mod (hp : ∀ i, (p i).Prime) (hq : Q.In S) (hg : Preserves S G)
    (ha : ∀ x ∈ S, Represents b (A x) (G x)) {a : ℤ}
    (hc : ∀ x ∈ ({Q.x,Q.y,Q.z,Q.t} : Finset ℕ), (G x : ZMod (radix p)) =
      ((a+(d*u x+e x) : ℤ) : ZMod (radix p))) :
    ((2*vinner p A Q : ℤ) : ZMod (radix p)) =
      ((Q.eval (energy (phaseNum b) d u e) : ℤ) : ZMod (radix p)) := by
  have hm := inner_mod hp (rep_sub (ha _ hq.2.1) (ha _ hq.1))
    (rep_sub (ha _ hq.2.2.1) (ha _ hq.1))
  have hq' : (G Q.x : ZMod (radix p))+G Q.t = (G Q.y : ZMod (radix p))+G Q.z := by
    have he : G Q.x + G Q.t = G Q.y + G Q.z := sub_eq_zero.mp (hg Q hq)
    simpa only [Int.cast_add] using congrArg (fun x : ℤ => (x : ZMod (radix p))) he
  have hc' (x : ℕ) (hx : x ∈ ({Q.x,Q.y,Q.z,Q.t} : Finset ℕ)) :
      (d : ZMod (radix p))*u x + e x = (G x : ZMod (radix p))-a := by
    rw [hc x hx]
    push_cast
    ring
  have hh := mixed_identity _ _ _ _ (a : ZMod (radix p)) hq'
  rw [Int.cast_mul,vinner,hm,Quad.eval]
  unfold energy
  push_cast
  rw [hc' Q.x (by simp),hc' Q.y (by simp),hc' Q.z (by simp),hc' Q.t (by simp)]
  calc
    _ = (phaseNum b : ZMod (radix p)) * (2*(((G Q.y : ZMod (radix p))-G Q.x)*
          ((G Q.z : ZMod (radix p))-G Q.x))) := by ring
    _ = _ := by rw [← hh]; ring


def loss (D E B : ℤ) := (D^2+2*D*E)*B

theorem energy_error (hd : |d| ≤ D) (hb : 0 < B)
    {x y : ℕ} (he : |e x| ≤ E) (he' : e x = e y)
    (h1 : modBin P B (J*u x) = modBin P B (J*u y))
    (h2 : modBin P B (J*u x^2) = modBin P B (J*u y^2)) :
    ShortMod P (loss D E B) (energy J d u e x - energy J d u e y) := by
  have hsq : |d^2| ≤ D^2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hd _
  have hh : |2*d*e x| ≤ 2*D*E := by
    rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd (by decide)) he (abs_nonneg _)
      (mul_nonneg (by decide) ((abs_nonneg _).trans hd))
  have ha := ((ShortMod.of_bin hb h2).mul hsq).add ((ShortMod.of_bin hb h1).mul hh)
  rw [show energy J d u e x - energy J d u e y =
      d^2*(J*u x^2-J*u y^2)+2*d*e x*(J*u x-J*u y) by
        unfold energy; rw [he']; ring,loss,add_mul]
  exact ha

end
end Erdos1183.Metric
