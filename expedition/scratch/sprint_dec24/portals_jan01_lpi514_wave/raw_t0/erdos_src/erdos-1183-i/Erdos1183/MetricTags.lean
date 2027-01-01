import Erdos1183.MixedPhase

/-! Four independent site tags suffice to determine the dot product.
The corners can coincide, including the three-term progression case. -/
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


def four {β : Type*} (f : ℕ → β) (Q : Quad) := ((f Q.x,f Q.t),(f Q.y,f Q.z))

def site (b : Choice p) (L B : ℤ) (u e : ℕ → ℤ) (x : ℕ) :=
  (joint b L B (u x),e x)

theorem site_error (hd : |d| ≤ D) (hb : 0 < B) {x y : ℕ} (he : |e x| ≤ E)
    (ht : site b L B u e x = site b L B u e y) :
    ShortMod (radix p) (loss D E B)
      (energy (phaseNum b) d u e x - energy (phaseNum b) d u e y) := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj ht
  exact energy_error hd hb he h2 (same_phase h1) (same_rough h1)

theorem quad_error (hd : |d| ≤ D) (hb : 0 < B) (he : ∀ x ∈ S, |e x| ≤ E)
    (hq : Q.In S)
    (ht : four (site b L B u e) Q = four (site b L B u e) Q') :
    ShortMod (radix p) (4*loss D E B)
      (Q.eval (energy (phaseNum b) d u e)-Q'.eval (energy (phaseNum b) d u e)) := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj ht
  obtain ⟨hx,ht⟩ := Prod.mk.inj h1
  obtain ⟨hy,hz⟩ := Prod.mk.inj h2
  have ha := (site_error hd hb (he Q.x hq.1) hx).add (site_error hd hb (he Q.t hq.2.2.2.1) ht)
  have hc := (site_error hd hb (he Q.y hq.2.1) hy).add (site_error hd hb (he Q.z hq.2.2.1) hz)
  exact ((ha.sub hc).mono (by omega : _ ≤ 4*loss D E B)).congr (by unfold Quad.eval; push_cast; ring)

structure Rounding (p : Fin m → ℕ) (q H W D E B : ℤ) : Prop where
  prime : ∀ i, (p i).Prime
  pos : 1 ≤ q
  lower : ∀ i, q ≤ (p i:ℤ)
  upper : ∀ i, (p i:ℤ) ≤ q+H
  small : 8*m*W^2 < q
  narrow : 4*m*H*W^2 < q
  bins : 0 < B
  sharp : 2*q*(4*loss D E B) ≤ (radix p:ℤ)

def Charted (Q : Quad) (b : Choice p) (A : ℕ → Fin m → ℤ) (d : ℤ)
    (u e : ℕ → ℤ) : Prop :=
  ((2*vinner p A Q : ℤ) : ZMod (radix p)) =
    ((Q.eval (energy (phaseNum b) d u e) : ℤ) : ZMod (radix p))

theorem Rounding.exact_dot (h : Rounding p q H W D E B) (hd : |d| ≤ D)
    (he : ∀ x ∈ S, |e x| ≤ E)
    (ha : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |A x i-A y i| ≤ W)
    (h1 : Q.In S) (h2 : Q'.In S)
    (hc : Charted Q b A d u e) (hc' : Charted Q' b A d u e)
    (ht : four (site b L B u e) Q = four (site b L B u e) Q') :
    vdot A Q = vdot A Q' := by
  have hi (T : Quad) (hT : T.In S) : Approx (radix p) q (vinner p A T) (vdot A T) :=
    inner_approx h.prime (by have := h.pos; omega) h.lower h.upper h.small h.narrow
      (v := A T.y-A T.x) (w := A T.z-A T.x)
      (ha T.y hT.2.1 T.x hT.1) (ha T.z hT.2.2.1 T.x hT.1)
  apply (hi _ h1).unique (hi _ h2) h.pos h.sharp
  apply (quad_error hd h.bins he h1 ht).congr
  rw [Int.cast_sub,Int.cast_sub]
  exact congrArg₂ (· - ·) hc.symm hc'.symm

end
end Erdos1183.Metric
