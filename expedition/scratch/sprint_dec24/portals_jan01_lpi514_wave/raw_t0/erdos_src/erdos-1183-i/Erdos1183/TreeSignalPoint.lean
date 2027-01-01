import Erdos1183.TreeSignal
import Erdos1183.GiantThreshold

/-! Transfer a pair of points in two copies to the angular test of
their projected incoming weights. A signal may be near a coordinate
of the charged copy rather than at that very coordinate. -/

namespace Erdos1183.Tree.Sweep
open Finset Segment
open scoped Classical BigOperators
open Erdos1183.Terminal.Giant

variable {M E : ℤ} {T J Z A x y p q d z w : ℕ}
    {V : Erdos1183.Angle.Channel M} {S : Axis}
    {names : ℕ → Finset ℕ}
    {ι β : Type*} [Fintype ι] {key : ℤ → β} {i : ι}
    {U : Erdos1183.Angle.Frame ι M key}

theorem of_threshold (V : Erdos1183.Angle.Channel M) (hZ : 0 < Z)
    (hm : 128*(Z:ℤ)*(J+1:ℕ) ≤ M) (he : 4*E ≤ M*Threshold.cutoff V) :
    Sweep V (Threshold.cutoff V) J Z E := by
  have hu : 2 ≤ M := by
    push_cast at hm
    have hh := le_mul_of_one_le_right (show 0 ≤ 128*(Z:ℤ) by positivity)
      (show (1:ℤ) ≤ J+1 by omega)
    omega
  exact ⟨Threshold.lower V,hZ,hm,(Threshold.fits V).2,Threshold.inside hu he⟩

def Match (V : Erdos1183.Angle.Channel M) (J T x y : ℕ) :=
  ∃ d ≤ T, ∃ z w : ℕ, V.Seen d (reading z w) ∧
    |(x:ℤ)-z| ≤ J*(d:ℤ) ∧ |(y:ℤ)-w| ≤ J*(d:ℤ)

theorem match_of_signal (hs : Signal U d i z w) (hd : d ≤ T)
    (hx : |(x:ℤ)-z| ≤ J*(d:ℤ)) (hy : |(y:ℤ)-w| ≤ J*(d:ℤ)) :
    Match (U.data i) J T x y :=
  ⟨d,hd,z,w,hs.seen,hx,hy⟩

theorem Match.zone {base t : ℕ}
    (h : Match V J T x y) (hx : S.Inside base A T t p x)
    (hy : S.Inside base A T t q y)
    (he : ((A+1+2*J:ℕ):ℤ)*T ≤ E) :
    V.Zone ((q:ℤ)-p) E J x := by
  obtain ⟨d,hd,z,w,hs,h₁,h₂⟩ := h
  refine ⟨d,reading z w,hs,?_,h₁.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))⟩
  have hh := mul_le_mul_of_nonneg_left (by exact_mod_cast hd : (d:ℤ) ≤ T) (Int.natCast_nonneg J)
  have hu : (((A+1)*T:ℕ):ℤ) + 2*(J:ℤ)*T ≤ E := by
    push_cast at he ⊢
    linarith only [he]
  change |((w:ℤ)-z)-((q:ℤ)-p)| ≤ E
  rw [mul_assoc] at hu
  rw [abs_le] at h₁ h₂ ⊢
  unfold Axis.Inside at hx hy
  omega

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P Q : Node α} {wt : α → ℕ} {X Y : Finset α} {B : Tile}
    {tilt : Sweep V T J Z E}

structure PairAt (P Q : Node α) (wt : α → ℕ) (T J : ℕ)
    (V : Erdos1183.Angle.Channel M) (names : ℕ → Finset ℕ) (t : ℕ)
    (X : Finset α) (x : ℕ) : Prop where
  listed : P.projWt wt T t X ∈ names (groupAt (P.subwt wt) T t)
  first : Q.Copy wt X x
  second : ∃ Y ∈ traces Q.carry, P.projWt wt T t Y ∈ names (groupAt (P.subwt wt) T t) ∧
    ∃ y, Q.Copy wt Y y ∧ Match V J T x y

structure Crossing (P Q : Node α) (wt : α → ℕ) (B : Tile) (A : ℕ)
    (tilt : Sweep V T J Z E) : Prop where
  parent : Parent (P.child wt B) Q wt
  size : (P.child wt B).length wt < T
  clean : B.Clean ↥P.active
  whole : B.Whole ↥P.active
  cap : Cap ↥P.active A
  room : ((A+1+2*J:ℕ):ℤ)*T ≤ E

namespace Crossing
variable (h : Crossing P Q wt B A tilt)
include h

theorem tight (hv : X ∈ traces Q.carry) (hx : PairAt P Q wt T J V names B.b X x) :
    (tilt.tests names).tight (groupAt (P.subwt wt) T B.b) (P.projWt wt T B.b X) x := by
  obtain ⟨Y,hy,hp,y,hh,hm⟩ := hx.second
  have ht : 0 < T := V.pos.trans_le tilt.room
  exact ⟨_,hp,hm.zone
    (h.parent.inside h.size ht h.clean h.whole h.cap hv hx.first)
    (h.parent.inside h.size ht h.clean h.whole h.cap hy hh) h.room⟩

theorem point (hv : X ∈ traces Q.carry) (hx : PairAt P Q wt T J V names B.b X x) :
    P.Point wt (tilt.tests names) B.b X x :=
  ⟨hx.listed,(tilt.tests names).near _ _ _ (h.tight hv hx) _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

theorem deep (hv : X ∈ traces Q.carry) (hx : PairAt P Q wt T J V names B.b X x) :
    P.Deep Q wt (tilt.tests names) B.b X :=
  ⟨hx.listed,x,hx.first,h.tight hv hx⟩

end Crossing
end Erdos1183.Tree.Sweep
