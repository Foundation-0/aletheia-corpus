import Erdos1183.TimeMotion
import Erdos1183.TimeReveal
import Erdos1183.CleanPlot

/-! Physical coordinates and legal padded rows. The shift of the
fast phase need not be the integer shift of the mixed-base word. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section


structure World where
  H : ℕ
  kit : Kit H
  B : ℕ
  top : ℕ
  shift : ℤ
  fast : ℕ
  large : 100 ≤ B
  ready : ∀ i > B, kit.Prepared i
  ahead : ∀ i > B, sign B i ≤ epoch B i
  inside : ∀ J > B, ∀ i < assign J, border i ≤ slab J
  future : ∀ J > B, ∀ i < nextEpoch J, ∀ j ≥ assign J, i+2 ≤ back j

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}

def phase (P : World) : Phase :=
  ⟨P.kit.book,P.top,P.shift,P.fast,epoch P.B,epoch_mono _⟩

abbrev book (P : World) := P.kit.book
abbrev atPos (P : World) := P.phase.place

structure Ray where
  i : ℕ
  x : ℕ
  d : ℕ
  n : ℕ
deriving DecidableEq

namespace Ray
variable (r : Ray)

def point (j : ℕ) := r.x+j*r.d
def place (P : World) (j : ℕ) := P.atPos (r.point j)
def address (P : World) := (P.fast+r.x,r.d)
def tier (P : World) := P.book.tier r.i r.d
def size (P : World) := cap P.book r.i (r.tier P) ((channels (group r.i)).index r.d)

theorem at_eq (P : World) (j : ℕ) :
    r.place P j = Layout.posAt (P.atPos r.x) r.d j := by
  simp [place,point,atPos,Phase.place,Layout.posAt,add_assoc]

theorem initial (P : World) : r.place P 0 = P.atPos r.x := by simp [place,point]

structure Fits (P : World) (S : Finset ℕ) : Prop where
  active : P.B < r.i
  top : border r.i ≤ P.top
  band : P.book.Band r.i r.d
  positive : 0 < r.n
  bound : r.n ≤ pad r.i
  legal : ∀ j ≤ pad r.i, r.point j ∈ S
  localize : ∀ j ≤ pad r.i,
    P.book.Q (border r.i) (r.place P j) = P.book.Q (border r.i) (P.atPos r.x)

structure Full (P : World) (S : Finset ℕ) : Prop extends r.Fits P S where
  exactLen : r.n = r.size P

end Ray

theorem sufficient {H : ℕ} (v : Kit H) : ∀ᶠ B in atTop,
    ∀ top : ℕ, ∀ shift : ℤ, ∀ fast : ℕ, ∃ P : World, P.B = B ∧ P.top = top ∧
      P.shift = shift ∧ P.fast = fast ∧ P.book = v.book := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (v.prepared.and (within_slab.and late_signs))
  filter_upwards [eventually_ge_atTop k,signed_before,eventually_ge_atTop 100] with B h hs hb
  intro top shift fast
  exact ⟨⟨H,v,B,top,shift,fast,hb,fun _ hi => (hk _ (h.trans hi.le)).1,hs,
    fun _ hi => (hk _ (h.trans hi.le)).2.1,fun _ hi => (hk _ (h.trans hi.le)).2.2⟩,
    rfl,rfl,rfl,rfl,rfl⟩
end World
end
end Erdos1183
