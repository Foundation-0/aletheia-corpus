import Erdos1183.TerminalTariffTrip
import Erdos1183.TerminalPoolCost
import Erdos1183.TerminalAnchorField

/-! One remote-box size bound supplies both the contact pool and
the centre menu in the active and carried tests. -/

namespace Erdos1183.Terminal.Run
open Finset Growth Growth.Time Growth.Design Word Word.Layout Neighbourhood
open scoped Classical
noncomputable section

variable {Ω γ : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω}
variable {X : Ω → Finset ℕ} {W : ℤ → γ} {U : Layout} {v : RunRow} {A : Finset ℕ}
variable {m l r k c b N M q t g J L : ℕ}

def boxPeriod (k : ℕ) := Nat.factorial (k*k*k)

def boxCenters (U : Layout) (r k c M : ℕ) (v : RunRow) (S : Finset ℕ) :=
  let D := U.remoteBox (back r) c v.step v.gaps
  centerStarts D S M v (boxPeriod k) (pairRadius (D.errorSize k))

structure BoxBounds (U : Layout) (m l r k c b N : ℕ) : Prop where
  early : l ≤ r
  back_le : Time.back r ≤ c
  high : c ≤ m
  width : N ≤ U.D c
  fine : U.RemoteSize (Time.back l) c b
  coarse : U.RemoteSize (Time.back r) c b
  positive : 0 < k
  size : Bits k b
  period : Bits (boxPeriod k) b

namespace BoxBounds
variable (h : BoxBounds U m l r k c b N)
include h

theorem contacts (hm : M ≤ N) {D : Finset ℤ}
    (hD : Bits D.card (poolCost b c)) (j : ℕ) :
    Bits (Run.contacts (U.plus m (back l) l) D M j).card (trialCost b c) := by
  have hh := contact_bits h.fine ((back_mono h.early).trans h.back_le)
    h.high (hm.trans h.width) hD l j
  exact hh.mono (by unfold trialCost;omega)

theorem options (hv : Bits v.gaps b) (M : ℕ) :
    let D := U.remoteBox (back r) c v.step v.gaps
    let I := choices D M (boxPeriod k) (pairRadius (D.errorSize k))
    Bits I.card (trialCost b c) ∧ Bits (tripOffsets v I).card (poolCost b c) := by
  let D := U.remoteBox (back r) c v.step v.gaps
  let I := choices D M (boxPeriod k) (pairRadius (D.errorSize k))
  have hh : Bits I.card (choiceCost b c) :=
    (h.coarse.menu hv h.size h.period v.step).sub (choices_count D M _ (show 0 < boxPeriod k from Nat.factorial_pos _))
  exact ⟨hh.mono (by unfold trialCost;omega),pool_bits hv hh⟩

theorem square (hs : Samples μ E X A (U.plus m (back l) l) W J L) (hm : M ≤ N)
    (hL : k*k*g ≤ L) (ht : Bits (M+1) t) (hp : t*(2*k+1)+q+1 ≤ k*k*g)
    (ha : ∀ ω ∈ E, X ω ⊆ A)
    (hg : ∀ ω ∈ E, ∀ j ∈ success (X ω) M [v],
      g ≤ keyCount (U.plus m (back l) l) (v.sites j)) :
    Costs μ E q 1 (fun ω => ∃ D : ShortFibre U (X ω) M m (back r) r k v,
      D.centers = boxCenters U r k c M v (X ω)) := by
  have he (x y : ℤ) (hx : U.plus m (back l) l x = U.plus m (back l) l y) :
      U.plus m (back r) r x = U.plus m (back r) r y :=
    Layout.key_eq.mpr ((Layout.key_eq.mp hx).mono (back_mono h.early) h.early le_rfl)
  refine (hs.square h.positive hL ht hp he ha hg).imply ?_
  intro ω _ hh
  exact ⟨⟨c,boxPeriod k,h.back_le,h.high,hm.trans h.width,h.positive,
    fun _ ht hu => Nat.dvd_factorial ht hu,hh⟩,rfl⟩

end BoxBounds
end
end Erdos1183.Terminal.Run
