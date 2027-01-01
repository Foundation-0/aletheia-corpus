import Erdos1183.TreeMenus
import Erdos1183.TreeRetained
import Erdos1183.TreeRepeat
import Erdos1183.TreePanel

/-! A connection on a short descendant puts the entire first source
inside the rounded common panel. The segment names and extra shifts
depend only on the crossing parent. -/

namespace Erdos1183.Tree.Remote
open Finset Segment Erdos1183.Angle Terminal Terminal.Giant Incoming Slot
open scoped Classical BigOperators
noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P R : Node α} {wt : α → ℕ} {M : ℤ} {V : Channel M}
    {H A Q h b u k Y G d z : ℕ} {D : Finset ℕ} {I : Finset ↥R.carry}
    {T : ℕ} {U : Tile} {X Z : Finset α} {Z' : Finset ↥R.carry}

theorem anchor_known (B : Bridge P R wt U T A) (hw : ∀ x, 0 < wt x)
    (hg : (R.shifts wt).card ≤ G) (hb : 0 < b)
    (hz : Licensed (R.carrywt wt) d Q h (2*b) u Z') (hd : T ≤ d) :
    d ∈ P.knownAt wt T A G (groupAt (P.subwt wt) T U.b) := by
  rw [(B.enabled hw hg).names.2]
  obtain ⟨_,J,_,W,hp,hW⟩ := hz
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < W.card by omega)
  have he : wt x.val = d := hp.equal x hx
  exact mem_image.mpr ⟨x.val,B.retained x.property (he.symm ▸ hd),he⟩

def course (P : Node α) (wt : α → ℕ) (Q G : ℕ) (f : Focus V Y H (A+1)) :=
  f.table Q (P.binsAt wt (Threshold.cutoff V) A G)
    (P.knownAt wt (Threshold.cutoff V) A G)

def marked (P : Node α) (wt : α → ℕ) (Q G : ℕ) (f : Focus V Y H (A+1)) :=
  (course P wt Q G f).tests.core (axis (P.subwt wt) (Threshold.cutoff V)) P.base (A+1)

theorem fixed_for {X Y' : Finset α} {x y : ℕ}
    (B : Bridge P R wt U (Threshold.cutoff V) A)
    (hi : X ∈ traces R.carry) (hj : Y' ∈ traces R.carry)
    (hx : R.Copy wt X x) (hy : R.Copy wt Y' y) (ha : Alias V (reading x y)) :
    fixes V (A+1) (P.label wt (Threshold.cutoff V) U.b X)
      (P.label wt (Threshold.cutoff V) U.b Y') (motion V (reading x y)) := by
  have h₁ := B.inside hi hx
  have h₂ := B.inside hj hy
  refine ⟨_,ha,?_,rfl⟩
  unfold Axis.Inside at h₁ h₂
  have he : error V (A+1) = (((A+1+1)*Threshold.cutoff V : ℕ):ℤ) := by
    unfold error
    push_cast
    rfl
  rw [he]
  change |((y:ℤ)-x)-_| ≤ _
  rw [abs_le]
  omega

namespace Connection
variable (s : Connection R wt Q h b u k V Y)
    (B : Bridge P R wt U (Threshold.cutoff V) A)
    (f : Focus V Y H (A+1))

include B in
theorem fixed :
    fixes V (A+1) (P.label wt (Threshold.cutoff V) U.b (extend s.first.I))
      (P.label wt (Threshold.cutoff V) U.b (extend s.second.I))
      (motion V (reading s.x s.y)) := by
  exact fixed_for B s.first.trace s.second.trace (s.first.copy s.level)
    (s.second.copy s.level) s.slow.toAlias



include B in
theorem marked_all (hw : ∀ x, 0 < wt x)
    (hg : (R.shifts wt).card ≤ G) (hb : 0 < b)
    (hr : Room R k Q h H (A+1))
    (hi : I ∈ source (R.carrywt wt) s.d Q h s.first.Z)
    (hz : R.Copy wt (extend I) z) : z ∈ marked P wt Q G f := by
  let j := groupAt (P.subwt wt) (Threshold.cutoff V) U.b
  let C := course P wt Q G f
  have hl (J : Finset α) (hj : J ∈ traces R.carry) :
      P.label wt (Threshold.cutoff V) U.b J ∈ C.names j := by
    change _ ∈ P.binsAt wt (Threshold.cutoff V) A G j
    rw [(B.enabled hw hg).names.1]
    exact B.listed hj
  have hd : Threshold.cutoff V ≤ s.d →
      s.d ∈ P.knownAt wt (Threshold.cutoff V) A G j :=
    anchor_known B hw hg hb s.first.licensed
  obtain ⟨a,ha,hz'⟩ := s.all f hr hd hi hz
  have ht := C.tight (hl _ s.first.trace) (hl _ s.second.trace) (s.fixed B) ha hz'
  have hj := extend_ideal (mem_source.mp hi).1
  exact Tests.mem_core (U.ordered.trans B.whole) (hl _ hj) (B.inside hj hz) (ht _)

end Connection
end
end Erdos1183.Tree.Remote


