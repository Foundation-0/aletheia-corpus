import UniversalDet.SuccessorStages

/-!
# The same positive and negative club tests on both chains

On one side a positive witness remains positive in every later stage.
On the other, first move the witness as a set to a sufficiently late
stage. Then apply the proved quotient and stationary preservation results.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {s : Presentation} {U D G H P R X A : Z}

def Splices (s : Presentation) (D P R : Z) :=
  ∀ a A S t, CutOrder s D P R a A S t → Paste P R A S

namespace Joint
variable (c : Joint s U D P R G H) (i j : Index s D P R)
include c

theorem same (hx : X ∈ D) :
    CountableIn (i.stage G H) X = CountableIn D X :=
  same_countable c.left.union.model (c.ground i) (c.old i) hx

theorem downward (le : i.level ≤ j.level) (sp : i.splices)
    (high : Towers (i.stage G H)) (hx : X ∈ D) (ha : A ∈ i.stage G H)
    (sub : A ⊆ CountableIn D X) (h : OnClub (j.stage G H) X A) :
    OnClub (i.stage G H) X A := by
  have l := Limit.laws c.left.order
  have π := projection c.left.union l i.cut j.cut le
  have paste := paste_project c.left.union l i.cut j.cut le sp
  have full := c.generic j
  have pre := c.generic i
  have eq := (c.prior i le).symm
  have q := tail_generic (c.base j) (c.base i) π full pre eq
  have closed := tail_closed c.model (c.base j) (c.base i) π paste (c.closed j) (c.closed i) pre
  have top := top_tail π full j.cut.top
  rw [← eq] at top
  apply reflect_club (c.lifted i) (c.countable i) high
    (tail_base (c.base j) (c.base i) pre) top closed q (c.ground i hx) ha
    ((c.same i hx) ▸ sub)
  unfold Index.stage
  rw [← quotient_world (c.base j) (c.base i) full pre eq]
  exact h

theorem transfer (sp : j.splices) (high : Towers (j.stage H G))
    (hx : X ∈ D) (ha : A ∈ j.stage H G) (sub : A ⊆ CountableIn D X)
    (h : OnClub (i.stage G H) X A) : OnClub (j.stage H G) X A := by
  obtain ⟨C,club,k⟩ := h
  obtain ⟨l,le,mem⟩ := c.cross i j club.member
  exact c.swap.downward j l le sp high hx ha sub
    ⟨C,same_club c.left.union.model (c.ground i) (c.swap.ground l) (c.old i)
      (c.swap.old l) hx club mem,k⟩

theorem club_iff (sp : Splices s D P R)
    (high : Towers (i.stage G H)) (high' : Towers (j.stage H G))
    (hx : X ∈ D) (ha : A ∈ i.stage G H) (hb : A ∈ j.stage H G)
    (sub : A ⊆ CountableIn D X) : OnClub (i.stage G H) X A ↔ OnClub (j.stage H G) X A :=
  ⟨c.transfer i j (sp _ _ _ _ j.cut) high' hx hb sub,
    c.swap.transfer j i (sp _ _ _ _ i.cut) high hx ha sub⟩

end Joint
end
end UniversalDet.Successor
