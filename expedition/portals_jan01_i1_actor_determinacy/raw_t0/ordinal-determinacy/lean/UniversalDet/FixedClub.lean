import UniversalDet.FixedResponsive
import UniversalDet.CompanionClub

/-!
# One ground subset agrees on a club

The club criterion is applied to a first-order test with the decision
table as a parameter in M. Only its intersection with a countable trace
needs to be in D.
-/
namespace UniversalDet.Fixed
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration
variable {M D P R q t U V A B C E F L w z a X Y : Z}

variable {n k : Z}

theorem Control.club (c : Control D M P R t q U V X A n k) (high : Towers M)
    (hu : U ∈ D) (hv : V = CountableIn D U) (h : Wide P U V X) :
    ∃ T ∈ D, T ⊆ CountableIn D X ∧ ∃ C, ClosedUnbounded M X C ∧
      ∀ z ∈ C, z ∈ T ↔ z ∈ A := by
  let E := Rows M P R t V k
  let L := CountableIn M X
  let B := L.sep (Responsive P R q U V ∅ E)
  have m := c.model
  have s := c.sub
  have hx := s c.letters
  have hl := countable_in m hx
  let v := ![P,R,q,U,V,(∅ : Z),E]
  have mem : InModel M v := by
    intro i; fin_cases i
    · exact c.up.order.conditions
    · exact c.up.order.order
    · exact c.up.point c.condition
    · exact s hu
    · exact s c.small
    · exact m.empty
    · exact c.table
  have hb : B ∈ M := (responsive_code (some (0 : Fin 7)) (some 1) (some 2)
    (some 3) (some 4) (some 5) (some 6) none).sep m hl v mem
  obtain ⟨δ,lt,⟨u⟩⟩ := high _ (m.rankOrdinal hx)
  have seed (i : u.Index) : imageSupport (u.images i).map X ∈ (u.images i).map B := by
    let j := u.images i
    have test : ∀ a ∈ L, Responsive P R q U V ∅ E a → a ∈ B :=
      fun _ ha r => mem_sep.mpr ⟨ha,r⟩
    have code : Expressible (fun _ (x : Fin 9 → Z) =>
        ∀ a ∈ x 7, Responsive (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) a → a ∈ x 8) := by
      apply Expressible.boundedAll
      apply Expressible.impl
      · apply responsive_code
      firstOrder
    let w := ![P,R,q,U,V,(∅ : Z),E,L,B]
    have mw : InModel M w := by
      intro n; fin_cases n
      · exact mem 0
      · exact mem 1
      · exact mem 2
      · exact mem 3
      · exact mem 4
      · exact mem 5
      · exact mem 6
      · exact hl
      · exact hb
    have eq : V = CountableIn M U :=
      hv.trans (same_countable c.base.model s c.old hu).symm
    exact (code.transfer j.elem m.trans j.trans w mw).mp test _ (u.domain X hx lt i)
      (responsive_seed m j c.up c.condition (s hu) (s c.small) hx c.table h eq c.full)
  obtain ⟨C,hc,inc⟩ := u.criterion _ hx lt _ hb sep_subset seed
  refine ⟨_,c.tests,sep_subset,C,hc,?_⟩
  intro z hz
  obtain ⟨small,r⟩ := mem_sep.mp (inc hz)
  have zc : z ∈ CountableIn D X := (same_countable c.base.model s c.old c.letters) ▸ small
  exact c.agreement_at zc r.1 r.2.1 r.requests

theorem wide_exists (m : ModelsZF D) (hp : P ∈ D) (hu : U ∈ D) (hv : V ∈ D) :
    ∃ X ∈ D, Wide P U V X := by
  refine ⟨_,m.un (m.un hp hu) (m.un hv (m.product hp hv)),?_,?_,?_,?_⟩
  · exact fun _ h => mem_union.mpr (.inl (mem_union.mpr (.inl h)))
  · exact fun _ h => mem_union.mpr (.inl (mem_union.mpr (.inr h)))
  · exact fun _ h => mem_union.mpr (.inr (mem_union.mpr (.inl h)))
  exact fun _ h => mem_union.mpr (.inr (mem_union.mpr (.inr h)))

end
end UniversalDet.Fixed
