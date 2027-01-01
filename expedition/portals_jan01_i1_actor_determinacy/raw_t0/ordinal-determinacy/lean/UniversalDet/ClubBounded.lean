import UniversalDet.ClubProject
import UniversalDet.SuccessorConclusion

/-! The two comparisons needed to recover an inverse image. -/
namespace UniversalDet.ClubGame
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Successor Companion Order Iteration
variable {s : Presentation} {D U G H P R Y S : Z} {δ : Ord} {N : Z → Expanded}
    {L : Language} {f : Probe D Y δ} {α : Ord}

theorem abundant_at (a : Side s U D P R G H Y δ N L)
    (i : Successor.Index s D P R) : Abundant (i.stage G H) := by
  have c := a.joint
  have b := c.base i
  intro r hr
  have top : (max r (max i.A.rank i.S.rank)).toZFSet ∈ extension D G := by
    rcases le_total r (max i.A.rank i.S.rank) with l|l
    · rw [max_eq_right l]
      rcases le_total i.A.rank i.S.rank with h|h
      · rw [max_eq_right h]
        exact b.model.rankOrdinal b.order.order
      rw [max_eq_left h]
      exact b.model.rankOrdinal b.order.conditions
    rw [max_eq_left l]
    exact old_ordinal b hr
  obtain ⟨θ,lt,e⟩ := large_of_common c.left a.common _ top
  obtain ⟨v,d⟩ := a.input _ e
  obtain ⟨l,h⟩ := max_lt_iff.mp lt
  obtain ⟨u,_⟩ := d.small _ _ _ _ b i.cut.top (c.closed i) h (c.generic i)
  exact ⟨θ,l,e.2.1.limit b.model e.1.le,⟨u⟩⟩

theorem agree_stage (a : Side s U D P R G H Y δ N L)
    (b : Side s U D P R H G Y δ N L)
    (hf : f.Visible (extension D G)) (rep : a.base.RepresentsAt f α) :
    ∃ (i : Successor.Index s D P R) (g : Probe D Y δ), g.Visible (extension D H) ∧
      GH false (i.stage H G) f g ∧ GH false (i.stage H G) g f := by
  obtain ⟨i,fi⟩ := b.appears hf
  obtain ⟨γ,ci⟩ := a.constant_across b hf rep i fi
  obtain ⟨k⟩ := (b.view i).some_index
  obtain ⟨g,hg,h⟩ := b.recover i fi k
  have gi : g.Visible (i.val.stage H G) := b.joint.sub i.val hg
  have cg := b.persist i hg h
  have eq (r) := (ci r).trans ((ci k).symm.trans (cg r).symm)
  exact ⟨i.val,g,hg,((b.view i).gh_iff false fi gi).mpr (fun r => (eq r).le),
    ((b.view i).gh_iff false gi fi).mpr (fun r => (eq r).ge)⟩

theorem fixed_of_tests (a : Side s U D P R G H Y δ N L) (hs : S ∈ D) (sub : S ⊆ Y)
    (tests : ∀ f : Probe D Y δ, f.Visible (extension D G) → a.base.Constant f →
      ∃ yes, Tests yes (extension D G) f S) : Successor.Fixed a.base.tower S := by
  have hy := a.base.sub a.base.bound
  have h := a.base.sub hs
  have mem := a.inner.ordinals _ hy a.base.ordinal
  have eq := a.facts.fixed _ ⟨mem,fun _ hx => a.base.ordinal.mem hx⟩
  have incl (k l : a.base.tower.Index) :
      (a.base.tower.images k).map S ⊆ (a.base.tower.images l).map S := by
    let j := a.base.tower.images k
    have code : Expressible (fun _ (v : Fin 2 → Z) => ∀ x ∈ v 0, x ∈ v 1) := by firstOrder
    have hv : InModel (extension D G) ![S,Y] := by intro r; fin_cases r; exact h; exact hy
    intro x hx
    have e : x ∈ j.map Y :=
      (code.transfer j.elem a.base.model.1.trans j.trans _ hv).mp (fun _ z => sub z) _ hx
    have ord := ((maps_ordinal j.elem a.base.model.1.trans j.trans hy a.base.ordinal).mem e).toZFSet_rank_eq
    have old : x.rank.toZFSet ∈ extension D G :=
      old_ordinal a.base.tower.base (a.base.tower.target k
        (by rw [ord]; exact j.trans _ (j.elem.maps hy) e))
    obtain ⟨f,hf,r⟩ := a.cap old (fun u => by rw [eq u k,ord]; exact e)
    obtain ⟨yes,u⟩ := tests f hf ⟨_,r⟩
    have hit := (a.base.tests_iff yes hf h).mp u
    cases yes
    · have neg := hit k
      rw [r k,ord] at neg
      exact (neg hx).elim
    have pos := hit l
    rw [r l,ord] at pos
    exact pos
  exact fun k l => ZFSet.ext fun _ => ⟨fun h => incl k l h,fun h => incl l k h⟩

end
end UniversalDet.ClubGame
