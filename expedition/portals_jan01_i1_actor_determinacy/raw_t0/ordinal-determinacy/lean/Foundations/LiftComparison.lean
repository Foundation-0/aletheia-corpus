import Foundations.ProbeLift

/-! A first-order strict comparison in the extension implies strict
comparison of the values at every lifted seed. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
open GHCode
variable {s : OrdinaryTower M δ} {k : s.Index} {l : Image V} {f g : Probe M Y δ}

theorem cmp_raise (m : ModelsZF M) (v : ModelsZF V) (sub : M ⊆ V) (old : OldPlays M V)
    (hf : f.Visible V) (hg : g.Visible V) :
    Cmp true V omegaZ Y (label f) (label g) ↔ GH true V f g := by
  let a := raiseProbe m sub old f
  let b := raiseProbe m sub old g
  have eq : comparison true a b = comparison true f g := by
    change (CountableIn V (f.support ∪ g.support)).sep
      (CompareAt true f.support (CountableIn V f.support) f.graph
        g.support (CountableIn V g.support) g.graph Y) = _
    rw [same_countable m sub old (m.un f.inside g.inside),same_countable m sub old f.inside,
      same_countable m sub old g.inside]
    rfl
  have step := cmp_iff true (f := a) (g := b) v hf hg
  unfold GH at step
  rw [eq] at step
  exact step

theorem Lift.less (d : Lift s k l) (hy : Y ∈ M) (hf : f.Visible M) (hg : g.Visible V)
    (h : Cmp true V omegaZ Y (label f) (label g))
    {α β : Ord} (rf : Represents s f.support f.graph α.toZFSet)
    (rg : pair (imageSupport l.map g.support) β.toZFSet ∈ l.map g.graph) : α < β := by
  have m := s.base.model
  obtain ⟨C,c,inc⟩ := (cmp_raise (f := f) m d.model d.sub d.old (d.sub hf) hg).mp h
  have hm := m.un f.inside g.inside
  have seed := d.club hm ((rank_union _ _).trans_lt (max_lt f.small g.small)) c
  have code : Expressible (fun _ (v : Fin 8 → Z) =>
      ∀ a ∈ v 7, CompareAt true (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) a) := by
    simp only [CompareAt,Restricts,rel,↓reduceIte]
    firstOrder
  have hv : InModel V ![f.support,CountableIn M f.support,f.graph,g.support,
      CountableIn M g.support,g.graph,Y,C] := by
    intro i; fin_cases i
    · exact d.sub f.inside
    · exact d.sub (countable_in m f.inside)
    · exact d.sub hf
    · exact d.sub g.inside
    · exact d.sub (countable_in m g.inside)
    · exact hg
    · exact d.sub hy
    · exact c.member
  obtain ⟨x,_,y,_,lx,ry,u,_,v,_,fu,gv,lt⟩ :=
    (code.transfer l.elem d.model.trans l.trans _ hv).mp (fun _ a => (mem_sep.mp (inc a)).2) _ seed
  have left := restrict_seed d.model l (d.sub f.inside) (d.sub hm) (fun _ t => mem_union.mpr (.inl t))
  have right := restrict_seed d.model l (d.sub g.inside) (d.sub hm) (fun _ t => mem_union.mpr (.inr t))
  obtain rfl := left.unique lx
  obtain rfl := right.unique ry
  have ef := (d.fn f.inside hy (d.sub hf) f.fn).2 _ (d.domain f.inside f.small)
  have eg := (d.fn g.inside hy hg g.fn).2 _ (d.domain g.inside g.small)
  obtain rfl := ef.unique (d.entry hf rf) fu
  obtain rfl := eg.unique rg gv
  exact Ordinal.toZFSet_mem_toZFSet_iff.mp lt

end
end UniversalDet.Foundations.Persist
