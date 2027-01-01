import Foundations.UpperDemand

/-! Every master witnesses membership in the comparison set named
by the condition chosen in the original extension. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
open GHCode
variable {H G : Z} {α : Ord} {f z : Probe M Y δ}

theorem Lift.satisfy (b : Board M Y δ M) {k : b.tower.Index} {l : Image V}
    (d : Lift b.tower k l) (hd : δ.toZFSet ∈ M) (reps : RepresentsAll b.tower)
    (ha : α.toZFSet ∈ M) (cat : Catalog b α H) (hf : f.Visible M) (r : b.RepresentsAt f α)
    (hg : G ∈ V) (hA : A ∈ V) (w : Demand V G A (args H f z)) :
    imageSupport l.map (f.support ∪ z.support) ∈ l.map A := by
  let u : Probe M Y δ := ⟨_,G,z.inside,z.small,w.1⟩
  have vis : u.Visible V := hg
  obtain ⟨β,beta,e⟩ := d.evaluate z.inside z.small b.bound b.ordinal hg u.fn
  have le := d.value_ge b rfl hd reps ha cat hf r vis w.2.1 e
  have m := b.ground
  let U := f.support ∪ z.support
  have hu := m.un f.inside z.inside
  have code : Expressible (fun _ (v : Fin 9 → Z) =>
      ∀ a ∈ v 7, CompareAt false (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) a → a ∈ v 8) := by
    simp only [CompareAt,Restricts,rel,Bool.false_eq_true,↓reduceIte]
    firstOrder
  have hv : InModel V ![f.support,CountableIn M f.support,f.graph,z.support,
      CountableIn M z.support,G,Y,CountableIn M U,A] := by
    intro i; fin_cases i
    · exact d.sub f.inside
    · exact d.sub (countable_in m f.inside)
    · exact d.sub hf
    · exact d.sub z.inside
    · exact d.sub (countable_in m z.inside)
    · exact hg
    · exact d.sub b.bound
    · exact d.sub (countable_in m hu)
    · exact hA
  have a := d.entry hf ((b.rep_iff hf).mp r)
  have mem := (pair_mem_prod.mp ((d.fn f.inside b.bound (d.sub hf) f.fn).1 a)).2
  apply (code.transfer l.elem d.model.trans l.trans _ hv).mp w.2.2 _
    (d.domain hu ((rank_union _ _).trans_lt (max_lt f.small z.small)))
  exact ⟨_,d.domain f.inside f.small,_,d.domain z.inside z.small,
    restrict_seed d.model l (d.sub f.inside) (d.sub hu) (fun _ h => mem_union.mpr (.inl h)),
    restrict_seed d.model l (d.sub z.inside) (d.sub hu) (fun _ h => mem_union.mpr (.inr h)),
    _,mem,_,beta,a,e,(rel_ord false _ _).mpr le⟩

theorem all_comparisons (b : Board M Y δ M) (hd : δ.toZFSet ∈ M) (reps : RepresentsAll b.tower)
    (ha : α.toZFSet ∈ M) (cat : Catalog b α H) (hf : f.Visible M) (r : b.RepresentsAt f α)
    (a : Base M P R) (cl : Total M P R) (hp : p ∈ P)
    (hg : G ∈ M) (hA : A ∈ M) (w : ∀ g, Generic M P R g → p ∈ g →
      Demand (extension M g) (val g G) (val g A) (args H f z)) :
    AllMasters P R p (f.support ∪ z.support) A b.tower := by
  intro k j q mq l h gen qh
  let g := pull P R j q
  have gg := ground_generic a (target_model b.model j).1 mq
  have ww := w g gg (mem_sep.mpr ⟨hp,l⟩)
  obtain ⟨u,d,_,ev⟩ := master_image b.model a cl b.limit b.tower k mq gen qh
  have point := d.satisfy b hd reps ha cat hf r
    ((eval_extension M g _).mpr ⟨_,hg,rfl⟩) ((eval_extension M g _).mpr ⟨_,hA,rfl⟩) ww
  rw [same_seed b.ground d.fix (b.ground.un f.inside z.inside),ev _ hA] at point
  exact point

end
end UniversalDet.Foundations.Persist
