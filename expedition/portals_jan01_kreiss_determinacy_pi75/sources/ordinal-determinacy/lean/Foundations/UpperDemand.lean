import Foundations.LiftComparison

/-! One condition preserves the whole assertion of strict upper
boundedness together with the meaning of the named comparison. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
open GHCode
variable {H : Z} {α : Ord} {f z : Probe M Y δ}

def Dominates (V w Y H U F : Z) :=
  ∃ r ∈ V, r = pair U F ∧ ∀ a ∈ V, ∀ p ∈ V, pair a p ∈ H → Cmp true V w Y p r

def Demand (V G A : Z) (v : Fin 9 → Z) :=
  IsFunc (v 7) (v 1) G ∧ Dominates V (v 0) (v 1) (v 2) (v 6) G ∧
  ∀ a ∈ v 8, CompareAt false (v 3) (v 4) (v 5) (v 6) (v 7) G (v 1) a → a ∈ A

def args (H : Z) (f z : Probe M Y δ) :=
  ![omegaZ,Y,H,f.support,CountableIn M f.support,f.graph,z.support,
    CountableIn M z.support,CountableIn M (f.support ∪ z.support)]

theorem demand_code :
    Expressible (fun W (v : Option (Option (Fin 9)) → Z) =>
      Demand W (v none) (v (some none)) (fun i => v (some (some i)))) := by
  unfold Demand Dominates
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · apply Expressible.bound
    apply Expressible.conj
    · firstOrder
    apply Expressible.univ
    apply Expressible.univ
    apply Expressible.impl
    · firstOrder
    apply cmp_code
  simp only [CompareAt,Restricts,rel,Bool.false_eq_true,↓reduceIte]
  firstOrder

theorem args_in (m : ModelsZF M) (hy : Y ∈ M) (hh : H ∈ M) (hf : f.Visible M)
    (z : Probe M Y δ) : InModel M (args H f z) := by
  intro i
  fin_cases i
  · exact m.omega_mem
  · exact hy
  · exact hh
  · exact f.inside
  · exact countable_in m f.inside
  · exact hf
  · exact z.inside
  · exact countable_in m z.inside
  · exact countable_in m (m.un f.inside z.inside)

theorem demand_true (b : Board M Y δ M) (c : Board M Y δ V)
    (cat : Catalog b α H) (hf : f.Visible M) (r : b.RepresentsAt f α) (hz : z.Visible V)
    (upper : ∀ u : Probe M Y δ, u.Visible M → b.Constant u → GH true M u f → GH true V u z) :
    Demand V z.graph (comparison false f z) (args H f z) := by
  refine ⟨z.fn,⟨_,c.model.1.ordered (c.sub z.inside) hz,rfl,?_⟩,fun _ h a => mem_sep.mpr ⟨h,a⟩⟩
  intro a _ p _ hit
  obtain ⟨β,lt,rfl,u,hu,rfl,e⟩ := (cat a p).mp hit
  apply (cmp_raise (f := u) b.ground c.model.1 c.sub c.old (c.sub hu) hz).mpr
  apply upper u hu ⟨_,e⟩
  apply (b.gh_iff true hu hf).mpr
  intro k
  change b.score u k < b.score f k
  rwa [e k,r k]

theorem Lift.value_ge {s : OrdinaryTower M δ} {k : s.Index} {l : Image V} (d : Lift s k l)
    (b : Board M Y δ M) (eq : s = b.tower) (hd : δ.toZFSet ∈ M) (reps : RepresentsAll b.tower)
    (ha : α.toZFSet ∈ M) (cat : Catalog b α H) (hf : f.Visible M) (r : b.RepresentsAt f α)
    (hz : z.Visible V) (dom : Dominates V omegaZ Y H z.support z.graph)
    {β : Ord} (e : pair (imageSupport l.map z.support) β.toZFSet ∈ l.map z.graph) : α ≤ β := by
  subst s
  by_contra! lt
  obtain ⟨_,_,rfl,w⟩ := dom
  have ub : ∀ i, β.toZFSet ∈ (b.tower.images i).map Y := by
    intro i
    let j := b.tower.images i
    have o := maps_ordinal j.elem b.ground.trans j.trans b.bound b.ordinal
    have a := b.score_lt hf i
    rw [r i] at a
    exact o.isTransitive _ a (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  obtain ⟨u,hu,c,mem⟩ := cat.covers b hd reps ha lt ub
  have h := w _ (d.sub (b.ground.trans _ ha (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)))
    _ (d.sub (b.ground.ordered u.inside hu)) mem
  exact (lt_irrefl _) (d.less b.bound hu hz h ((b.rep_iff hu).mp c) e)

end
end UniversalDet.Foundations.Persist
