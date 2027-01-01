import UniversalDet.IterationNoLists

/-! The separative modification used for the quotient. All relations are
sets in the current model. The same literal filter meets dense open sets
for the modified relation, with no change to name valuation. -/
namespace UniversalDet.Iteration
open ZFSet Forcing Search.Code
noncomputable section
variable {M P R G p q r : Z}

def BelowStar (P R p q : Z) : Prop :=
  ∀ r ∈ P, relates R r p → ∃ s ∈ P, relates R s r ∧ relates R s q

def sepOrder (P R : Z) :=
  filterPairs (prod P P) (BelowStar P R)

theorem sepOrder_iff : relates (sepOrder P R) p q ↔
    (p ∈ P ∧ q ∈ P) ∧ BelowStar P R p q := by
  rw [relates,sepOrder,pair_filterPairs,pair_mem_prod]

theorem sepOrder_mem (b : Base M P R) : sepOrder P R ∈ M := by
  let v := ![P,R]
  have hv : InModel M v := by intro j; fin_cases j; exact b.order.conditions; exact b.order.order
  let k := fun j : Fin 2 => some (some (some j))
  have h : Expressible (fun _ (w : Option (Option (Option (Fin 2))) → Z) =>
      BelowStar (w (k 0)) (w (k 1)) (w (some none)) (w none)) := by
    unfold BelowStar relates
    firstOrder
  obtain ⟨φ,hφ⟩ := h
  have bound := b.model.product b.order.conditions b.order.conditions
  apply b.model.filter bound _ v hv φ
  intro x hx y hy z hz
  apply hφ M b.model.trans _ (bindVar y (bindVar x (bindVar z v)))
  rintro (_|_|_|i)
  · exact hy
  · exact hx
  · exact b.model.trans _ bound hz
  · exact hv i

theorem relates_star (b : Base M P R) (l : relates R p q) : relates (sepOrder P R) p q :=
  sepOrder_iff.mpr ⟨⟨b.left l,b.right l⟩,fun r hr k => ⟨r,hr,b.reflexive hr,b.chain k l⟩⟩

theorem sepOrder_base (b : Base M P R) : Base M P (sepOrder P R) := by
  refine ⟨b.model,b.order.conditions,sepOrder_mem b,?_,?_,?_⟩
  · unfold sepOrder filterPairs
    exact sep_subset
  · exact fun _ h => relates_star b (b.reflexive h)
  · intro x y z h k
    obtain ⟨⟨hx,_⟩,l⟩ := sepOrder_iff.mp h
    obtain ⟨⟨_,hz⟩,j⟩ := sepOrder_iff.mp k
    refine sepOrder_iff.mpr ⟨⟨hx,hz⟩,?_⟩
    intro t ht u
    obtain ⟨s,hs,v,w⟩ := l t ht u
    obtain ⟨a,ha,c,d⟩ := j s hs w
    exact ⟨a,ha,b.chain c v,d⟩

theorem sepOrder_upward (b : Base M P R) (gen : Generic M P R G) (hp : p ∈ G)
    (l : relates (sepOrder P R) p q) : q ∈ G := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      relates (v (some 0)) (v none) (v (some 1))) := by unfold relates; firstOrder
  have hv : InModel M ![R,q] := by
    intro j
    fin_cases j
    · exact b.order.order
    · exact b.point (sepOrder_iff.mp l).1.2
  obtain ⟨s,hs,k⟩ := b.below gen (e.sep b.model b.order.conditions _ hv) hp (by
    intro r hr u
    obtain ⟨t,ht,v,w⟩ := (sepOrder_iff.mp l).2 r hr u
    exact ⟨t,mem_sep.mpr ⟨ht,w⟩,v⟩)
  exact gen.upward s hs q (sepOrder_iff.mp l).1.2 (mem_sep.mp k).2

theorem sepOrder_generic (b : Base M P R) (gen : Generic M P R G) :
    Generic M P (sepOrder P R) G := by
  refine ⟨gen.nonempty,gen.cond,fun _ hp _ _ l => sepOrder_upward b gen hp l,?_,?_⟩
  · intro x hx y hy
    obtain ⟨z,hz,h,k⟩ := gen.directed _ hx _ hy
    exact ⟨z,hz,relates_star b h,relates_star b k⟩
  · intro D hd d
    apply b.meet gen hd
    intro p hp
    obtain ⟨q,hq,l⟩ := d.2.1 p (gen.cond _ hp)
    have q' := d.1 q hq
    obtain ⟨t,ht,h,k⟩ := (sepOrder_iff.mp l).2 q q' (b.reflexive q')
    exact ⟨t,d.2.2 q hq t ht (relates_star b h),k⟩

end
end UniversalDet.Iteration
