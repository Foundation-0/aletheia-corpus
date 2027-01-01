import UniversalDet.IterationDense

/-! Add an arbitrary auxiliary label to each condition, comparing
only the first components. This lets a run of decreasing decisions
carry a different subname at every position. -/
namespace UniversalDet.Iteration
open ZFSet Forcing Search.Code
noncomputable section
variable {M P R A G F I p q x y : Z} {τ : Ord}

def tagged (P R A : Z) := filterPairs (prod (prod P A) (prod P A)) fun a b =>
  ∃ p ∈ P, ∃ x ∈ A, ∃ q ∈ P, ∃ y ∈ A, a = pair p x ∧ b = pair q y ∧ relates R p q

theorem tagged_iff (hp : p ∈ P) (hx : x ∈ A) (hq : q ∈ P) (hy : y ∈ A) :
    relates (tagged P R A) (pair p x) (pair q y) ↔ relates R p q := by
  rw [relates,tagged,pair_filterPairs]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,e,f,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp f
    exact h
  · exact fun h => ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hp,hx⟩,pair_mem_prod.mpr ⟨hq,hy⟩⟩,
      p,hp,x,hx,q,hq,y,hy,rfl,rfl,h⟩

theorem tagged_mem (b : Base M P R) (ha : A ∈ M) : tagged P R A ∈ M := by
  let v := ![P,R,A]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact b.order.conditions
    · exact b.order.order
    · exact ha
  let k := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun _ (u : Option (Option (Option (Fin 3))) → Z) =>
      ∃ p ∈ u (k 0), ∃ x ∈ u (k 2), ∃ q ∈ u (k 0), ∃ y ∈ u (k 2),
        u (some none) = pair p x ∧ u none = pair q y ∧ relates (u (k 1)) p q) := by
    unfold relates
    firstOrder
  obtain ⟨φ,hφ⟩ := e
  have prod := b.model.product b.order.conditions ha
  have bound := b.model.product prod prod
  apply b.model.filter bound _ v hv φ
  intro l hl r hr z hz
  apply hφ M b.model.trans _ (bindVar r (bindVar l (bindVar z v)))
  rintro (_|_|_|i)
  · exact hr
  · exact hl
  · exact b.model.trans _ bound hz
  · exact hv i

theorem tagged_base (b : Base M P R) (ha : A ∈ M) : Base M (prod P A) (tagged P R A) := by
  have sub : tagged P R A ⊆ prod (prod P A) (prod P A) := by
    unfold tagged filterPairs
    exact sep_subset
  refine ⟨b.model,b.model.product b.order.conditions ha,tagged_mem b ha,sub,?_,?_⟩
  · intro t ht
    obtain ⟨p,hp,x,hx,rfl⟩ := mem_prod.mp ht
    exact (tagged_iff hp hx hp hx).mpr (b.reflexive hp)
  · intro l r t h k
    obtain ⟨hl,hr⟩ := pair_mem_prod.mp (sub h)
    have ht := (pair_mem_prod.mp (sub k)).2
    obtain ⟨p,hp,x,hx,rfl⟩ := mem_prod.mp hl
    obtain ⟨q,hq,y,hy,rfl⟩ := mem_prod.mp hr
    obtain ⟨s,hs,z,hz,rfl⟩ := mem_prod.mp ht
    exact (tagged_iff hp hx hs hz).mpr (b.chain ((tagged_iff hp hx hq hy).mp h)
      ((tagged_iff hq hy hs hz).mp k))

theorem tagged_generic (b : Base M P R) (ha : A ∈ M) (ne : A.Nonempty)
    (gen : Generic M P R G) : Generic M (prod P A) (tagged P R A) (prod G A) := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨p,hp⟩ := gen.nonempty
  constructor
  · exact ⟨_,pair_mem_prod.mpr ⟨hp,hx⟩⟩
  · intro t ht
    obtain ⟨r,hr,y,hy,rfl⟩ := mem_prod.mp ht
    exact pair_mem_prod.mpr ⟨gen.cond _ hr,hy⟩
  · intro s hs t ht l
    obtain ⟨r,hr,y,hy,rfl⟩ := mem_prod.mp hs
    obtain ⟨q,hq,z,hz,rfl⟩ := mem_prod.mp ht
    exact pair_mem_prod.mpr ⟨gen.upward r hr q hq ((tagged_iff (gen.cond _ hr) hy hq hz).mp l),hz⟩
  · intro s hs t ht
    obtain ⟨r,hr,y,hy,rfl⟩ := mem_prod.mp hs
    obtain ⟨q,hq,z,hz,rfl⟩ := mem_prod.mp ht
    obtain ⟨u,hu,l,k⟩ := gen.directed r hr q hq
    exact ⟨_,pair_mem_prod.mpr ⟨hu,hx⟩,
      (tagged_iff (gen.cond _ hu) hx (gen.cond _ hr) hy).mpr l,
      (tagged_iff (gen.cond _ hu) hx (gen.cond _ hq) hz).mpr k⟩
  · intro D hd d
    have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ y ∈ v (some 0), pair (v none) y ∈ v (some 1)) := by firstOrder
    have h := e.sep b.model b.order.conditions ![A,D] (by intro i; fin_cases i; exact ha; exact hd)
    obtain ⟨r,hr,k⟩ := b.meet gen h (by
      intro q hq
      obtain ⟨t,ht,l⟩ := d.2.1 _ (pair_mem_prod.mpr ⟨gen.cond _ hq,hx⟩)
      obtain ⟨s,hs,y,hy,rfl⟩ := mem_prod.mp (d.1 _ ht)
      exact ⟨s,mem_sep.mpr ⟨hs,y,hy,ht⟩,(tagged_iff hs hy (gen.cond _ hq) hx).mp l⟩)
    obtain ⟨y,hy,hry⟩ := (mem_sep.mp k).2
    exact ⟨_,pair_mem_prod.mpr ⟨hr,hy⟩,hry⟩

theorem tagged_closed (b : Base M P R) (hτ : τ.toZFSet ∈ M)
    (ha : A ∈ M) (ne : A.Nonempty) (closed : OrdinalClosed M P R τ) :
    OrdinalClosed M (prod P A) (tagged P R A) τ := by
  intro α le f hf func desc
  have hi : α.toZFSet ∈ M := by
    rcases le.eq_or_lt with rfl|lt
    · exact hτ
    · exact b.model.trans _ hτ (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  let F := compose α.toZFSet (prod P A) P f (firstGraph P A)
  have hm := b.model.compose_mem hi (b.model.product b.order.conditions ha)
    b.order.conditions hf (b.model.firstGraph_mem b.order.conditions ha)
  have read : ∀ i p, pair i p ∈ F → ∃ x ∈ A, pair i (pair p x) ∈ f := by
    intro i p h
    obtain ⟨_,_,z,_,k,l⟩ := pair_mem_compose.mp h
    obtain ⟨x,hx,rfl⟩ := (pair_mem_sep.mp l).2.2
    exact ⟨x,hx,k⟩
  have down : Descends α.toZFSet P R F := by
    intro i hil j hj p hp q hq l k
    obtain ⟨x,hx,e⟩ := read i p l
    obtain ⟨y,hy,a⟩ := read j q k
    exact (tagged_iff hp hx hq hy).mp (desc _ hil _ hj _ (pair_mem_prod.mpr ⟨hp,hx⟩)
      _ (pair_mem_prod.mpr ⟨hq,hy⟩) e a)
  obtain ⟨t,ht,h⟩ := closed _ le _ hm (first_function func) down
  obtain ⟨x,hx⟩ := ne
  refine ⟨_,pair_mem_prod.mpr ⟨ht,hx⟩,?_⟩
  intro i hI z hz k
  obtain ⟨p,hp,y,hy,rfl⟩ := mem_prod.mp hz
  exact (tagged_iff ht hx hp hy).mpr (h _ hI _ hp (pair_mem_compose.mpr
    ⟨hI,hp,_,hz,k,pair_mem_sep.mpr ⟨hz,hp,y,hy,rfl⟩⟩))

end
end UniversalDet.Iteration
