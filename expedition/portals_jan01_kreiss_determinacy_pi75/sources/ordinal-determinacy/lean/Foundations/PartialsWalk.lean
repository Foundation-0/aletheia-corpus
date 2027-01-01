import Foundations.PartialsAnswers

/-! Meet two families of requirements in one countable walk.
Overlaps between them are allowed. -/
namespace UniversalDet.Foundations.Partials
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion

def fulfills (E D G Y : Z) := (Y ∈ E → G ∈ Y) ∧ (Y ∈ D → ∃ p ∈ G, p ∈ Y)

theorem walk_both (v : ModelsZFC V) (hb : B ∈ V) (nb : B.Nonempty)
    (he : E ∈ CountableIn V E) (hd : D ∈ CountableIn V D) (ne : D.Nonempty)
    (step : ∀ G ∈ B, ∀ Y ∈ E ∪ D, ∃ J ∈ B, G ⊆ J ∧ fulfills E D J Y) :
    ∃ f : Play (Letter B), playZ f ∈ V ∧
      (∀ i, (f i).val ⊆ (f (i+1)).val) ∧ ∀ Y ∈ E ∪ D, ∃ i, fulfills E D (f i).val Y := by
  have e := (countable_parts he).1
  have d := (countable_parts hd).1
  let O := filterPairs (prod B (E ∪ D)) (fulfills E D)
  have o : O ∈ V := by
    let j := fun i : Fin 2 => some (some (some i))
    apply table_mem v.1 (v.1.product hb (v.1.un e d)) ![E,D]
      (by intro i; fin_cases i; exact e; exact d) _
      (fun _ r => fulfills (r (j 0)) (r (j 1)) (r (some none)) (r none))
    · unfold fulfills
      firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  have c := count_binary v (count_mono he (fun _ k => mem_union.mpr (.inl k) : E ⊆ E ∪ D))
    (count_mono hd (fun _ k => mem_union.mpr (.inr k)))
  obtain ⟨x,hx⟩ := ne
  obtain ⟨f,hf,l,k⟩ := cover_countable (revBase v.1 hb) (dc_zfc v) o c
    ⟨_,mem_union.mpr (.inr hx)⟩ nb (by
      intro G hG Y hY
      obtain ⟨J,hJ,t,u⟩ := step _ hG _ hY
      exact ⟨_,hJ,reverse_mem.mpr ⟨hJ,hG,t⟩,pair_filterPairs.mpr
        ⟨pair_mem_prod.mpr ⟨hJ,hY⟩,u⟩⟩)
  refine ⟨_,hf,fun i => (reverse_mem.mp (l i)).2.2,?_⟩
  intro Y hY
  obtain ⟨i,j⟩ := k _ hY
  exact ⟨i,(pair_filterPairs.mp j).2⟩

abbrev needs (M : Z) (β : Ord) := openSets M (levy β) (reverse (levy β))

def cone (P a H : Z) := (a ∩ P).sep fun G => H ⊆ G

theorem cone_mem (v : ModelsZF V) (ha : a ∈ V) (hp : P ∈ V) (h : H ∈ P) :
    cone P a H ∈ V := by
  have c : Expressible (fun _ (r : Option (Fin 1) → Z) =>
    ∀ z ∈ r (some 0), z ∈ r none) := by firstOrder
  exact c.sep v (v.intersection ha hp) (fun _ => H) (fun _ => v.trans _ hp h)

theorem Prepared.meet (r : Prepared M κ g a β) (w : Founded M κ g)
    (cnt : (M : Set Z).Countable) (hG : G ∈ cone (body M κ g) a H)
    (d : D ∈ needs M β) :
    ∃ J ∈ cone (body M κ g) a H, G ⊆ J ∧ ∃ p ∈ J, p ∈ D := by
  obtain ⟨t,k⟩ := mem_sep.mp hG
  obtain ⟨x,y⟩ := mem_inter.mp t
  obtain ⟨α,l,f⟩ := r.short _ x y
  obtain ⟨p,hp,J,hj,z,j⟩ := hit w cnt l r.small.le r.limit r.big f (inside.mp y).1 d
  have u := r.contains ((openSets_iff.mp d).2.1 _ hp)
  obtain ⟨A,hA,h,s,b⟩ := r.extendsAt _ x _ u ⟨_,hj,hj,z,j⟩
  exact ⟨_,mem_sep.mpr ⟨mem_inter.mpr ⟨hA,h⟩,fun _ t => s _ (k t)⟩,s,_,b,hp⟩

theorem Prepared.step (r : Prepared M κ g a β) (w : Founded M κ g)
    (cnt : (M : Set Z).Countable) (hG : G ∈ cone (body M κ g) a H) (Y : Z) :
    ∃ J ∈ cone (body M κ g) a H, G ⊆ J ∧
      fulfills (a ∩ requests M κ g) (needs M β) J Y := by
  let B := cone (body M κ g) a H
  have t : ∃ K ∈ B, G ⊆ K ∧ (Y ∈ a ∩ requests M κ g → K ∈ Y) := by
    by_cases c : Y ∈ a ∩ requests M κ g
    · obtain ⟨u,i⟩ := mem_sep.mp hG
      obtain ⟨x,y⟩ := mem_inter.mp u
      obtain ⟨p,hp⟩ := mem_inter.mp c
      obtain ⟨K,hK,h,l,k⟩ := r.refines _ x y _ p hp
      exact ⟨_,mem_sep.mpr ⟨mem_inter.mpr ⟨hK,h⟩,fun _ z => l (i z)⟩,l,fun _ => k⟩
    exact ⟨_,hG,fun _ z => z,fun y => (c y).elim⟩
  obtain ⟨K,hK,l,k⟩ := t
  by_cases q : Y ∈ needs M β
  · obtain ⟨J,hJ,u,j⟩ := r.meet w cnt hK q
    refine ⟨_,hJ,fun _ z => u (l z),?_,fun _ => j⟩
    intro e
    have d := (openSets_iff.mp (mem_inter.mp e).2).2
    have s := (mem_inter.mp (mem_sep.mp hJ).1).2
    exact d.2.2 _ (k e) _ s (reverse_mem.mpr ⟨s,d.1 _ (k e),u⟩)
  exact ⟨_,hK,l,k,fun y => (q y).elim⟩

end
end UniversalDet.Foundations.Partials
