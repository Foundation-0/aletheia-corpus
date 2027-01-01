import Comparison.Countable
import Comparison.Reflect

/-! An auxiliary presentation of generators. In a transitive set Y,
close under ordered pairs and adjunction when present, and take a
witness to each nonempty fiber of each relation already in the hull.
Only two input elements are needed at a time. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing
variable {K R W : Z}

def Adjoins (x y z : Z) :=
  x ∈ z ∧ (∀ a ∈ y, a ∈ z) ∧ (∀ a ∈ z, a = x ∨ a ∈ y)

theorem adjoins_iff : Adjoins a b z ↔ z = insert a b := by
  constructor
  · rintro ⟨e,h,k⟩
    ext y
    rw [mem_insert_iff]
    exact ⟨k _,fun t => t.elim (fun eq => eq.symm ▸ e) (h _)⟩
  · rintro rfl
    exact ⟨mem_insert _ _,fun _ h => mem_insert_of_mem _ h,fun _ h => mem_insert_iff.mp h⟩

def Answers (Y K x y : Z) :=
  (∀ z ∈ Y, z = pair x y → z ∈ K) ∧
  (∀ z ∈ Y, Adjoins x y z → z ∈ K) ∧
  ((∃ z ∈ Y, pair x z ∈ y) → ∃ z ∈ K, pair x z ∈ y)

def Extends (Y H K : Z) :=
  (∀ a ∈ H, a ∈ K) ∧ ∀ x ∈ H, ∀ y ∈ H, Answers Y K x y

def Closed (Y H : Z) := ∀ x ∈ H, ∀ y ∈ H, Answers Y H x y

theorem Closed.pairing (h : Closed Y H) (ha : a ∈ H) (hb : b ∈ H) (k : pair a b ∈ Y) :
    pair a b ∈ H := (h _ ha _ hb).1 _ k rfl

theorem Closed.inserted (h : Closed Y H) (ha : a ∈ H) (hb : b ∈ H) (k : insert a b ∈ Y) :
    insert a b ∈ H := (h _ ha _ hb).2.1 _ k (adjoins_iff.mpr rfl)

theorem Closed.request (h : Closed Y H) (tr : Y.IsTransitive) (sub : H ⊆ Y)
    (hr : R ∈ H) (ha : a ∈ H) (e : pair a b ∈ R) :
    ∃ z ∈ H, pair a z ∈ R :=
  (h _ ha _ hr).2.2 ⟨b,snd_in tr (tr _ (sub hr) e),e⟩

theorem Closed.value (h : Closed Y H) (tr : Y.IsTransitive) (sub : H ⊆ Y)
    (hr : R ∈ H) (ha : a ∈ H) (u : UniqueValues R) (e : pair a b ∈ R) : b ∈ H := by
  obtain ⟨z,hz,t⟩ := h.request tr sub hr ha e
  exact u t e ▸ hz

theorem Closed.restrict (h : Closed Y H) (t : X.IsTransitive) (s : X ⊆ Y) :
    Closed X (H ∩ X) := by
  intro x hx y hy
  obtain ⟨p,a,r⟩ := h x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  refine ⟨fun z hz e => mem_inter.mpr ⟨p _ (s hz) e,hz⟩,
    fun z hz e => mem_inter.mpr ⟨a _ (s hz) e,hz⟩,?_⟩
  rintro ⟨z,hz,e⟩
  obtain ⟨v,hv,k⟩ := r ⟨z,s hz,e⟩
  exact ⟨v,mem_inter.mpr ⟨hv,snd_in t (t _ (mem_inter.mp hy).2 k)⟩,k⟩

theorem Hull.closed (h : Hull H Y) : Closed Y H := by
  intro x hx y hy
  have w : InModel H ![x,y] := by intro i; fin_cases i; exact hx; exact hy
  constructor
  · rintro z hz rfl
    have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      v none = pair (v (some 0)) (v (some 1))) := by firstOrder
    exact h.unique p _ w hz (fun _ _ => Iff.rfl)
  constructor
  · intro z hz k
    obtain rfl := adjoins_iff.mp k
    have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      Adjoins (v (some 0)) (v (some 1)) (v none)) := by unfold Adjoins; firstOrder
    exact h.unique p _ w hz (fun _ _ => adjoins_iff)
  · have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
    exact h.reflect p _ w

theorem answers_small (m : ModelsZF D) (hy : Y ∈ D) (x y : Z) :
    ∃ K ∈ CountableIn D Y, Answers Y K x y := by
  have first : ∃ K ∈ CountableIn D Y, ∀ z ∈ Y, z = pair x y → z ∈ K := by
    by_cases t : pair x y ∈ Y
    · exact ⟨_,adjoin_countable m hy (empty_small m) t,by rintro _ _ rfl; exact mem_insert _ _⟩
    exact ⟨_,empty_small m,by rintro _ h rfl; exact (t h).elim⟩
  obtain ⟨K,hk,p⟩ := first
  have second : ∃ L ∈ CountableIn D Y, K ⊆ L ∧ ∀ z ∈ Y, Adjoins x y z → z ∈ L := by
    by_cases t : insert x y ∈ Y
    · refine ⟨_,adjoin_countable m hy hk t,fun _ e => mem_insert_of_mem _ e,?_⟩
      intro z _ h
      rw [adjoins_iff.mp h]
      exact mem_insert _ _
    exact ⟨_,hk,fun _ e => e,fun _ e h => (t (adjoins_iff.mp h ▸ e)).elim⟩
  obtain ⟨L,hl,s,q⟩ := second
  by_cases e : ∃ z ∈ Y, pair x z ∈ y
  · obtain ⟨z,hz,r⟩ := e
    exact ⟨_,adjoin_countable m hy hl hz,fun _ a b => mem_insert_of_mem _ (s (p _ a b)),
      fun _ a b => mem_insert_of_mem _ (q _ a b),fun _ => ⟨z,mem_insert _ _,r⟩⟩
  exact ⟨L,hl,fun _ a b => s (p _ a b),q,fun t => (e t).elim⟩

theorem enlarge (m : ModelsZF D) (dc : DC D) (hy : Y ∈ D)
    (h : H ∈ CountableIn D Y) : ∃ K ∈ CountableIn D Y, Extends Y H K := by
  let C := CountableIn D Y
  let O := (prod C (prod H H)).sep fun z =>
    ∃ K ∈ C, ∃ p ∈ prod H H, z = pair K p ∧ ∃ x ∈ H, ∃ y ∈ H, p = pair x y ∧ Answers Y K x y
  have hc := countable_in m hy
  have hh := (countable_parts h).1
  have hs := m.product hh hh
  have ho : O ∈ D := by
    have code : Expressible (fun _ (v : Option (Fin 4) → Z) =>
        ∃ K ∈ v (some 0), ∃ p ∈ v (some 1), v none = pair K p ∧
        ∃ x ∈ v (some 2), ∃ y ∈ v (some 2), p = pair x y ∧ Answers (v (some 3)) K x y) := by
      unfold Answers Adjoins
      firstOrder
    exact code.sep m (m.product hc hs) ![C,prod H H,H,Y]
      (by intro j; fin_cases j; exact hc; exact hs; exact hh; exact hy)
  have tot (p : Z) (hp : p ∈ prod H H) : ∃ K ∈ C, pair K p ∈ O := by
    obtain ⟨x,hx,y,hy',rfl⟩ := mem_prod.mp hp
    obtain ⟨K,hk,k⟩ := answers_small m hy x y
    exact ⟨K,hk,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hk,hp⟩,K,hk,_,hp,rfl,x,hx,y,hy',rfl,k⟩⟩
  obtain ⟨p,hp,ok⟩ := cover m dc hc ho (square_small (Y := prod H H) m h (fun _ e => e)) ⟨H,h⟩ tot
  have ran := range_small m hc hp (fun n => (p n).property)
  have small := combine_small m dc hy h (union_small m dc hy ran)
  refine ⟨_,small,fun _ k => mem_union.mpr (.inl k),?_⟩
  intro x hx y hy'
  obtain ⟨n,e⟩ := ok _ (pair_mem_prod.mpr ⟨hx,hy'⟩)
  obtain ⟨_,K,_,t,_,r,a,_,b,_,u,k⟩ := mem_sep.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp r
  obtain ⟨rfl,rfl⟩ := pair_inj.mp u
  have inc : (p n).val ⊆ H ∪ ⋃₀ ZFSet.range (fun j => (p j).val) :=
    fun _ g => mem_union.mpr (.inr (mem_sUnion.mpr ⟨_,mem_range.mpr ⟨n,rfl⟩,g⟩))
  refine ⟨fun _ x y => inc (k.1 _ x y),fun _ x y => inc (k.2.1 _ x y),?_⟩
  intro ask
  obtain ⟨z,hz,l⟩ := k.2.2 ask
  exact ⟨z,inc hz,l⟩

end
end UniversalDet.TA
