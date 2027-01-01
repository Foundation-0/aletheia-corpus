import Foundations.TowerSpace

/-! Ordering the ground conditions by end extension and thinning.
The only member of the greatest condition is the empty trace. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

theorem trace : Restricts X a (a ∩ X) :=
  ⟨fun _ h => (mem_inter.mp h).symm,fun _ h k => mem_inter.mpr ⟨h,k⟩⟩

theorem trace_self (h : a ⊆ X) : a ∩ X = a :=
  trace.unique ⟨fun _ k => ⟨h k,k⟩,fun _ k _ => k⟩

theorem trace_trace (h : X ⊆ Y) : (a ∩ Y) ∩ X = a ∩ X := by
  ext z
  simp only [mem_inter]
  exact ⟨fun k => ⟨k.1.1,k.2⟩,fun k => ⟨⟨k.1,h k.2⟩,k.2⟩⟩

def Extends (M p q : Z) :=
  ∃ X ∈ M, ∃ A ∈ M, ∃ Y ∈ M, ∃ B ∈ M,
    p = pair X A ∧ q = pair Y B ∧ (∀ z ∈ Y, z ∈ X) ∧
      ∀ a ∈ A, ∃ b ∈ B, Restricts Y a b

def order (M : Z) (κ : Ord) :=
  filterPairs (prod (space M κ) (space M κ)) (Extends M)

theorem order_mem (m : ModelsZF M) (hk : κ.toZFSet ∈ M) : order M κ ∈ M := by
  have c : Expressible (fun W (v : Option (Option (Option (Fin 0))) → Z) =>
      Extends W (v (some none)) (v none)) := by
    unfold Extends Restricts
    firstOrder
  have w : InModel M ![] := fun i => i.elim0
  obtain ⟨f,hf⟩ := c
  apply m.filter (m.product (space_mem m hk) (space_mem m hk)) _ _ w f
  intro p hp q hq r hr
  exact hf _ m.trans _ (bindVar q (bindVar p (bindVar r ![])))
    (((w.cons (m.trans _ (m.product (space_mem m hk) (space_mem m hk)) hr)).cons hp).cons hq)

theorem below (m : ModelsZF M) (hp : pair X A ∈ space M κ) (hq : pair Y B ∈ space M κ) :
    relates (order M κ) (pair X A) (pair Y B) ↔
      Y ⊆ X ∧ ∀ a ∈ A, a ∩ Y ∈ B := by
  rw [relates,order,pair_filterPairs,pair_mem_prod,and_iff_right (And.intro hp hq)]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,u,v,k,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp u
    obtain ⟨rfl,rfl⟩ := pair_inj.mp v
    refine ⟨fun {_} => k _,fun a ha => ?_⟩
    obtain ⟨b,hb,l⟩ := t _ ha
    rwa [trace.unique l]
  rintro ⟨s,h⟩
  obtain ⟨hx,u⟩ := positive_of_pair m hp
  obtain ⟨hy,v⟩ := positive_of_pair m hq
  exact ⟨_,low hx,_,u.member,_,low hy,_,v.member,rfl,rfl,fun _ k => s k,fun _ k => ⟨_,h _ k,trace⟩⟩

theorem base (m : ModelsZF M) (hk : κ.toZFSet ∈ M) :
    Base M (space M κ) (order M κ) := by
  refine ⟨m,space_mem m hk,order_mem m hk,by unfold order filterPairs; exact sep_subset,?_,?_⟩
  · intro p hp
    obtain ⟨X,hx,A,rfl,u⟩ := unpack m hp
    refine (below m hp hp).mpr ⟨fun _ h => h,fun a ha => ?_⟩
    rwa [trace_self (countable_parts (u.domain ha)).2]
  intro p q r l k
  obtain ⟨hp,hq⟩ := pair_mem_prod.mp (show pair p q ∈ prod (space M κ) (space M κ) from
    (pair_filterPairs.mp l).1)
  have hr := (pair_mem_prod.mp (pair_filterPairs.mp k).1).2
  obtain ⟨X,_,A,rfl,_⟩ := unpack m hp
  obtain ⟨Y,_,B,rfl,_⟩ := unpack m hq
  obtain ⟨U,_,C,rfl,_⟩ := unpack m hr
  obtain ⟨s,u⟩ := (below m hp hq).mp l
  obtain ⟨t,v⟩ := (below m hq hr).mp k
  exact (below m hp hr).mpr ⟨fun _ h => s (t h),fun _ h => trace_trace t ▸ v _ (u _ h)⟩

def unitCondition : Z := pair ∅ {∅}

theorem empty_positive (m : ModelsZF M) : Positive M ∅ {∅} := by
  refine ⟨by simpa only [pair_eq_singleton] using m.pair _ m.empty _ m.empty,?_,?_⟩
  · intro a ha
    obtain rfl := mem_singleton.mp ha
    exact Fixed.empty_count m
  intro C cl
  obtain ⟨b,hb,_⟩ := cl.cofinal _ (Fixed.empty_count m)
  refine ⟨b,hb,mem_singleton.mpr ?_⟩
  ext z
  exact ⟨fun h => (countable_parts (cl.domain hb)).2 h,fun h => (notMem_empty _ h).elim⟩

theorem top (m : ModelsZF M) (sk : SupercompactIn M κ) :
    IsTop (space M κ) (order M κ) unitCondition := by
  have t := (empty_positive m).condition m sk (Magidor.cut m sk).empty
  refine ⟨t,?_⟩
  intro p hp
  obtain ⟨X,_,A,rfl,_⟩ := unpack m hp
  refine (below m hp t).mpr ⟨fun _ h => (notMem_empty _ h).elim,fun a _ => mem_singleton.mpr ?_⟩
  ext z
  simp

end
end UniversalDet.Foundations.Tower
