import Foundations.PovedaFilter

/-! The generating family can be recognized from one ground set and
the restriction of the generic embedding to the ambient set. This
locates the canonical generic in the tower forcing extension. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
variable (w : Founded M κ g)

def candidates (M K U : Z) :=
  (U.powerset ∩ M).sep fun S => Segment K S ∧ SmallSet M K S

theorem candidates_mem (m : ModelsZF M) (hk : K ∈ M) (hu : U ∈ M) :
    candidates M K U ∈ M := by
  have c : Expressible (fun W (v : Option (Fin 1) → Z) =>
      Segment (v (some 0)) (v none) ∧ SmallSet W (v (some 0)) (v none)) := by
    unfold Segment SmallSet Onto
    firstOrder
  exact c.sep m (m.power _ hu) ![K] (by intro i; fin_cases i; exact hk)

theorem range_test (hu : U ∈ M) (l : S ⊆ U) (h : b ⊆ w.map U) :
    RangeTest (w.map U) (graphOn U w.map) S b ↔ b = imageSupport w.map S := by
  have r (x) : x ∈ imageSupport w.map S ↔ ∃ i ∈ S, pair i x ∈ graphOn U w.map := by
    constructor
    · intro e
      obtain ⟨y,rfl⟩ := mem_range.mp e
      exact ⟨_,y.property,pair_graphOn.mpr ⟨l y.property,rfl⟩⟩
    rintro ⟨y,hy,e⟩
    exact mem_range.mpr ⟨⟨_,hy⟩,(pair_graphOn.mp e).2.symm⟩
  constructor
  · intro e
    ext x
    have sub : imageSupport w.map U ⊆ w.map U := Persist.seed_in w.model.1 w.image hu
    exact ⟨fun k => (r _).mpr ((e _ (h k)).mp k),
      fun k => (e _ (sub (subset_seed w.map l k))).mpr ((r _).mp k)⟩
  rintro rfl
  exact fun _ _ => r _

theorem Site.inside (s : Site M κ U P) : canonical w U P ∈ extension M g := by
  let V := extension M g
  let A := candidates M (rankIn M κ) U
  let F := graphOn U w.map
  have b := w.forcing
  have m := b.zf w.gen
  have a : A ∈ V := b.ground w.gen
    (candidates_mem w.model.1 (w.model.1.rank_mem w.card.2.1.1) s.levels.member)
  have f : F ∈ V := by
    obtain ⟨n,hn,r⟩ := map_name w.model w.card s.levels.member
    exact (eval_extension _ _ _).mpr ⟨_,hn,r _ w⟩
  let H := (w.map P).sep fun p => ∃ S ∈ A, ∃ y ∈ w.map P,
    RangeTest (w.map U) F S y ∧ pair y p ∈ relation w P
  have h : H ∈ V := by
    have c : Expressible (fun _ (v : Option (Fin 5) → Z) =>
        ∃ S ∈ v (some 0), ∃ y ∈ v (some 1), RangeTest (v (some 2)) (v (some 3)) S y ∧
          pair y (v none) ∈ v (some 4)) := by
      unfold RangeTest
      firstOrder
    have p := w.internal (w.elem.maps s.club.member)
    exact c.sep m p ![A,w.map P,w.map U,F,relation w P] (by
      intro i; fin_cases i; exact a; exact p; exact w.internal (w.elem.maps s.levels.member)
      exact f; exact w.internal (s.base w).order.order)
  have eq : canonical w U P = H := by
    ext p
    constructor
    · intro k
      obtain ⟨hp,S,u,l⟩ := mem_sep.mp k
      have d := (countable_parts ((s.image_club w).domain u.cond)).2
      have t : S ∈ A := mem_sep.mpr
        ⟨mem_inter.mpr ⟨mem_powerset.mpr u.sub,u.member⟩,u.segment,u.small⟩
      exact mem_sep.mpr ⟨hp,_,t,_,u.cond,(range_test w s.levels.member u.sub d).mpr rfl,l⟩
    intro k
    obtain ⟨hp,S,u,y,hy,r,l⟩ := mem_sep.mp k
    obtain ⟨v,t,i⟩ := mem_sep.mp u
    obtain ⟨q,hm⟩ := mem_inter.mp v
    have sub := mem_powerset.mp q
    have d := (countable_parts ((s.image_club w).domain hy)).2
    obtain rfl := (range_test w s.levels.member sub d).mp r
    exact mem_sep.mpr ⟨hp,_,⟨hm,sub,i,t,hy⟩,l⟩
  rwa [eq]

end
end UniversalDet.Foundations.Poveda
