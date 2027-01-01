import UniversalDet.SearchClub
import UniversalDet.TransitiveBound

/-!
# Well-foundedness in a transitive model

Label a vertex by the set of its successor labels. Any two partial
labellings agree wherever they both give a label, by set induction.
Replacement therefore gives the maximal labelled part as a set. A
vertex outside that part must have a successor outside it.
-/
namespace UniversalDet.Search.Code.Foundation
noncomputable section
open ZFSet
local notation "P₂" => ZFSet.pair
variable {M S R F x y u v : Z}

def Labels (M S R F : Z) :=
  ∀ x ∈ S, ∀ u ∈ M, P₂ x u ∈ F →
    (∀ y ∈ S, P₂ x y ∈ R → ∃ v ∈ u, P₂ y v ∈ F) ∧
    (∀ v ∈ u, ∃ y ∈ S, P₂ x y ∈ R ∧ P₂ y v ∈ F)

def Label (M S R x u : Z) :=
  ∃ F ∈ M, Labels M S R F ∧ P₂ x u ∈ F

theorem Label.next (h : Label M S R x u) (hx : x ∈ S) (hu : u ∈ M)
    (hy : y ∈ S) (edge : P₂ x y ∈ R) :
    ∃ v ∈ u, Label M S R y v := by
  obtain ⟨F,hF,h,he⟩ := h
  obtain ⟨v,hv,hz⟩ := (h x hx u hu he).1 _ hy edge
  exact ⟨v,hv,F,hF,h,hz⟩

theorem Label.prev (h : Label M S R x u) (hx : x ∈ S) (hu : u ∈ M) (hv : v ∈ u) :
    ∃ y ∈ S, P₂ x y ∈ R ∧ Label M S R y v := by
  obtain ⟨F,hF,h,he⟩ := h
  obtain ⟨y,hy,hr,hz⟩ := (h x hx u hu he).2 _ hv
  exact ⟨y,hy,hr,F,hF,h,hz⟩

theorem Label.unique (m : ModelsZF M) (hx : x ∈ S) (hu : u ∈ M) (hv : v ∈ M)
    (a : Label M S R x u) (b : Label M S R x v) : u = v := by
  induction u using ZFSet.inductionOn generalizing x v with
  | _ u ih =>
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,hr,hyz⟩ := a.prev hx hu hz
      obtain ⟨w,hw,hyw⟩ := b.next hx hv hy hr
      rw [ih _ hz hy (m.trans _ hu hz) (m.trans _ hv hw) hyz hyw]
      exact hw
    · intro hz
      obtain ⟨y,hy,hr,hyz⟩ := b.prev hx hv hz
      obtain ⟨w,hw,hyw⟩ := a.next hx hu hy hr
      rw [← ih _ hw hy (m.trans _ hu hw) (m.trans _ hv hz) hyw hyz]
      exact hw

def Good (M S R : Z) := S.sep (fun x => ∃ u ∈ M, Label M S R x u)

theorem good_iff : x ∈ Good M S R ↔ x ∈ S ∧ ∃ u ∈ M, Label M S R x u := mem_sep

theorem good_in (m : ModelsZF M) (hs : S ∈ M) (hr : R ∈ M) : Good M S R ∈ M := by
  have e : Expressible (fun V (w : Option (Fin 2) → Z) =>
      ∃ u ∈ V, Label V (w (some 0)) (w (some 1)) (w none) u) := by
    unfold Label Labels
    firstOrder
  exact e.sep m hs ![S,R] (by intro i; fin_cases i; exact hs; exact hr)

theorem allLabels (m : ModelsZF M) (hs : S ∈ M) (hr : R ∈ M) :
    ∃ A ∈ M, ∀ u, u ∈ A ↔ u ∈ M ∧ ∃ x ∈ Good M S R, Label M S R x u := by
  have e : Expressible (fun V (w : Option (Option (Fin 2)) → Z) =>
      Label V (w (some (some 0))) (w (some (some 1))) (w (some none)) (w none)) := by
    unfold Label Labels
    firstOrder
  apply e.repl m (good_in m hs hr) ![S,R] (by intro i; fin_cases i; exact hs; exact hr)
  intro x hx
  obtain ⟨h,u,hu,l⟩ := good_iff.mp hx
  exact ⟨u,⟨hu,l⟩,fun _ h' => Label.unique m h h'.1 hu h'.2 l⟩

theorem labeling (m : ModelsZF M) (hs : S ∈ M) (hr : R ∈ M) :
    ∃ F ∈ M, Labels M S R F ∧ ∀ x ∈ S, ∀ u ∈ M, Label M S R x u → P₂ x u ∈ F := by
  obtain ⟨A,hA,he⟩ := allLabels m hs hr
  let F := (prod S A).sep (fun z => ∃ x ∈ S, ∃ u ∈ A, z = P₂ x u ∧ Label M S R x u)
  have ep : Expressible (fun V (w : Option (Fin 3) → Z) =>
      ∃ x ∈ w (some 0), ∃ u ∈ w (some 1), w none = P₂ x u ∧
        Label V (w (some 0)) (w (some 2)) x u) := by
    unfold Label Labels
    firstOrder
  have hf : F ∈ M := ep.sep m (m.product hs hA) ![S,A,R] (by
    intro i; fin_cases i; exact hs; exact hA; exact hr)
  have keep (x) (hx : x ∈ S) (u) (hu : u ∈ M) (h : Label M S R x u) : P₂ x u ∈ F := by
    have hm := (he u).mpr ⟨hu,x,good_iff.mpr ⟨hx,u,hu,h⟩,h⟩
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx,hm⟩,x,hx,u,hm,rfl,h⟩
  refine ⟨F,hf,?_,keep⟩
  intro x hx u hu h
  obtain ⟨a,_,b,_,eq,lab⟩ := (mem_sep.mp h).2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  constructor
  · intro y hy edge
    obtain ⟨v,hv,l⟩ := lab.next hx hu hy edge
    exact ⟨v,hv,keep _ hy _ (m.trans _ hu hv) l⟩
  · intro v hv
    obtain ⟨y,hy,r,l⟩ := lab.prev hx hu hv
    exact ⟨y,hy,r,keep _ hy _ (m.trans _ hu hv) l⟩

theorem good_of_children (m : ModelsZF M) (hs : S ∈ M) (hr : R ∈ M)
    (hx : x ∈ S) (h : ∀ y ∈ S, P₂ x y ∈ R → y ∈ Good M S R) : x ∈ Good M S R := by
  obtain ⟨A,hA,he⟩ := allLabels m hs hr
  obtain ⟨F,hF,labels,keep⟩ := labeling m hs hr
  let u := A.sep (fun v => ∃ y ∈ S, P₂ x y ∈ R ∧ P₂ y v ∈ F)
  have ep : Expressible (fun _ (w : Option (Fin 4) → Z) =>
      ∃ y ∈ w (some 0), P₂ (w (some 1)) y ∈ w (some 2) ∧ P₂ y (w none) ∈ w (some 3)) := by
    firstOrder
  have hxm := m.trans _ hs hx
  have hu : u ∈ M := ep.sep m hA ![S,x,R,F] (by
    intro i; fin_cases i; exact hs; exact hxm; exact hr; exact hF)
  let G := insert (P₂ x u) F
  have hG : G ∈ M := m.adjoin (m.ordered hxm hu) hF
  refine good_iff.mpr ⟨hx,u,hu,G,hG,?_,mem_insert _ _⟩
  intro z hz b hb entry
  rcases mem_insert_iff.mp entry with eq|old
  · obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    constructor
    · intro y hy edge
      have g := h _ hy edge
      obtain ⟨v,hv,l⟩ := (good_iff.mp g).2
      have e := keep _ hy _ hv l
      exact ⟨v,mem_sep.mpr ⟨(he v).mpr ⟨hv,y,g,l⟩,y,hy,edge,e⟩,mem_insert_of_mem _ e⟩
    · intro v hv
      obtain ⟨y,hy,r,e⟩ := (mem_sep.mp hv).2
      exact ⟨y,hy,r,mem_insert_of_mem _ e⟩
  · obtain ⟨a,b⟩ := labels z hz b hb old
    constructor
    · intro y hy edge
      obtain ⟨v,hv,e⟩ := a y hy edge
      exact ⟨v,hv,mem_insert_of_mem _ e⟩
    · intro v hv
      obtain ⟨y,hy,r,e⟩ := b v hv
      exact ⟨y,hy,r,mem_insert_of_mem _ e⟩

theorem bad_child (m : ModelsZF M) (hs : S ∈ M) (hr : R ∈ M)
    (hx : x ∈ S) (h : x ∉ Good M S R) :
    ∃ y ∈ S, P₂ x y ∈ R ∧ y ∉ Good M S R := by
  by_contra! bad
  exact h (good_of_children m hs hr hx bad)

theorem not_good (m : ModelsZF M) {d : Play (El S)}
    (step : ∀ n, P₂ (d n).val (d (n+1)).val ∈ R) :
    (d 0).val ∉ Good M S R := by
  intro h
  obtain ⟨u,hu,l⟩ := (good_iff.mp h).2
  have no (z : Z) (hz : z ∈ M) (n : ℕ) (lab : Label M S R (d n).val z) : False := by
    induction z using ZFSet.inductionOn generalizing n with
    | _ z ih =>
      obtain ⟨v,hv,b⟩ := lab.next (d n).property hz (d (n+1)).property (step n)
      exact ih _ hv (m.trans _ hz hv) (n+1) b
  exact no u hu 0 l

end
end UniversalDet.Search.Code.Foundation
