import Foundations.SectionRank

/-! Collapse a relation presented by representatives. Extensionality
of the presentation is unnecessary. Internal chains suffice to test
well-foundedness, and both the range and the value graph are sets in M. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Search.Code.Foundation
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

def Founded (M S R : Z) := ∀ f : Play (Letter S), playZ f ∈ M →
  (∀ n, pair (f n).val (f (n+1)).val ∈ R) → False

theorem good (m : ModelsZFC M) (s : S ∈ M) (r : R ∈ M) (h : Founded M S R)
    (i : x ∈ S) : x ∈ Search.Code.Foundation.Good M S R := by
  obtain ⟨_,_,c⟩ := (Section.rank_or_play m s r i).resolve_right
    (fun ⟨f,g,_,p⟩ => h f g p)
  have a {F : Z} (e : Section.Certificate M S R x F)
      (u : Z) (v : u ∈ M) {y : Z} (b : y ∈ S) (l : pair y u ∈ F) : y ∈ Search.Code.Foundation.Good M S R := by
    induction u using ZFSet.inductionOn generalizing y with
    | _ u ih =>
      apply good_of_children m.1 s r b
      intro z j d
      obtain ⟨w,k,t⟩ := (e.2 _ b _ v l).2 _ j d
      exact ih w k (m.1.trans _ v k) j t
  obtain ⟨_,j,k⟩ := c.1
  exact a c _ j i k

structure Collapse (M S R D : Z) (j : Z → Z) : Prop where
  target : D ∈ M
  graph : graphOn S j ∈ M
  range : ∀ z, z ∈ D ↔ ∃ x ∈ S, j x = z
  members : ∀ x ∈ S, ∀ z, z ∈ j x ↔ ∃ y ∈ S, pair x y ∈ R ∧ j y = z

theorem collapse (m : ModelsZFC M) (s : S ∈ M) (r : R ∈ M) (h : Founded M S R) :
    ∃ D j, Collapse M S R D j := by
  obtain ⟨D,d,l⟩ := allLabels m.1 s r
  have q (x : Z) : ∃ z, x ∈ S → z ∈ M ∧ Label M S R x z := by
    by_cases i : x ∈ S
    · obtain ⟨_,a,t⟩ := (good_iff.mp (good m s r h i)).2
      exact ⟨_,fun _ => ⟨a,t⟩⟩
    exact ⟨∅,fun v => (i v).elim⟩
  choose j e using q
  have a (x : Z) (i : x ∈ S) : j x ∈ D := (l _).mpr
    ⟨(e x i).1,_,good m s r h i,(e x i).2⟩
  refine ⟨D,j,d,?_,?_,?_⟩
  · let Q : Forcing.Binary (Fin 2) := fun W v x y => Label W (v 0) (v 1) x y
    have c : Forcing.Definable Q := by intro β f x y; unfold Q Search.Code.Foundation.Label Labels; firstOrder
    have eq : graphOn S j = Tower.relation Q M ![S,R] S D := by
      ext z
      constructor
      · intro t
        obtain ⟨x,i,rfl⟩ := mem_graphOn.mp t
        exact relation_iff.mpr ⟨i,a x i,(e x i).2⟩
      intro t
      obtain ⟨x,i,y,v,rfl,p⟩ := (mem_sep.mp t).2
      exact pair_graphOn.mpr ⟨i,Label.unique m.1 i (m.1.trans _ d v) (e x i).1 p (e x i).2⟩
    rw [eq]
    exact relation_mem m.1 c (by intro i; fin_cases i; exact s; exact r) s d
  · intro z
    constructor
    · intro i
      obtain ⟨v,x,u,f⟩ := (l z).mp i
      have b := (good_iff.mp u).1
      exact ⟨_,b,Label.unique m.1 b (e x b).1 v (e x b).2 f⟩
    exact fun ⟨x,i,t⟩ => t ▸ a x i
  intro x i z
  obtain ⟨v,f⟩ := e x i
  constructor
  · intro u
    obtain ⟨y,b,g,t⟩ := f.prev i v u
    exact ⟨_,b,g,Label.unique m.1 b (e y b).1 (m.1.trans _ v u) (e y b).2 t⟩
  rintro ⟨y,b,g,rfl⟩
  obtain ⟨_,u,t⟩ := f.next i v b g
  rwa [Label.unique m.1 b (e y b).1 (m.1.trans _ v u) (e y b).2 t]

theorem Collapse.maps (h : Collapse M S R D j) (i : x ∈ S) : j x ∈ D :=
  (h.range _).mpr ⟨_,i,rfl⟩

theorem Collapse.trans (h : Collapse M S R D j) : D.IsTransitive := by
  intro x i y b
  obtain ⟨_,a,rfl⟩ := (h.range _).mp i
  obtain ⟨_,v,_,rfl⟩ := (h.members _ a _).mp b
  exact h.maps v

end
end UniversalDet.Foundations.Lift
