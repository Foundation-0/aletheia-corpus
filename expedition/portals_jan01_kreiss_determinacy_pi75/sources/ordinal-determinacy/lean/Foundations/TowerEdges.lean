import Foundations.TowerRoster

/-! Membership in the uncollapsed ultrapower is uniformly definable
in the extension from the generic and the old coordinate space. Edges
are directed from a set to its elements. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
variable {f h : Rep M κ}

def Arrow (W D g p q : Z) :=
  ∃ X ∈ W, ∃ A ∈ W, pair X A ∈ g ∧ ∀ a ∈ D, (∃ b ∈ A, Restricts X a b) →
    ∃ x ∈ W, ∃ y ∈ W, Reads W p a x ∧ Reads W q a y ∧ y ∈ x

def edges (W D g S : Z) := filterPairs (prod S S) (Arrow W D g)

theorem arrow_code (d l p q : ι) :
    Expressible (fun W v => Arrow W (v d) (v l) (v p) (v q)) := by
  unfold Arrow
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.boundedAll
  apply Expressible.impl
  · unfold Restricts
    firstOrder
  apply Expressible.bound
  apply Expressible.bound
  exact (reads_code _ _ _).conj ((reads_code _ _ _).conj (Expressible.member _ _))

theorem edges_mem (m : ModelsZF M) (hd : D ∈ M) (hg : g ∈ M) (hs : S ∈ M) :
    edges M D g S ∈ M := by
  have h : InModel M ![D,g] := by intro i; fin_cases i; exact hd; exact hg
  let j := fun i : Fin 2 => some (some (some i))
  apply table_mem m (m.product hs hs) _ h _
    (fun W v => Arrow W (v (j 0)) (v (j 1)) (v (some none)) (v none))
  · exact arrow_code _ _ _ _
  exact fun _ _ _ _ _ _ => Iff.rfl

theorem read_up (m : ModelsZF M) (s : M ⊆ V) (f : Rep M κ)
    (k : a ∈ Samples M κ) : Reads V f.code a x ↔ f.get a = x := by
  constructor
  · rintro ⟨X,_,F,_,e,b,_,l,p⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    rw [l.unique trace] at p
    exact f.from_graph p
  intro e
  obtain ⟨X,hx,F,hf,r,b,hb,l,p⟩ := (f.reads m k).mpr e
  exact ⟨_,s hx,_,s hf,r,_,s hb,l,p⟩

theorem Run.arrow (u : Run M κ g) (s : M ⊆ V) (f h : Rep M κ) :
    Arrow V (Samples M κ) g f.code h.code ↔ Belongs g h f := by
  have m := u.model.1
  constructor
  · rintro ⟨X,_,A,_,p,k⟩
    refine ⟨_,_,p,?_⟩
    intro a ha l
    obtain ⟨x,_,y,_,r,t,q⟩ := k _ ha ⟨_,l,trace⟩
    rwa [(read_up m s f ha).mp r,(read_up m s h ha).mp t]
  rintro ⟨X,A,p,k⟩
  obtain ⟨hx,t⟩ := u.parts p
  refine ⟨_,s (low hx),_,s t.member,p,?_⟩
  rintro a ha ⟨b,hb,l⟩
  exact ⟨_,s (f.get_mem m ha),_,s (h.get_mem m ha),(read_up m s f ha).mpr rfl,
    (read_up m s h ha).mpr rfl,k _ ha (by rwa [trace.unique l])⟩

abbrev diagram (M : Z) (κ : Ord) (g B : Z) :=
  edges (extension M g) (Samples M κ) g (roster M κ B)

theorem Run.diagram_mem (u : Run M κ g) (hb : B ∈ M) : diagram M κ g B ∈ extension M g := by
  have m := u.model.1
  have s := u.forcing.ground u.gen
  exact edges_mem (u.forcing.zf u.gen) (s (countable_in m (m.rank_mem u.card.2.1.1)))
    (u.forcing.generic_mem u.gen) (s (roster_mem m u.card hb))

theorem Run.edge (u : Run M κ g) (p : f.Into B) (q : h.Into B) :
    pair f.code h.code ∈ diagram M κ g B ↔ Belongs g h f := by
  have l := pair_mem_prod.mpr ⟨p.mem u.model.1 u.card,q.mem u.model.1 u.card⟩
  rw [diagram,edges,pair_filterPairs,and_iff_right l]
  exact u.arrow (u.forcing.ground u.gen) f h

end
end UniversalDet.Foundations.Tower
