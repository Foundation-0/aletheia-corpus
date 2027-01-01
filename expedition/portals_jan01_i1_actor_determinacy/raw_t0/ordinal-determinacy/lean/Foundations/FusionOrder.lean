import Foundations.FusionCount

/-! Present an arbitrary nonempty preorder as a dense family in
a reverse inclusion forcing. The original filter is the union. -/
namespace UniversalDet.Foundations.Fusion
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

def family (K Q R : Z) := (Q.powerset ∩ K).sep fun a =>
  ∃ p ∈ Q, ∀ x ∈ a, relates R p x

theorem family_mem (k : ModelsZF K) (hq : Q ∈ K) (hr : R ∈ K) :
    family K Q R ∈ K := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ p ∈ v (some 0), ∀ x ∈ v none, pair p x ∈ v (some 1)) := by firstOrder
  exact c.sep k (k.power _ hq) ![Q,R] (by intro i; fin_cases i; exact hq; exact hr)

theorem family_top (k : ModelsZF K) (ne : Q.Nonempty) (R : Z) :
    (∅ : Z) ∈ family K Q R := by
  obtain ⟨p,hp⟩ := ne
  exact mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (by simp),k.empty⟩,_,hp,by simp⟩

def above (Q R p : Z) := Q.sep fun x => relates R p x

theorem above_in (k : ModelsZF K) (hq : Q ∈ K) (hr : R ∈ K) (hp : p ∈ Q) :
    above Q R p ∈ family K Q R := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  exact mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr sep_subset,
    c.sep k hq ![p,R] (by intro i; fin_cases i; exact k.trans _ hq hp; exact hr)⟩,
    _,hp,fun _ h => (mem_sep.mp h).2⟩

def bundle (A R G : Z) := A.sep fun a => ∃ p ∈ G, ∀ x ∈ a, relates R p x

theorem bundle_mem (m : ModelsZF M) (ha : A ∈ M) (hr : R ∈ M) (hg : G ∈ M) :
    bundle A R G ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ p ∈ v (some 0), ∀ x ∈ v none, pair p x ∈ v (some 1)) := by firstOrder
  exact c.sep m ha ![G,R] (by intro i; fin_cases i; exact hg; exact hr)

theorem bundle_generic (k : ModelsZF K) (hq : Q ∈ K) (hr : R ∈ K)
    (b : Base M Q R) (gen : Generic M Q R G) :
    RevGen M (family K Q R) (bundle (family K Q R) R G) := by
  let A := family K Q R
  let F := bundle A R G
  have at_p {p} (hp : p ∈ G) : above Q R p ∈ F :=
    mem_sep.mpr ⟨above_in k hq hr (gen.cond _ hp),_,hp,fun _ u => (mem_sep.mp u).2⟩
  obtain ⟨p,hp⟩ := gen.nonempty
  refine ⟨⟨_,at_p hp⟩,fun _ h => (mem_sep.mp h).1,?_,?_,?_⟩
  · intro x hx y hy l
    obtain ⟨q,u,t⟩ := (mem_sep.mp hx).2
    exact mem_sep.mpr ⟨hy,_,u,fun _ z => t _ ((reverse_mem.mp l).2.2 z)⟩
  · intro x hx y hy
    obtain ⟨a,q,u,t⟩ := mem_sep.mp hx
    obtain ⟨d,r,v,j⟩ := mem_sep.mp hy
    obtain ⟨s,hs,i,o⟩ := gen.directed _ u _ v
    have l := above_in k hq hr (gen.cond _ hs)
    exact ⟨_,at_p hs,reverse_mem.mpr ⟨l,a,fun _ z =>
      mem_sep.mpr ⟨b.right (t _ z),b.chain i (t _ z)⟩⟩,
      reverse_mem.mpr ⟨l,d,fun _ z => mem_sep.mpr ⟨b.right (j _ z),b.chain o (j _ z)⟩⟩⟩
  intro D hd d
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ x ∈ v (some 0), ∀ z ∈ x, pair (v none) z ∈ v (some 1)) := by firstOrder
  have e := c.sep b.model b.order.conditions ![D,R] (by
    intro i; fin_cases i; exact hd; exact b.order.order)
  obtain ⟨q,u,j⟩ := b.meet gen e (by
    intro q hq'
    have a := gen.cond _ hq'
    obtain ⟨x,hx,t⟩ := d.2.1 _ (above_in k hq hr a)
    obtain ⟨r,hr',l⟩ := (mem_sep.mp (d.1 _ hx)).2
    exact ⟨_,mem_sep.mpr ⟨hr',_,hx,l⟩,l _ ((reverse_mem.mp t).2.2
      (mem_sep.mpr ⟨a,b.reflexive a⟩))⟩)
  obtain ⟨x,hx,l⟩ := (mem_sep.mp j).2
  exact ⟨_,mem_sep.mpr ⟨d.1 _ hx,_,u,l⟩,hx⟩

theorem unbundle (k : ModelsZF K) (hq : Q ∈ K) (hr : R ∈ K)
    (b : Base M Q R) (gen : Generic M Q R G) :
    ⋃₀ (bundle (family K Q R) R G) = G := by
  ext p
  constructor
  · intro h
    obtain ⟨x,hx,t⟩ := mem_sUnion.mp h
    obtain ⟨q,u,l⟩ := (mem_sep.mp hx).2
    exact gen.upward _ u _ (b.right (l _ t)) (l _ t)
  intro h
  have a := gen.cond _ h
  exact mem_sUnion.mpr ⟨_,mem_sep.mpr ⟨above_in k hq hr a,_,h,fun _ u =>
    (mem_sep.mp u).2⟩,mem_sep.mpr ⟨a,b.reflexive a⟩⟩

end
end UniversalDet.Foundations.Fusion
