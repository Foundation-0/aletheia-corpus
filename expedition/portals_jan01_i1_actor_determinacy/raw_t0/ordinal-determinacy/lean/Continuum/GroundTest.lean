import Continuum.FiniteValidity
namespace CanonicalContinuum.Validation
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

open UniversalDet.Foundations CanonicalContinuum.Gap
variable {ι τ σ : Type} {f₁ f₂ : Z → Z}

def Ordered (P R : Z) :=
  (∀ x ∈ R, ∃ i ∈ P, ∃ j ∈ P, x = pair i j) ∧
  (∀ i ∈ P, pair i i ∈ R) ∧
  ∀ i ∈ P, ∀ j ∈ P, ∀ k ∈ P, pair i j ∈ R → pair j k ∈ R → pair i k ∈ R

def Meets (V p P R G : Z) :=
  (∃ x ∈ G, x = x) ∧ (∀ i ∈ G, i ∈ P) ∧
  (∀ i ∈ G, ∀ j ∈ P, pair i j ∈ R → j ∈ G) ∧
  (∀ i ∈ G, ∀ j ∈ G, ∃ k ∈ G, pair k i ∈ R ∧ pair k j ∈ R) ∧
  ∀ D ∈ V, Enumerates V p D → Dense (fun x => x ∈ P) (relates R) D → ∃ i ∈ G, i ∈ D

def Generates (V p G : Z) :=
  ∀ x ∈ V, ∃ t ∈ V, Enumerates V p t ∧ Evaluated V G t x

def Pass (V p : Z) :=
  Admissible V p ∧ ∃ P ∈ V, ∃ R ∈ V, ∃ G ∈ V,
    Enumerates V p P ∧ Enumerates V p R ∧ Ordered P R ∧ Meets V p P R G ∧ Generates V p G

theorem pass_code (i : ι) : Expressible (fun V v => Pass V (v i)) := by
  apply Expressible.conj (admissible_code i)
  unfold Ordered Meets Generates Dense relates Evaluated PartialVal
  firstOrder

theorem ordered_iff (a : P ∈ M) (b : R ∈ M) : Ordered P R ↔ GroundOrder M P R := by
  constructor
  · rintro ⟨d,r,t'⟩
    have h : R ⊆ prod P P := fun _ i => mem_prod.mpr (d _ i)
    exact ⟨a,b,h,r,fun _ _ _ j k => t' _ (pair_mem_prod.mp (h j)).1 _
      (pair_mem_prod.mp (h j)).2 _ (pair_mem_prod.mp (h k)).2 j k⟩
  intro o
  exact ⟨fun _ i => mem_prod.mp (o.domain i),o.refl,fun _ _ _ _ _ _ => o.trans _ _ _⟩

theorem meets_iff : Meets V p P R G ↔ Generic (candidate V p) P R G := by
  constructor
  · rintro ⟨⟨x,i,_⟩,c,u,d,k'⟩
    exact ⟨⟨x,i⟩,c,u,d,fun _ j => k' _ (mem_sep.mp j).1 (mem_sep.mp j).2⟩
  intro g
  obtain ⟨x,i⟩ := g.nonempty
  exact ⟨⟨x,i,rfl⟩,g.cond,g.upward,g.directed,fun _ j k => g.meet _ (mem_sep.mpr ⟨j,k⟩)⟩

theorem generates_iff (v : ModelsZF V) (u : G ∈ V) :
    Generates V p G ↔ V = extension (candidate V p) G := by
  constructor
  · intro h
    have l : candidate V p ⊆ V := by unfold candidate; exact sep_subset
    have sub' := evaluations_subset (eval_extension _ _) v l u
    ext x
    refine ⟨?_,fun j => sub' j⟩
    intro j
    obtain ⟨t,k,z,r⟩ := h _ j
    exact (eval_extension _ _ _).mpr ⟨_,mem_sep.mpr ⟨k,z⟩,(evaluated_iff v u k j).mp r⟩
  intro e x j
  have y : x ∈ extension (candidate V p) G := by rw [← e]; exact j
  obtain ⟨t,k,r⟩ := (eval_extension _ _ _).mp y
  obtain ⟨b,w⟩ := mem_sep.mp k
  exact ⟨t,b,w,(evaluated_iff v u b j).mpr r⟩

theorem pass_iff (v : ModelsZF V) (i : p ∈ V) :
    Pass V p ↔ Geology.Ground (candidate V p) V := by
  constructor
  · rintro ⟨a,P,x,R,y,G,g,h,l,o,j,k⟩
    have m := a.zfc v i
    exact ⟨m,P,R,G,⟨m.1,(ordered_iff (mem_sep.mpr ⟨x,h⟩) (mem_sep.mpr ⟨y,l⟩)).mp o⟩,
      meets_iff.mp j,(generates_iff v g).mp k⟩
  intro e
  have a := admissible e
  obtain ⟨_,P,R,G,b,g,h⟩ := e
  have k := b.order.conditions
  have l := b.order.order
  have t' : G ∈ V := by rw [h]; exact b.generic_mem g
  exact ⟨a,P,(mem_sep.mp k).1,R,(mem_sep.mp l).1,G,t',(mem_sep.mp k).2,(mem_sep.mp l).2,
    (ordered_iff k l).mpr b.order,meets_iff.mpr g,(generates_iff v t').mpr h⟩
end
end CanonicalContinuum.Validation
