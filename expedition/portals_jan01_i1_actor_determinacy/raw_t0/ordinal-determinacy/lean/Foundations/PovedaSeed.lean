import Foundations.PovedaControl

/-! A small substructure can have high rank. Compute its seed from
the tower seed for a small domain along a ground enumeration. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

def Segment (K S : Z) := ∀ y ∈ S, y ∈ K → ∀ x ∈ y, x ∈ S

def SmallSet (M K S : Z) := ∃ X ∈ K, ∃ f ∈ M, Onto X S f

def Pushes (S F B A : Z) :=
  ∀ a ∈ B, ∃ b ∈ A, (∀ x ∈ b, x ∈ S) ∧ RangeTest S F a b

theorem pushes_code (s f b a : ι) :
    Expressible (fun _ v => Pushes (v s) (v f) (v b) (v a)) := by
  unfold Pushes RangeTest
  firstOrder

theorem push_seed (w : Founded M κ g) (hs : S ∈ M) (hf : F ∈ M) (ha : A ∈ M)
    (k : pair X B ∈ g) (f : Onto X S F) (u : Pushes S F B A) :
    imageSupport w.map S ∈ w.map A := by
  have m := w.model.1
  obtain ⟨hx,t⟩ := w.toRun.parts k
  have e := (w.test hx t.member t.domain).mpr k
  have h : Pushes (w.map S) (w.map F) (w.map B) (w.map A) :=
    ((pushes_code (0 : Fin 4) 1 2 3).transfer w.elem m.trans w.trans ![S,F,B,A]
      (by intro i; fin_cases i; exact hs; exact hf; exact t.member; exact ha)).mp u
  obtain ⟨b,hb,z,p⟩ := h _ e
  have l : RangeTest (w.map S) (w.map F) (imageSupport w.map X) (imageSupport w.map S) :=
    range_image m w.image (low hx) hs hf f
  have d : imageSupport w.map S ⊆ w.map S := Persist.seed_in m w.image hs
  have eq : imageSupport w.map S = b := by
    ext y
    exact ⟨fun j => (p _ (d j)).mpr ((l _ (d j)).mp j),
      fun j => (l _ (z _ j)).mpr ((p _ (z _ j)).mp j)⟩
  rwa [eq]

theorem direct_onto (j : Z → Z) (X : Z) : Onto X (imageSupport j X) (graphOn X j) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp hp
    exact pair_mem_prod.mpr ⟨hx,mem_range.mpr ⟨⟨_,hx⟩,rfl⟩⟩
  · exact fun _ h => ⟨_,pair_graphOn.mpr ⟨h,rfl⟩,fun _ t => (pair_graphOn.mp t).2⟩
  intro y hy
  obtain ⟨x,rfl⟩ := mem_range.mp hy
  exact ⟨_,x.property,pair_graphOn.mpr ⟨x.property,rfl⟩⟩

theorem direct_mem (m : ModelsZF M) (hx : X ∈ M) (hu : U ∈ M)
    (hf : graphOn X j ∈ M) (f : IsFunc X U (graphOn X j)) :
    imageSupport j X ∈ M ∧ imageSupport j X ⊆ U := by
  have h := direct_onto j X
  have s : imageSupport j X ⊆ U := by
    intro x k
    obtain ⟨i,_,l⟩ := h.2 _ k
    exact (pair_mem_prod.mp (f.1 l)).2
  refine ⟨?_,s⟩
  have eq : imageSupport j X = values X U (graphOn X j) := by
    ext x
    constructor
    · exact fun k => mem_sep.mpr ⟨s k,h.2 _ k⟩
    intro k
    obtain ⟨i,_,l⟩ := (mem_sep.mp k).2
    exact (pair_mem_prod.mp (h.1.1 l)).2
  rw [eq]
  exact values_mem m hx hu hf

theorem push_direct (j : Z → Z) (s : B ⊆ CountableIn M X)
    (r : ∀ a ∈ B, imageSupport j a ∈ A) :
    Pushes (imageSupport j X) (graphOn X j) B A := by
  intro a ha
  have k := (countable_parts (s ha)).2
  refine ⟨_,r _ ha,?_,?_⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := mem_range.mp hy
    exact mem_range.mpr ⟨⟨_,k x.property⟩,rfl⟩
  intro y _
  constructor
  · intro hy
    obtain ⟨x,rfl⟩ := mem_range.mp hy
    exact ⟨_,x.property,pair_graphOn.mpr ⟨k x.property,rfl⟩⟩
  rintro ⟨x,hx,e⟩
  exact mem_range.mpr ⟨⟨_,hx⟩,(pair_graphOn.mp e).2.symm⟩

end
end UniversalDet.Foundations.Poveda
