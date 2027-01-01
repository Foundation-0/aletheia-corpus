import Foundations.OrderLabels

/-! A first-order test for the order type of the union below X
to exceed a. The forcing language uses only three names. -/
namespace UniversalDet.Foundations.OrderTest
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}
open Blend
variable {β' ξ : Ord}
open Foundation

def Event (M H a X : Z) :=
  ∃ S ∈ M, (∀ x ∈ S, x ∈ X ∧ ∃ p ∈ H, x ∈ p) ∧
    (∀ x ∈ X, (∃ p ∈ H, x ∈ p) → x ∈ S) ∧
    ∃ R ∈ M, (∀ p ∈ R, ∃ y ∈ S, ∃ x ∈ S, p = pair y x ∧ x ∈ y) ∧
      (∀ y ∈ S, ∀ x ∈ S, x ∈ y → pair y x ∈ R) ∧ ∃ y ∈ S, Foundation.Label M S R y a

theorem event_code : Expressible (fun W (v : Fin 3 → Z) => Event W (v 0) (v 1) (v 2)) := by
  unfold Event Foundation.Label Foundation.Labels
  firstOrder

def sentence : Form (Fin 3) := Classical.choose event_code

theorem event_iff (m : ModelsZF M) (h : H ∈ M) (x : X ∈ M) :
    Event M H a X ↔ Appears M ((⋃₀ H) ∩ X) a := by
  constructor
  · rintro ⟨S,_,l,r,R,_,p,q,t⟩
    have e : S = (⋃₀ H) ∩ X := by
      ext y
      exact ⟨fun i => mem_inter.mpr ⟨mem_sUnion.mpr (l _ i).2,(l _ i).1⟩,
        fun i => r _ (mem_inter.mp i).2 (mem_sUnion.mp (mem_inter.mp i).1)⟩
    have d : R = children S := by
      ext z
      constructor
      · intro i
        obtain ⟨_,u,_,v,rfl,w⟩ := p _ i
        exact edge u v w
      intro i
      have sub : children S ⊆ prod S S := by unfold children filterPairs; exact sep_subset
      obtain ⟨_,u,_,v,rfl⟩ := mem_prod.mp (sub i)
      exact q _ u _ v (pair_filterPairs.mp i).2
    subst R S
    exact t
  have u := m.intersection (m.union _ h) x
  refine fun t => ⟨_,u,fun _ i => ⟨(mem_inter.mp i).2,mem_sUnion.mp (mem_inter.mp i).1⟩,
    fun _ i j => mem_inter.mpr ⟨mem_sUnion.mpr j,i⟩,_,children_mem m u,?_,fun _ i _ j => edge i j,t⟩
  intro z i
  have sub : children ((⋃₀ H) ∩ X) ⊆ prod ((⋃₀ H) ∩ X) ((⋃₀ H) ∩ X) := by
    unfold children filterPairs
    exact sep_subset
  obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp (sub i)
  exact ⟨_,a,_,b,rfl,(pair_filterPairs.mp i).2⟩

theorem event_mono (m : ModelsZF M) (v : ModelsZF V) (h : H ∈ M) (g : G ∈ V)
    (t : ⋃₀ H ⊆ ⋃₀ G) (i : X ∈ M) (j : X ∈ V) (o : X.IsOrdinal) (l : a ∈ M)
    (u : Event M H a X) : Event V G a X := by
  apply (event_iff v g j).mpr
  exact appears_mono m v (v.intersection (v.union _ g) j)
    (fun _ e => mem_inter.mpr ⟨t (mem_inter.mp e).1,(mem_inter.mp e).2⟩)
    (fun _ e => o.mem (mem_inter.mp e).2) l ((event_iff m h i).mp u)

theorem event_image (m : ModelsZF M) (j : Image M) (v : ModelsZF V)
    (hu : U ∈ M) (hx : X ∈ M) (l : X ⊆ U) (t : X.IsTransitive)
    (i : j.map X ∈ V) (h : H ∈ V) (e : ⋃₀ H = imageSupport j.map U) (r : a ∈ V) :
    Event V H a (j.map X) ↔ a ∈ X := by
  have f : (⋃₀ H) ∩ j.map X = imageSupport j.map X :=
    by rw [e,← Persist.seed_part m j hx hu l]
  have u := v.intersection (v.union _ h) i
  rw [f] at u
  rw [event_iff v h i,f]
  exact appears_image m j hx t v u r

end
end UniversalDet.Foundations.OrderTest
