import Foundations.BlendUniform

/-! Restrict to the ground conditions covered by a member of the
filter. This description is also useful without a separate assumption
about countable sequences. -/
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

def covered (P H : Z) := P.sep fun x => ∃ y ∈ H, ∀ a ∈ x, a ∈ y

theorem covered_mem (m : ModelsZF M) (p : P ∈ M) (h : H ∈ M) : covered P H ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ y ∈ v (some 0), ∀ a ∈ v none, a ∈ y) := by firstOrder
  exact c.sep m p (fun _ => H) (fun _ => h)

theorem covered_sub : covered P H ⊆ P := by unfold covered; exact sep_subset

theorem covered_iff : X ∈ covered P H ↔ X ∈ P ∧ ∃ Y ∈ H, X ⊆ Y := by
  exact ⟨fun i => by
    obtain ⟨a,_,b,c⟩ := mem_sep.mp i
    exact ⟨a,_,b,fun _ l => c _ l⟩,fun ⟨a,_,b,c⟩ => mem_sep.mpr ⟨a,_,b,fun _ l => c l⟩⟩

theorem dense (m : ModelsZF M) (k : K ∈ M) (p : P ∈ M) (a : Amalgamates K P)
    (h : Generic M P (endSteps K P) H)
    (d : D ∈ M) (e : ∀ q ∈ P, ∃ r ∈ D, relates (endSteps K P) r q) (x : X ∈ covered P H) :
    ∃ Y ∈ covered P H, Y ∈ D ∧ EndExtends K X Y := by
  obtain ⟨u,Y,v,w⟩ := covered_iff.mp x
  let E := P.sep fun Z' => ∃ B ∈ D, B ∈ P ∧ EndExtends K X B ∧ ∀ z ∈ B, z ∈ Z'
  have b := step_base m k p
  have i : E ∈ M := by
    have c : Expressible (fun _ (v : Option (Fin 4) → Z) =>
        ∃ B ∈ v (some 0), B ∈ v (some 1) ∧ EndExtends (v (some 2)) (v (some 3)) B ∧
          ∀ z ∈ B, z ∈ v none) := by unfold EndExtends; firstOrder
    exact c.sep m p ![D,P,K,X] (by intro j; fin_cases j; exact d; exact p; exact k; exact b.point u)
  obtain ⟨Z',l,t⟩ := b.meet h i (by
    intro q j
    obtain ⟨r,o,g,f⟩ := h.directed _ j _ v
    have hr := h.cond _ o
    obtain ⟨_,n,s,z⟩ := a _ u _ hr (fun _ l => (end_step.mp f).2.2.1 _ (w l))
    obtain ⟨_,l,m⟩ := e _ n
    obtain ⟨y,_,t⟩ := end_step.mp m
    obtain ⟨_,b',d',w'⟩ := z _ y t
    exact ⟨_,mem_sep.mpr ⟨b',_,l,y,s.trans t,w'⟩,b.chain (end_step.mpr ⟨b',hr,d'⟩) g⟩)
  obtain ⟨_,_,q,r,s,n⟩ := mem_sep.mp t
  exact ⟨_,mem_sep.mpr ⟨r,_,l,n⟩,q,s⟩

theorem restrict_generic (m : ModelsZF M) (v : ModelsZF V) (sub : M ⊆ V)
    (k : K ∈ M) (p : P ∈ M) (a : Amalgamates K P)
    (h : Generic M P (endSteps K P) H) (i : H ∈ V)
    (l : Generic V (covered P H) (endSteps K (covered P H)) G) :
    Generic M P (endSteps K P) G ∧ ⋃₀ G ⊆ ⋃₀ H := by
  have b := step_base v (sub k) (covered_mem v (sub p) i)
  have t {x y} (r : relates (endSteps K (covered P H)) x y) :
      relates (endSteps K P) x y := by
    obtain ⟨u,j,w⟩ := end_step.mp r
    exact end_step.mpr ⟨covered_sub u,covered_sub j,w⟩
  refine ⟨⟨l.nonempty,fun _ j => covered_sub (l.cond _ j),?_,?_,?_⟩,?_⟩
  · intro x j y u r
    obtain ⟨_,_,w,s⟩ := covered_iff.mp (l.cond _ j)
    have e := (end_step.mp r).2.2
    have q : y ∈ covered P H := covered_iff.mpr ⟨u,_,w,fun _ k => s (e.1 _ k)⟩
    exact l.upward _ j _ q (end_step.mpr ⟨l.cond _ j,q,e⟩)
  · intro x j y u
    obtain ⟨_,r,o,q⟩ := l.directed _ j _ u
    exact ⟨_,r,t o,t q⟩
  · intro D d e
    exact b.meet l (sub d) (by
      intro x j
      obtain ⟨_,w,r,q⟩ := dense m k p a h d e.2.1 (l.cond _ j)
      exact ⟨_,r,end_step.mpr ⟨w,l.cond _ j,q⟩⟩)
  intro z hz
  obtain ⟨_,q,r⟩ := mem_sUnion.mp hz
  obtain ⟨_,_,u,w⟩ := covered_iff.mp (l.cond _ q)
  exact mem_sUnion.mpr ⟨_,u,w r⟩

end
end UniversalDet.Foundations.OrderTest
