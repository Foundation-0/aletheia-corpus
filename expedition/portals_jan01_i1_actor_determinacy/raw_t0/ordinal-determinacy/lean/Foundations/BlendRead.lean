import Foundations.BlendTable

/-! A condition recovers a prediction from the parameters it
already contains. -/
namespace UniversalDet.Foundations.Blend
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

def Reads (U Γ J L : Z) :=
  ∀ f ∈ Γ, ∀ t ∈ J, ∃ g ∈ Γ, ∀ x ∈ U, ∀ z ∈ U, Tower.Link L (pair f t) x z → Tower.Link g x x z

theorem Room.reads (ρ : Room M U W) (c : Cuts M U J) (hl : L ∈ M) (unique : UniqueValues L) :
    HoldsClub M W (fun a => J ⊆ a → Reads U (a ∩ ops M U) J L) := by
  let B : Rule3 (Fin 3) := fun _ v x _ y =>
    ∀ z ∈ v 0, Tower.Link (v 1) (v 2) x z → y = z
  let D := prod (ops M U) J
  let R : Rule3 (Fin 3) := fun _ v f t g =>
    ∀ p ∈ v 2, p = pair f t → ∀ x ∈ v 0, ∀ z ∈ v 0,
      Tower.Link (v 1) p x z → Tower.Link g x x z
  have e : Described3 B := by
    intro β r x y z
    unfold B
    apply Expressible.boundedAll
    apply Expressible.impl (Tower.link_code _ _ _ _)
    firstOrder
  have d : Described3 R := by
    intro β r x y z
    unfold R
    apply Expressible.boundedAll
    apply Expressible.impl (by firstOrder)
    iterate 2 apply Expressible.boundedAll
    apply Expressible.impl (Tower.link_code _ _ _ _)
    apply Tower.link_code
  have m := ρ.model
  have u := ρ.ground
  have hd : D ∈ M := m.1.product ρ.ops_mem (countable_parts c.count).1
  have h : InModel M ![U,L,D] := by intro j; fin_cases j; exact u; exact hl; exact hd
  apply (ρ.select d h).mono
  intro a _ q s f hf t ht
  have p : pair f t ∈ D := pair_mem_prod.mpr ⟨(mem_inter.mp hf).2,ht⟩
  have k : InModel M ![U,L,pair f t] := by
    intro j; fin_cases j; exact u; exact hl; exact m.1.trans _ hd p
  obtain ⟨g,l,r⟩ := binary m u u e k (by
    intro x hx y _
    by_cases w : ∃ z ∈ U, Tower.Link L (pair f t) x z
    · obtain ⟨_,i,b⟩ := w
      exact ⟨_,i,fun _ _ j => unique b j⟩
    exact ⟨_,hx,fun _ i j => (w ⟨_,i,j⟩).elim⟩)
  obtain ⟨_,b,o⟩ := q _ (mem_inter.mp hf).1 _ (s ht) (by
    refine ⟨g,l,?_⟩
    rintro _ _ rfl x hx z hz i
    obtain ⟨_,_,j⟩ := value l hx hx
    exact r _ hx _ hx _ j z hz i ▸ j)
  exact ⟨_,b,o _ p rfl⟩

def Accurate (Γ J L X σ : Z) :=
  ∀ f ∈ Γ, ∀ t ∈ J, ∀ x ∈ X, ∀ z ∈ σ,
    Tower.Link f x (σ ∩ t) z → Tower.Link L (pair f t) x z

theorem recover (h : X ∈ conditions M U Γ) (r : Reads U Γ J L)
    (a : Accurate Γ J L X σ) :
    ∀ z ∈ mix U Γ X (pieces U J σ), z ∈ σ → z ∈ X := by
  intro z hz i
  obtain ⟨u,_,f,_,x,_,y,b⟩ := mem_sep.mp hz
  obtain ⟨_,_,t,j⟩ := mem_sep.mp y
  rw [slice_iff.mp j] at b
  obtain ⟨_,g,k⟩ := r _ f _ t
  exact (parts h).2.2 _ g _ x _ x _ u (k _ (inside h x) _ u (a _ f _ t _ x _ i b))

end
end UniversalDet.Foundations.Blend
