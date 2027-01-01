import Foundations.BlendCode

/-! Closure of the sample under finding the container and decoding a
relation. The enumeration itself need not belong to the sample. -/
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

def Containers (M K U Γ D : Z) :=
  ∀ X ∈ conditions M U Γ, ∀ u ∈ X, ∀ B ∈ K, ∀ e ∈ M, Lookup M D u B e → B ∈ X

theorem Room.containers (ρ : Room M U W) (hk : K ∈ M) (s : K ⊆ U)
    (d : Catalog M K U D) : HoldsClub M W (fun a => Containers M K U (a ∩ ops M U) D) := by
  let T : Rule3 (Fin 2) := fun W v u _ z =>
    ∀ B ∈ v 0, ∀ e ∈ W, Lookup W (v 1) u B e → B = z
  have c : Described3 T := by intro β r x y z; unfold T Lookup; firstOrder
  have h : InModel M ![K,D] := by intro j; fin_cases j; exact hk; exact d.member
  apply (ρ.operation c h (by
    intro u i _ _
    by_cases w : ∃ B ∈ K, ∃ e ∈ M, Lookup M D u B e
    · obtain ⟨_,j,_,_,l⟩ := w
      exact ⟨_,s j,fun _ _ _ _ k => (lookup_unique d k l).1⟩
    exact ⟨_,i,fun _ j _ k l => (w ⟨_,j,_,k,l⟩).elim⟩)).mono
  rintro a _ ⟨_,j,q⟩ X x u i B b e k l
  have t := inside x i
  obtain ⟨_,r,v⟩ := value (mem_inter.mp j).2 t t
  exact (q _ t _ t _ r v _ b _ k l).symm ▸ (parts x).2.2 _ j _ i _ i _ r v

def Answer (M K U D u p x : Z) :=
  ∃ B ∈ K, ∃ e ∈ M, ∃ y ∈ U, ∃ C ∈ K, Lookup M D u B e ∧ p = pair y C ∧
    x ∈ u ∧ Outputs K e C y x

def Decodes (M K U Γ D : Z) :=
  ∀ X ∈ conditions M U Γ, ∀ u ∈ X, ∀ p ∈ X, (∃ x ∈ U, Answer M K U D u p x) →
    ∃ x ∈ X, Answer M K U D u p x

theorem Room.decodes (ρ : Room M U W) (hk : K ∈ M) (d : Catalog M K U D) :
    HoldsClub M W (fun a => Decodes M K U (a ∩ ops M U) D) := by
  let T : Rule3 (Fin 3) := fun W v u p x =>
    (∃ y ∈ v 1, Answer W (v 0) (v 1) (v 2) u p y) → Answer W (v 0) (v 1) (v 2) u p x
  have c : Described3 T := by intro β r x y z; unfold T Answer Outputs Lookup; firstOrder
  have h : InModel M ![K,U,D] := by
    intro j; fin_cases j; exact hk; exact ρ.ground; exact d.member
  apply (ρ.operation c h (by
    intro u i p _
    by_cases w : ∃ x ∈ U, Answer M K U D u p x
    · obtain ⟨_,j,l⟩ := w
      exact ⟨_,j,fun _ => l⟩
    exact ⟨_,i,fun l => (w l).elim⟩)).mono
  rintro a _ ⟨_,j,q⟩ X x u i p l r
  have t := inside x
  obtain ⟨_,h,v⟩ := value (mem_inter.mp j).2 (t i) (t l)
  exact ⟨_,(parts x).2.2 _ j _ i _ l _ h v,q _ (t i) _ (t l) _ h v r⟩

theorem decoded (b : Basis M U Γ) (d : Catalog M K U D) (k : K.IsTransitive)
    (l : Lookup M D u B E) (hb : B ∈ K) (he : E ∈ M) (hc : C ∈ K) (h : Decodes M K U Γ D)
    (w : X ∈ conditions M U Γ) (i : u ∈ X) (j : C ∈ X) (r : y ∈ X)
    (c : Encodes U K E F z C) (s : u ⊆ U) (m : y ∈ u) (n : x ∈ u)
    (f : F ∈ Γ) (q : Tower.Link F y z x) : x ∈ X := by
  have p := (b.basic w).1.2.1 _ r _ j
  obtain ⟨x',a,_,_,_,_,_,_,_,_,t,e,g,o⟩ := h _ w _ i _ p
    ⟨_,s n,_,hb,_,he,_,inside w r,_,hc,l,rfl,n,(decode_iff k d l c s m n).mpr q⟩
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := lookup_unique d l t
  have l' := (decode_iff k d l c s m g).mp o
  exact isFunc_unique (book_iff.mp ((countable_parts b.count).2 f)).2 l' q ▸ a

end
end UniversalDet.Foundations.Blend
