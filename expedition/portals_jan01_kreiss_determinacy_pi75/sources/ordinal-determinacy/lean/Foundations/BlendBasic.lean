import Foundations.BlendCompose

/-! Include pairing, partial function evaluation, and the two
coordinate maps among the operations. -/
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

def Realizes (U F : Z) (p : Z → Z → Z → Prop) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Tower.Link F x y z → p x y z

theorem Room.operation (ρ : Room M U W) {γ : Type} [Fintype γ] {T : Rule3 γ} {w : γ → Z}
    (c : Described3 T) (h : InModel M w)
    (t : ∀ x ∈ U, ∀ y ∈ U, ∃ z ∈ U, T M w x y z) :
    HoldsClub M W (fun a => possible M U a (fun f => Realizes U f (T M w))) := by
  obtain ⟨_,k,q⟩ := binary ρ.model ρ.ground ρ.ground c h t
  exact ρ.single ⟨_,k,fun _ i _ j _ _ e => q _ i _ j _ e⟩

def Initial (U Γ : Z) :=
  ∀ X : Z, X ⊆ U → (∅ : Z) ∈ X → Tower.Closes Γ U X → Basic U X ∧ Packs Γ X

theorem Room.initial (ρ : Room M U W) (u : Levels M U) :
    HoldsClub M W (fun a => Initial U (a ∩ ops M U)) := by
  let T : Rule3 (Fin 1) := fun _ _ x y z => z = pair x y
  let E : Rule3 (Fin 1) := fun _ v f x z => (∃ y ∈ v 0, pair x y ∈ f) → pair x z ∈ f
  let L : Rule3 (Fin 1) := fun _ v t _ z => ∀ x ∈ v 0, ∀ y ∈ v 0, t = pair x y → z = x
  let R : Rule3 (Fin 1) := fun _ v t _ z => ∀ x ∈ v 0, ∀ y ∈ v 0, t = pair x y → z = y
  have h : InModel M (fun _ : Fin 1 => U) := fun _ => ρ.ground
  have p := ρ.operation (T := T) (by intro β r x y z; unfold T; firstOrder) h
    (fun _ x _ y => ⟨_,u.pairing (pair_mem_prod.mpr ⟨x,y⟩),rfl⟩)
  have e := ρ.operation (T := E) (by intro β r x y z; unfold E; firstOrder) h (by
    intro f _ x hx
    by_cases k : ∃ y ∈ U, pair x y ∈ f
    · obtain ⟨_,i,j⟩ := k
      exact ⟨_,i,fun _ => j⟩
    exact ⟨_,hx,fun l => (k l).elim⟩)
  have l := ρ.operation (T := L) (by intro β r x y z; unfold L; firstOrder) h (by
    intro t i _ _
    by_cases k : ∃ x ∈ U, ∃ y ∈ U, t = pair x y
    · obtain ⟨_,a,_,_,rfl⟩ := k
      exact ⟨_,a,fun _ _ _ _ q => (pair_inj.mp q).1⟩
    exact ⟨_,i,fun _ a _ b q => (k ⟨_,a,_,b,q⟩).elim⟩)
  have r := ρ.operation (T := R) (by intro β r x y z; unfold R; firstOrder) h (by
    intro t i _ _
    by_cases k : ∃ x ∈ U, ∃ y ∈ U, t = pair x y
    · obtain ⟨_,_,_,a,rfl⟩ := k
      exact ⟨_,a,fun _ _ _ _ q => (pair_inj.mp q).2⟩
    exact ⟨_,i,fun _ a _ b q => (k ⟨_,a,_,b,q⟩).elim⟩)
  have m := ρ.model
  have w := ρ.member
  apply (p.and m w (e.and m w (l.and m w r))).mono
  rintro a _ ⟨⟨_,i,ip⟩,⟨_,j,je⟩,⟨_,b,bl⟩,_,c,cr⟩ X s x k
  have pair' : ∀ x ∈ X, ∀ y ∈ X, pair x y ∈ X := by
    intro x hx y hy
    obtain ⟨z,t,q⟩ := value (mem_inter.mp i).2 (s hx) (s hy)
    exact (show z = pair x y from ip _ (s hx) _ (s hy) _ t q) ▸ k _ i _ hx _ hy _ t q
  refine ⟨⟨x,pair',?_⟩,?_⟩
  · intro f hf x hx y hy v g
    obtain ⟨_,t,q⟩ := value (mem_inter.mp j).2 (s hf) (s hx)
    exact g _ t (je _ (s hf) _ (s hx) _ t q ⟨_,hy,v⟩) ▸ k _ j _ hf _ hx _ t q
  intro x hx y hy
  have t := pair' _ hx _ hy
  obtain ⟨_,p,q⟩ := value (mem_inter.mp b).2 (s t) (s t)
  obtain ⟨_,z,f⟩ := value (mem_inter.mp c).2 (s t) (s t)
  exact ⟨_,t,⟨_,b,bl _ (s t) _ (s t) _ p q _ (s hx) _ (s hy) rfl ▸ q⟩,
    _,c,cr _ (s t) _ (s t) _ z f _ (s hx) _ (s hy) rfl ▸ f⟩

end
end UniversalDet.Foundations.Blend
