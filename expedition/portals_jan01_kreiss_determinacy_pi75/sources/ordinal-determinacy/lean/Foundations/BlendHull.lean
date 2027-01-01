import Foundations.PovedaApproximate

/-! Two-input hulls. Closure of the operations under composition
lets us write each generated element with just one argument from
each side, including when the right side is a list of fragments. -/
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

def mix (U Γ X Y : Z) :=
  U.sep fun z => ∃ F ∈ Γ, ∃ x ∈ X, ∃ y ∈ Y, Tower.Link F x y z

def Packs (Γ X : Z) :=
  ∀ x ∈ X, ∀ y ∈ X, ∃ z ∈ X, (∃ f ∈ Γ, Tower.Link f z z x) ∧ ∃ g ∈ Γ, Tower.Link g z z y

def Combine (U F A B G : Z) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ a ∈ U, ∀ b ∈ U, ∀ z ∈ U,
  Tower.Link A x y a → Tower.Link B x y b → Tower.Link F a b z → Tower.Link G x y z

structure Algebra (U Γ : Z) : Prop where
  first : ∃ f ∈ Γ, ∀ x ∈ U, ∀ y ∈ U, Tower.Link f x y x
  last : ∃ f ∈ Γ, ∀ x ∈ U, ∀ y ∈ U, Tower.Link f x y y
  compose : ∀ f ∈ Γ, ∀ g ∈ Γ, ∀ h ∈ Γ, ∃ k ∈ Γ, Combine U f g h k

theorem mix_mem (m : ModelsZF M) (hu : U ∈ M) (hr : Γ ∈ M) (hx : X ∈ M) (hy : Y ∈ M) :
    mix U Γ X Y ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ f ∈ v (some 0), ∃ x ∈ v (some 1), ∃ y ∈ v (some 2), Tower.Link f x y (v none)) := by
    iterate 3 apply Expressible.bounded
    apply Tower.link_code
  exact c.sep m hu ![Γ,X,Y] (by intro j; fin_cases j; exact hr; exact hx; exact hy)

theorem mix_sub : mix U Γ X Y ⊆ U := by unfold mix; exact sep_subset

theorem mix_mono (h : X ⊆ A) (k : Y ⊆ B) : mix U Γ X Y ⊆ mix U Γ A B := by
  intro z t
  obtain ⟨u,_,f,_,x,_,y,r⟩ := mem_sep.mp t
  exact mem_sep.mpr ⟨u,_,f,_,h x,_,k y,r⟩

namespace Algebra
variable (l : Algebra U Γ)
include l

theorem contains (s : X ⊆ U) (t : Y ⊆ U) (e : X.Nonempty) (k : Y.Nonempty) :
    X ⊆ mix U Γ X Y ∧ Y ⊆ mix U Γ X Y := by
  obtain ⟨_,a⟩ := e
  obtain ⟨_,b⟩ := k
  obtain ⟨_,f,p⟩ := l.first
  obtain ⟨_,g,q⟩ := l.last
  exact ⟨fun _ r => mem_sep.mpr ⟨s r,_,f,_,r,_,b,p _ (s r) _ (t b)⟩,
    fun _ r => mem_sep.mpr ⟨t r,_,g,_,a,_,r,q _ (s a) _ (t r)⟩⟩

theorem combine (x : a ∈ U) (y : b ∈ U) (f : F ∈ Γ) (p : u ∈ U) (q : v ∈ U)
    (r : z ∈ U) (h : Tower.Link F u v z)
    (i : ∃ G ∈ Γ, Tower.Link G a a u) (j : ∃ G ∈ Γ, Tower.Link G b b v) :
    ∃ G ∈ Γ, Tower.Link G a b z := by
  obtain ⟨_,s,t⟩ := l.first
  obtain ⟨_,d,e⟩ := l.last
  obtain ⟨_,m,n⟩ := i
  obtain ⟨_,o,k⟩ := j
  obtain ⟨_,g,w⟩ := l.compose _ m _ s _ s
  obtain ⟨_,b',a'⟩ := l.compose _ o _ d _ d
  obtain ⟨_,c,h'⟩ := l.compose _ f _ g _ b'
  exact ⟨_,c,h' _ x _ y _ p _ q _ r
    (w _ x _ y _ x _ x _ p (t _ x _ y) (t _ x _ y) n)
    (a' _ x _ y _ y _ y _ q (e _ x _ y) (e _ x _ y) k) h⟩

theorem closes (s : X ⊆ U) (t : Y ⊆ U) (i : Packs Γ X) (j : Packs Γ Y) :
    Tower.Closes Γ U (mix U Γ X Y) := by
  intro f hf a ha b hb z hz k
  obtain ⟨u,_,m,_,x,_,y,h⟩ := mem_sep.mp ha
  obtain ⟨v,_,n,_,x',_,y',h'⟩ := mem_sep.mp hb
  obtain ⟨_,p,r,r'⟩ := i _ x _ x'
  obtain ⟨_,q,d,d'⟩ := j _ y _ y'
  obtain ⟨_,w,e⟩ := l.combine (s p) (t q) m (s x) (t y) u h r d
  obtain ⟨_,w',e'⟩ := l.combine (s p) (t q) n (s x') (t y') v h' r' d'
  obtain ⟨_,g,c⟩ := l.compose _ hf _ w _ w'
  exact mem_sep.mpr ⟨hz,_,g,_,p,_,q,c _ (s p) _ (t q) _ u _ v _ hz e e' k⟩

end Algebra
end
end UniversalDet.Foundations.Blend
