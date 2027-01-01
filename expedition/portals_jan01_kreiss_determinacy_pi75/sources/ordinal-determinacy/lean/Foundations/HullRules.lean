import Foundations.LiftRich
import Foundations.TableBuild

/-! Finite packages of closure requirements. The same operations
will be used for countable samples and for samples closed under all
internal sequences. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

def Require (M W : Z) (P : Z → Prop) :=
  ∃ R ∈ CountableIn M (ops M W), ∀ H ⊆ W, Closes R W H → P H

namespace Require
variable {P₁ P₂ : Z → Prop} {γ : Type} {T' : Rule3 γ} {v' : γ → Z}

theorem mono (h : Require M W P₁) (s : ∀ H ⊆ W, P₁ H → P₂ H) : Require M W P₂ := by
  obtain ⟨_,i,f⟩ := h
  exact ⟨_,i,fun _ k b => s _ k (f _ k b)⟩

theorem and (m : ModelsZFC M) (h : Require M W P₁) (g : Require M W P₂) :
    Require M W (fun H => P₁ H ∧ P₂ H) := by
  obtain ⟨A,a,s⟩ := h
  obtain ⟨B,b,t⟩ := g
  exact ⟨_,count_binary m a b,fun H i l =>
    ⟨s H i (fun _ e => l _ (mem_union.mpr (.inl e))),
     t H i (fun _ e => l _ (mem_union.mpr (.inr e)))⟩⟩

theorem witnesses [Fintype γ] (m : ModelsZFC M) (w : W ∈ M)
    (c : Described3 T') (v : InModel M v') :
    Require M W (fun H => ∀ x ∈ H, ∀ y ∈ H, (∃ z ∈ W, T' M v' x y z) →
      ∃ z ∈ H, T' M v' x y z) := by
  let L : Rule3 (Option γ) := fun U r x y z =>
    (∃ t ∈ r none, T' U (r ∘ some) x y t) → T' U (r ∘ some) x y z
  have l : Described3 L := by
    intro β f x y z
    unfold L
    apply Expressible.impl
    · apply Expressible.bounded
      exact c (some ∘ f ∘ some) (some x) (some y) none
    exact c (f ∘ some) x y z
  obtain ⟨F,h,u⟩ := binary m w w l (v.cons w) (by
    intro x i y _
    by_cases a : ∃ z ∈ W, T' M v' x y z
    · obtain ⟨_,j,t⟩ := a
      exact ⟨_,j,fun _ => t⟩
    exact ⟨_,i,fun t => (a t).elim⟩)
  have t := book_mem m.1 (m.1.product w w) w
  refine ⟨_,adjoin_countable m.1 t (Fixed.empty_count m.1) h,?_⟩
  intro H s k x i y j b
  have g := (book_iff.mp h).2
  obtain ⟨_,p,_⟩ := g.2 _ (pair_mem_prod.mpr ⟨s i,s j⟩)
  exact ⟨_,k _ (mem_insert _ _) _ i _ j _ (pair_mem_prod.mp (g.1 p)).2 p,
    u _ (s i) _ (s j) _ p b⟩

theorem sample (m : ModelsZFC M) (w : W ∈ M) (h : Require M W P₁)
    (a : A ∈ CountableIn M W) : ∃ H ∈ CountableIn M W, A ⊆ H ∧ P₁ H := by
  obtain ⟨_,r,t⟩ := h
  obtain ⟨_,b,c⟩ := (joint_club m w r).cofinal _ a
  unfold Tower.joint at b
  obtain ⟨i,g⟩ := mem_sep.mp b
  exact ⟨_,i,c,t _ (countable_parts i).2 g⟩

end Require
end
end UniversalDet.Foundations.Hull
