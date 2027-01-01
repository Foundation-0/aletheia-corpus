import Foundations.BlendCount

/-! Choose the operations by taking one countable sample closed
under a finite list of rules on the space of all operations. -/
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

theorem value (h : F ∈ ops M U) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ z ∈ U, Tower.Link F x y z := by
  have t := (book_iff.mp h).2
  obtain ⟨_,k,_⟩ := t.2 _ (pair_mem_prod.mpr ⟨hx,hy⟩)
  exact ⟨_,(pair_mem_prod.mp (t.1 k)).2,k⟩

structure Room (M U W : Z) : Prop where
  model : ModelsZFC M
  ground : U ∈ M
  member : W ∈ M
  sub : U ⊆ W
  rules : ops M U ⊆ W
  pairs : prod (ops M U) (ops M U) ⊆ W

theorem room (m : ModelsZFC M) (hu : U ∈ M) : ∃ W, Room M U W := by
  have h := book_mem m.1 (m.1.product hu hu) hu
  exact ⟨_,m,hu,m.1.un hu (m.1.un h (m.1.product h h)),fun _ i => mem_union.mpr (.inl i),
    fun _ i => mem_union.mpr (.inr (mem_union.mpr (.inl i))),
    fun _ i => mem_union.mpr (.inr (mem_union.mpr (.inr i)))⟩

def possible (M U a : Z) (p : Z → Prop) := ∃ f ∈ a ∩ ops M U, p f

namespace Room
variable (ρ : Room M U W)
include ρ

theorem ops_mem : ops M U ∈ M := book_mem ρ.model.1 (ρ.model.1.product ρ.ground ρ.ground) ρ.ground

theorem single {p : Z → Prop} (h : ∃ f ∈ ops M U, p f) :
    HoldsClub M W (fun a => possible M U a p) := by
  obtain ⟨_,i,j⟩ := h
  exact (contains_on ρ.model ρ.member (ρ.rules i)).mono
    fun _ _ k => ⟨_,mem_inter.mpr ⟨k,i⟩,j⟩

theorem select {γ : Type} [Fintype γ] {T : Rule3 γ} {v : γ → Z}
    (c : Described3 T) (h : InModel M v) :
    HoldsClub M W (fun a => ∀ x ∈ a, ∀ y ∈ a, (∃ f ∈ ops M U, T M v x y f) →
      possible M U a (T M v x y)) := by
  let L : Rule3 (Option γ) := fun M v x y z =>
    (∃ f ∈ v none, T M (v ∘ some) x y f) → z ∈ v none ∧ T M (v ∘ some) x y z
  have l : Described3 L := by
    intro β f x y z
    unfold L
    apply Expressible.impl
    · apply Expressible.bounded
      exact c (some ∘ f ∘ some) (some x) (some y) none
    apply Expressible.conj (by firstOrder)
    exact c (f ∘ some) x y z
  have y := answer_club ρ.model ρ.member l (h.cons ρ.ops_mem) (by
    intro x hx y _
    by_cases a : ∃ f ∈ ops M U, T M v x y f
    · obtain ⟨_,b,e⟩ := a
      exact ⟨_,ρ.rules b,fun _ => ⟨b,e⟩⟩
    exact ⟨_,hx,fun b => (a b).elim⟩)
  apply y.mono
  intro a _ w x i y j b
  obtain ⟨_,o,q⟩ := w _ i _ j
  obtain ⟨s,t⟩ := q b
  exact ⟨_,mem_inter.mpr ⟨o,s⟩,t⟩

theorem paired : HoldsClub M W (fun a => ∀ f ∈ a ∩ ops M U,
    ∀ g ∈ a ∩ ops M U, pair f g ∈ a) := by
  let T : Rule3 (Fin 1) := fun _ v x y z => x ∈ v 0 → y ∈ v 0 → z = pair x y
  have c : Described3 T := by intro β v x y z; unfold T; firstOrder
  have h : InModel M (fun _ : Fin 1 => ops M U) := fun _ => ρ.ops_mem
  have q := answer_club ρ.model ρ.member c h (by
    intro x hx y _
    by_cases l : x ∈ ops M U ∧ y ∈ ops M U
    · exact ⟨_,ρ.pairs (pair_mem_prod.mpr l),fun _ _ => rfl⟩
    exact ⟨_,hx,fun a b => (l ⟨a,b⟩).elim⟩)
  apply q.mono
  intro a _ e f x g y
  obtain ⟨_,l,p⟩ := e _ (mem_inter.mp x).1 _ (mem_inter.mp y).1
  exact p (mem_inter.mp x).2 (mem_inter.mp y).2 ▸ l

end Room
end
end UniversalDet.Foundations.Blend
