import Foundations.BlendPieces

/-! A single ground graph evaluates every operation with its
second argument given by the indicated fragment. -/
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

def Entry (Ω J R U D p z : Z) :=
  ∃ i ∈ prod R U, ∃ σ ∈ D, ∃ a ∈ R, ∃ x ∈ U, ∃ f ∈ Ω, ∃ t ∈ J, ∃ v ∈ U,
    p = pair i σ ∧ i = pair a x ∧ a = pair f t ∧ Slice σ t v ∧ Tower.Link f x v z

theorem entries (m : ModelsZF M) (c : Cuts M U J) :
    ∃ F ∈ M, UniqueValues F ∧
    ∀ f ∈ ops M U, ∀ t ∈ J, ∀ x ∈ U, ∀ σ ∈ M, σ ⊆ U → ∀ z ∈ U,
      Tower.Link f x (σ ∩ t) z → Tower.Link F (pair (pair f t) x) σ z := by
  let Ω := ops M U
  let R := prod Ω J
  let I := prod R U
  let D := ambient M U
  let F := filterPairs (prod (prod I D) U) (Entry Ω J R U D)
  have hu := c.levels.member
  have ho : Ω ∈ M := book_mem m (m.product hu hu) hu
  have hj := (countable_parts c.count).1
  have hr := m.product ho hj
  have hi := m.product hr hu
  have hd := m.power _ hu
  have h : F ∈ M := by
    let k := fun i : Fin 6 => some (some (some i))
    apply Tower.table_mem m (m.product (m.product hi hd) hu) ![Ω,J,R,U,D,I] (by
      intro j; fin_cases j; exact ho; exact hj; exact hr; exact hu; exact hd; exact hi) _
      (fun _ w =>
        ∃ i ∈ w (k 5), ∃ σ ∈ w (k 4), ∃ a ∈ w (k 2), ∃ x ∈ w (k 3),
        ∃ f ∈ w (k 0), ∃ t ∈ w (k 1), ∃ v ∈ w (k 3),
        w (some none) = pair i σ ∧ i = pair a x ∧ a = pair f t ∧
          Slice σ t v ∧ Tower.Link f x v (w none))
    · iterate 7 apply Expressible.bounded
      iterate 3 apply Expressible.conj (by firstOrder)
      apply Expressible.conj (slice_code _ _ _)
      apply Tower.link_code
    exact fun _ _ _ _ _ _ => Iff.rfl
  refine ⟨_,h,?_,?_⟩
  · intro p z y a b
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,_,_,_,_,rfl,rfl,rfl,i,l⟩ := pair_filterPairs.mp a
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,j,k,s,q⟩ := pair_filterPairs.mp b
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp j
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    rw [slice_iff.mp i] at l
    rw [slice_iff.mp s] at q
    exact isFunc_unique (book_iff.mp hf).2 l q
  intro f hf t ht x hx σ hs sub z hz l
  have a := pair_mem_prod.mpr ⟨hf,ht⟩
  have b := pair_mem_prod.mpr ⟨a,hx⟩
  have d : σ ∈ D := mem_inter.mpr ⟨mem_powerset.mpr sub,hs⟩
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨b,d⟩,hz⟩,
    _,b,_,d,_,a,_,hx,_,hf,_,ht,_,c.inter _ hs _ ht,rfl,rfl,rfl,slice_iff.mpr rfl,l⟩

end
end UniversalDet.Foundations.Blend
