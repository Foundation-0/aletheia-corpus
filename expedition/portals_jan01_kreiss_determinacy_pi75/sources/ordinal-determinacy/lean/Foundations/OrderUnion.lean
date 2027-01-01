import Foundations.OrderSmall

/-! A small union of countable conditions is small. A single
selection graph chooses partial enumerations, including empty sets. -/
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

theorem small_union (m : ModelsZFC M) (k : ModelsZF (rankIn M κ)) (ha : A ∈ M)
    (s : SmallSet M (rankIn M κ) A) (q : ∀ a ∈ A, a ∈ CountableIn M U) :
    SmallSet M (rankIn M κ) (⋃₀ A) := by
  let Y := ⋃₀ A
  let V := ambient M (prod omegaZ Y)
  have w := m.1.omega_mem
  have y := m.1.union _ ha
  have hv := m.1.power _ (m.1.product w y)
  let R := filterPairs (prod A V) (Tower.Partial omegaZ)
  have hr : R ∈ M := by
    apply Tower.table_mem m.1 (m.1.product ha hv) ![omegaZ] (by intro j; fin_cases j; exact w) _
      (fun _ v => Tower.Partial (v (some (some (some 0)))) (v (some none)) (v none))
    · unfold Tower.Partial
      firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  obtain ⟨G,hg,g,d⟩ := Omega.select m ha hv hr (by
    intro X h
    obtain ⟨F,hf,u⟩ := partial_exists m.1 (m.1.trans _ ha h)
      (show X ⊆ Y from fun _ e => mem_sUnion.mpr ⟨_,h,e⟩) (lists_of_count m.1 (q X h))
    exact ⟨_,hf,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,hf⟩,u⟩⟩)
  let B := filterPairs (prod (prod A omegaZ) Y) fun p x =>
    ∃ X ∈ A, ∃ i ∈ omegaZ, p = pair X i ∧ x ∈ X ∧ ∃ f ∈ V, pair X f ∈ G ∧ pair i x ∈ f
  have hb : B ∈ M := by
    let r := fun j : Fin 4 => some (some (some j))
    have e : InModel M ![A,omegaZ,V,G] := by intro j; fin_cases j; exact ha; exact w; exact hv; exact hg
    apply Tower.table_mem m.1 (m.1.product (m.1.product ha w) y) _ e _
      (fun _ v => ∃ X ∈ v (r 0), ∃ i ∈ v (r 1), v (some none) = pair X i ∧ v none ∈ X ∧
        ∃ f ∈ v (r 2), pair X f ∈ v (r 3) ∧ pair i (v none) ∈ f)
    · firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  have o := small_list m.1 k w k.omega_mem (Limit.Packing.Lists.idle m.1 w)
  obtain ⟨I,i,F,h,f,t⟩ := small_prod m.1 k ha w s o
  have a : Limit.Packing.Lists M I (prod A omegaZ) := ⟨_,h,isFunc_unique f,t⟩
  refine small_list m.1 k y i (a.chain ⟨B,hb,?_,?_⟩ m.1 (low i) (m.1.product ha w) y)
  · intro p x z j l
    obtain ⟨_,_,_,_,e,rfl,u,_,_,r,b⟩ := pair_filterPairs.mp j
    obtain ⟨_,_,_,_,_,eq,v,_,_,r',b'⟩ := pair_filterPairs.mp l
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    obtain rfl := isFunc_unique g r r'
    exact (pair_filterPairs.mp (d r)).2.1 _ e _ u _ v b b'
  intro x hx
  obtain ⟨_,j,u⟩ := mem_sUnion.mp hx
  obtain ⟨_,r,_⟩ := g.2 _ j
  obtain ⟨_,l,b⟩ := (pair_filterPairs.mp (d r)).2.2 _ u
  have p := pair_mem_prod.mpr ⟨j,l⟩
  exact ⟨_,p,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p,hx⟩,
    _,j,_,l,rfl,u,_,(pair_mem_prod.mp (g.1 r)).2,r,b⟩⟩

end
end UniversalDet.Foundations.OrderTest
