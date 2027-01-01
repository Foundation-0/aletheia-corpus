import Foundations.TowerLists

/-! Countable unions inside the transitive ZFC model. The witnesses
for the enumerations need only be separately available in that model. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Limit.Packing

theorem lists_union (m : ModelsZFC M) (ha : A ∈ M) (l : Lists M omegaZ A)
    (k : ∀ X ∈ A, Lists M omegaZ X) : Lists M omegaZ (⋃₀ A) := by
  let Y := ⋃₀ A
  let V := (prod omegaZ Y).powerset ∩ M
  have w := m.1.omega_mem
  have hy : Y ∈ M := m.1.union _ ha
  have hv := m.1.power _ (m.1.product w hy)
  let R := filterPairs (prod A V) (Partial omegaZ)
  have hr : R ∈ M := by
    let f := fun (j : Fin 1) => some (some (some j))
    apply table_mem m.1 (m.1.product ha hv) (fun _ : Fin 1 => omegaZ) (fun _ => w) _
      (fun _ v => Partial (v (f 0)) (v (some none)) (v none))
    · unfold Partial
      firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  obtain ⟨G,hg,g,d⟩ := Omega.select m ha hv hr (by
    intro X h
    obtain ⟨F,hf,u⟩ := partial_exists m.1 (m.1.trans _ ha h)
      (show X ⊆ Y from fun _ e => mem_sUnion.mpr ⟨_,h,e⟩) (k X h)
    exact ⟨_,hf,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,hf⟩,u⟩⟩)
  obtain ⟨H,hh,u,c⟩ := l
  let D := prod omegaZ omegaZ
  have hd : D ∈ M := m.1.product w w
  let B := filterPairs (prod D Y) fun p x =>
    ∃ i ∈ omegaZ, ∃ j ∈ omegaZ, p = pair i j ∧
      ∃ X ∈ A, pair i X ∈ H ∧ x ∈ X ∧ ∃ F ∈ V, pair X F ∈ G ∧ pair j x ∈ F
  have hb : B ∈ M := by
    let f := fun (j : Fin 5) => some (some (some j))
    have e : InModel M ![omegaZ,A,H,V,G] := by
      intro i; fin_cases i; exact w; exact ha; exact hh; exact hv; exact hg
    apply table_mem m.1 (m.1.product hd hy) _ e _
      (fun _ v => ∃ i ∈ v (f 0), ∃ j ∈ v (f 0), v (some none) = pair i j ∧
        ∃ X ∈ v (f 1), pair i X ∈ v (f 2) ∧ v none ∈ X ∧
          ∃ F ∈ v (f 3), pair X F ∈ v (f 4) ∧ pair j (v none) ∈ F)
    · firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  apply (Limit.Packing.square m.1 w le_rfl).chain _ m.1 w hd hy
  refine ⟨_,hb,?_,?_⟩
  · intro p x y e e'
    obtain ⟨_,i,_,j,hj,rfl,X,_,t,hx,F,_,r,s⟩ := pair_filterPairs.mp e
    obtain ⟨_,i',_,j',_,eq,X',_,t',hy',F',_,r',s'⟩ := pair_filterPairs.mp e'
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    obtain rfl := u t t'
    obtain rfl := isFunc_unique g r r'
    exact (pair_filterPairs.mp (d r)).2.1 _ hj _ hx _ hy' s s'
  intro x hx
  obtain ⟨X,h,tx⟩ := mem_sUnion.mp hx
  obtain ⟨i,hi,t⟩ := c _ h
  obtain ⟨F,r,_⟩ := g.2 _ h
  obtain ⟨j,hj,s⟩ := (pair_filterPairs.mp (d r)).2.2 _ tx
  have e := pair_mem_prod.mpr ⟨hi,hj⟩
  exact ⟨_,e,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,hx⟩,
    _,hi,_,hj,rfl,_,h,t,tx,_,(pair_mem_prod.mp (g.1 r)).2,r,s⟩⟩

theorem count_union (m : ModelsZFC M) (ha : A ∈ M) (l : Lists M omegaZ A)
    (h : ∀ a ∈ A, a ∈ CountableIn M X) : ⋃₀ A ∈ CountableIn M X := by
  refine count_of_lists m.1 (m.1.union _ ha) ?_
    (lists_union m ha l (fun _ e => lists_of_count m.1 (h _ e)))
  intro z hz
  obtain ⟨a,ha,k⟩ := mem_sUnion.mp hz
  exact (countable_parts (h _ ha)).2 k

end
end UniversalDet.Foundations.Tower
