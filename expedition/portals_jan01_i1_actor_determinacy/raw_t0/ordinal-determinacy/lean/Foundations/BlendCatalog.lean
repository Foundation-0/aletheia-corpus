import Foundations.BlendExtension

/-! Every small u has an enumeration and a low container for all
relations on the indices. Choose the two together inside M. -/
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

def Holds (M I B : Z) :=
  ∀ C ∈ M, (∀ p ∈ C, ∃ i ∈ I, ∃ j ∈ I, p = pair i j) → C ∈ B

def Record (M K u d : Z) :=
  ∃ B ∈ K, ∃ e ∈ M, d = pair B e ∧ ∃ I ∈ K, Onto I u e ∧ Holds M I B

def Lookup (M D u B e : Z) := ∃ d ∈ M, pair u d ∈ D ∧ d = pair B e

structure Catalog (M K U D : Z) : Prop where
  member : D ∈ M
  unique : UniqueValues D
  exists_entry : ∀ u ∈ U, SmallSet M K u → ∃ B ∈ K, ∃ e ∈ M, Lookup M D u B e
  correct : ∀ u B e, Lookup M D u B e → ∃ I ∈ K, Onto I u e ∧ Holds M I B

theorem lookup_code (d u b e : ι) :
    Expressible (fun W v => Lookup W (v d) (v u) (v b) (v e)) := by
  unfold Lookup
  firstOrder

theorem lookup_unique (d : Catalog M K U D) (h : Lookup M D u B E) (k : Lookup M D u A F) :
    B = A ∧ E = F := by
  obtain ⟨_,_,i,rfl⟩ := h
  obtain ⟨_,_,j,rfl⟩ := k
  exact pair_inj.mp (d.unique i j)

theorem catalog (m : ModelsZFC M) (sk : SupercompactIn M κ) (hu : U ∈ M) :
    ∃ D, Catalog M (rankIn M κ) U D := by
  let K := rankIn M κ
  let S := U.sep (SmallSet M K)
  let T := prod K (ambient M (prod K (⋃₀ U)))
  have k := Magidor.cut m.1 sk
  have hk := m.1.rank_mem sk.2.1.1
  have ht : T ∈ M := m.1.product hk (m.1.power _ (m.1.product hk (m.1.union _ hu)))
  have w : InModel M (fun _ : Fin 1 => K) := fun _ => hk
  have s : S ∈ M := by
    have h : Expressible (fun W (v : Option (Fin 1) → Z) => SmallSet W (v (some 0)) (v none)) := by
      unfold SmallSet Onto
      firstOrder
    exact h.sep m.1 hu _ w
  let R : Forcing.Binary (Fin 1) := fun W v u d => Record W (v 0) u d
  have r : Definable R := by
    intro β v u d
    unfold R Record Onto Holds
    firstOrder
  obtain ⟨D,a,b,h⟩ := Omega.select m s ht (relation_mem m.1 r w s ht) (by
    intro u i
    obtain ⟨l,I,j,e,t,p⟩ := mem_sep.mp i
    have o : e ∈ ambient M (prod K (⋃₀ U)) := by
      refine mem_inter.mpr ⟨mem_powerset.mpr ?_,t⟩
      intro z hz
      obtain ⟨_,x,_,y,rfl⟩ := mem_prod.mp (p.1.1 hz)
      exact pair_mem_prod.mpr ⟨k.trans _ j x,mem_sUnion.mpr ⟨_,l,y⟩⟩
    have v := k.power _ (k.product j j)
    rw [Simulation.power_eq (k.product j j)] at v
    have l' := pair_mem_prod.mpr ⟨v,o⟩
    exact ⟨_,l',relation_iff.mpr ⟨i,l',_,v,_,t,rfl,_,j,p,fun _ y q =>
      mem_inter.mpr ⟨mem_powerset.mpr (fun _ z => mem_prod.mpr (q _ z)),y⟩⟩⟩)
  refine ⟨D,a,isFunc_unique b,?_,?_⟩
  · intro u i j
    obtain ⟨d,l,_⟩ := b.2 _ (mem_sep.mpr ⟨i,j⟩)
    obtain ⟨_,t,_,p,_,q,e,_⟩ := relation_iff.mp (h l)
    exact ⟨_,p,_,q,d,m.1.trans _ ht t,l,e⟩
  rintro u B e ⟨_,_,l,rfl⟩
  obtain ⟨_,_,_,_,_,_,g,i⟩ := relation_iff.mp (h l)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp g
  exact i

end
end UniversalDet.Foundations.Blend
