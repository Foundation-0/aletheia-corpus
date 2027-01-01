import Foundations.BlendCatalog

/-! Code the part of a section of a binary operation taking values
in the fragment. The code belongs to its low container. -/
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

def Hit (U E F z i j : Z) :=
  ∃ y ∈ U, ∃ x ∈ U, pair i y ∈ E ∧ pair j x ∈ E ∧ Tower.Link F y z x

def Encodes (U K E F z C : Z) :=
  ∀ i ∈ K, ∀ j ∈ K, pair i j ∈ C ↔ Hit U E F z i j

def Outputs (K E C y x : Z) :=
  ∃ i ∈ K, ∃ j ∈ K, pair i j ∈ C ∧ pair i y ∈ E ∧ pair j x ∈ E

theorem hit_code (u e f z i j : ι) :
    Expressible (fun _ v => Hit (v u) (v e) (v f) (v z) (v i) (v j)) := by
  unfold Hit
  iterate 2 apply Expressible.bounded
  iterate 2 apply Expressible.conj (by firstOrder)
  apply Tower.link_code

theorem encodes_code (u k e f z c : ι) :
    Expressible (fun _ v => Encodes (v u) (v k) (v e) (v f) (v z) (v c)) := by
  unfold Encodes
  iterate 2 apply Expressible.boundedAll
  apply Expressible.iff (by firstOrder)
  apply hit_code

theorem encode (m : ModelsZF M) (hk : K ∈ M) (hu : U ∈ M) (he : E ∈ M)
    (hf : F ∈ M) (hz : z ∈ M) (l : Lookup M D u B E) (d : Catalog M K U D) :
    ∃ C ∈ B, Encodes U K E F z C := by
  let C := filterPairs (prod K K) (Hit U E F z)
  have h : C ∈ M := by
    let r := fun j : Fin 4 => some (some (some j))
    apply Tower.table_mem m (m.product hk hk) ![U,E,F,z] (by
      intro i; fin_cases i; exact hu; exact he; exact hf; exact hz) _ _
      (hit_code (r 0) (r 1) (r 2) (r 3) (some none) none)
    exact fun _ _ _ _ _ _ => Iff.rfl
  obtain ⟨I,_,o,t⟩ := d.correct _ _ _ l
  refine ⟨C,t _ h ?_,fun _ i _ j => pair_filterPairs.trans
    (and_iff_right (pair_mem_prod.mpr ⟨i,j⟩))⟩
  intro p hp
  have sub : C ⊆ prod K K := by unfold C filterPairs; exact sep_subset
  obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp (sub hp)
  obtain ⟨_,_,_,_,_,a,b,_⟩ := pair_filterPairs.mp hp
  exact ⟨_,(pair_mem_prod.mp (o.1.1 a)).1,_,(pair_mem_prod.mp (o.1.1 b)).1,rfl⟩

theorem decode_iff (k : K.IsTransitive) (d : Catalog M K U D)
    (l : Lookup M D u B E) (c : Encodes U K E F z C)
    (s : u ⊆ U) (a : y ∈ u) (b : x ∈ u) : Outputs K E C y x ↔ Tower.Link F y z x := by
  obtain ⟨I,r,o,_⟩ := d.correct _ _ _ l
  constructor
  · rintro ⟨i,hi,j,hj,p,l,t⟩
    obtain ⟨_,_,_,_,q,v,w⟩ := (c _ hi _ hj).mp p
    obtain rfl := isFunc_unique o.1 q l
    obtain rfl := isFunc_unique o.1 v t
    exact w
  intro h
  obtain ⟨i,hi,j⟩ := o.2 _ a
  obtain ⟨v,hv,n⟩ := o.2 _ b
  have p := k _ r hi
  have q := k _ r hv
  exact ⟨_,p,_,q,(c _ p _ q).mpr ⟨_,s a,_,s b,j,n,h⟩,j,n⟩

end
end UniversalDet.Foundations.Blend
