import SieveInventory
import TransportWitness

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

variable {q : Z → Z} {P : Z → Prop}
theorem align_eq {a b : List Z} (h : Sieve.align (Sieve.atGraph (graphOn X q)) a b) :
    b = a.map q := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [Sieve.align]
  | cons x xs ih =>
    cases b with
    | nil => exact False.elim h
    | cons y ys =>
      have e := (pair_graphOn.mp (at_iff.mp h.1)).2
      rw [List.map_cons,e,ih h.2]

theorem graph_elementary {M : Sieve.Region Z}
    (e : Elementary P X Y q) (h : M (graphOn X q)) :
    Sieve.elementary M X Y (graphOn X q) P := by
  refine ⟨maps_iff.mpr ⟨h,?_,?_⟩,?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp hp
    exact pair_mem_prod.mpr ⟨hx,e.maps hx⟩
  · exact fun x hx => ⟨_,pair_graphOn.mpr ⟨hx,rfl⟩,fun _ g => (pair_graphOn.mp g).2⟩
  · intro i j y hi hj
    obtain ⟨a,rfl⟩ := pair_graphOn.mp (at_iff.mp hi)
    obtain ⟨b,f⟩ := pair_graphOn.mp (at_iff.mp hj)
    exact (e.2 2 (.eq 0 1) ![i,j] (by intro u; fin_cases u; exact a; exact b)).mpr f
  · intro p a b ha hb
    rw [align_eq hb]
    have l := e.2 _ (translate p (List.finRange a.length)) a.get ((enum_params a _).mp ha)
    rw [sat_translate,sat_translate,←List.map_map,enum_list] at l
    exact l

theorem elementary_graph {M : Sieve.Region Z}
    (h : Sieve.elementary M X Y (graphOn X q) P) : Elementary P X Y q := by
  refine ⟨fun i hi => h.1.2 i _ (at_iff.mpr (pair_graphOn.mpr ⟨hi,rfl⟩)),?_⟩
  intro n p v hv
  have align (a : List Z) (ha : Sieve.params (Sieve.inside X) a) :
      Sieve.align (Sieve.atGraph (graphOn X q)) a (a.map q) := by
    induction a with
    | nil => trivial
    | cons x xs ih =>
      exact ⟨at_iff.mpr (pair_graphOn.mpr ⟨ha x List.mem_cons_self,rfl⟩),
        ih (fun i hi => ha i (List.mem_cons_of_mem _ hi))⟩
  have a := (ofFn_params v (Sieve.inside X)).mpr hv
  have k := h.2.2 (encode p Fin.val) _ _ a (align _ a)
  exact (sat_encode p v Fin.val (List.ofFn v) (by simp)).symm.trans
    (k.trans (sat_encode p (q ∘ v) Fin.val _ (by simp)))

open Limit.Hierarchy

theorem ranks (m : ModelsZF W) {a : Ord} (ha : a.toZFSet ∈ W) :
    Sieve.cumulative (Sieve.inside W) a.toZFSet (rankIn W a) := by
  let b := a + 1
  have hb : b.toZFSet ∈ W := by
    rw [show b = a+1 from rfl,Ordinal.toZFSet_add_one]
    exact m.adjoin ha ha
  obtain ⟨G,hG,e⟩ := collect m hb (P := Entry) (code_entry _ _)
    (fun j => pair j.toZFSet (rankIn W j)) (by
      intro j hj
      have h := m.trans _ hb (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj)
      have r := m.rank_mem h
      refine ⟨m.ordered h r,?_⟩
      intro u _
      constructor
      · rintro ⟨x,hx,v,rfl⟩
        rw [value_eq m.trans hx v]
      · rintro rfl
        exact ⟨_,r,(built m h).2,rfl⟩)
  have ev (i t : Z) : Sieve.atGraph G i t ↔ ∃ j < b, i = j.toZFSet ∧ t = rankIn W j := by
    simp only [at_iff,e,pair_inj]
  have dom (i : Z) : Sieve.leOrd i a.toZFSet ↔ i ∈ b.toZFSet := by
    rw [show b = a+1 from rfl,Ordinal.toZFSet_add_one,mem_insert_iff]
    rfl
  refine ⟨ord_iff.mpr ⟨ha,isOrdinal_toZFSet _⟩,m.rank_mem ha,G,⟨hG,?_,?_⟩,
    (ev _ _).mpr ⟨a,lt_add_one _,rfl,rfl⟩,?_⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := (e _).mp hp
    exact ⟨_,_,(dom _).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj),pair_iff.mpr rfl⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp ((dom _).mp hi)
    refine ⟨_,(ev _ _).mpr ⟨j,hj,rfl,rfl⟩,?_⟩
    intro z hz
    obtain ⟨k,_,eq,rfl⟩ := (ev _ _).mp hz
    rw [Ordinal.toZFSet_injective eq]
  · intro i t h x
    obtain ⟨j,hj,rfl,rfl⟩ := (ev _ _).mp h
    rw [rankIn_iff]
    constructor
    · rintro ⟨hx,lt⟩
      exact ⟨hx,_,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr lt,
        (ev _ _).mpr ⟨_,lt.trans hj,rfl,rfl⟩,(subset_rank m.trans hx).mpr le_rfl⟩
    · rintro ⟨hx,k,z,hk,g,s⟩
      obtain ⟨l,_,rfl,rfl⟩ := (ev _ _).mp g
      exact ⟨hx,((subset_rank m.trans hx).mp s).trans_lt
        (Ordinal.toZFSet_mem_toZFSet_iff.mp hk)⟩

end
end SieveTransport
