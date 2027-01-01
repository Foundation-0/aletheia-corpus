import SieveInventory
import TransportWords

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

open Forcing Cutoffs Limit.Packing
variable {α β γ δ ν κ τ : Ord}
local notation "C" => CountableIn

theorem projects (m : ModelsZF W) (hx : X ∈ W) (v : IsMeasure W J V)
    (proj : Projects W I J U V (fun t => t ∩ X)) :
    Sieve.projects (Sieve.inside W) X I J U V := by
  obtain ⟨hp,p,rfl⟩ := proj
  refine ⟨graphOn J (fun t => t ∩ X),maps_iff.mpr ⟨hp,graph_fn p⟩,
    fun _ _ h => inter_iff.mpr (pair_graphOn.mp (at_iff.mp h)).2,?_⟩
  intro B hb sub
  have hw : B ∈ W := hb
  rw [push_iff (mem_powers.mpr ⟨hw,fun _ => sub _⟩)]
  symm
  apply event m v (by model)
  intro i hi
  exact ⟨fun ⟨s,h,k⟩ => (pair_graphOn.mp (at_iff.mp h)).2 ▸ k,
    fun h => ⟨_,at_iff.mpr (pair_graphOn.mpr ⟨hi,rfl⟩),h⟩⟩

theorem split_iff (m : ModelsZF W) (hx : X ∈ W) (u : IsMeasure W I U) :
    Sieve.disintegrates (Sieve.inside W) X I J U V ↔
      Disintegrates W I J U V (fun t => t ∩ X) := by
  have eq (Q : Z) (q : Boundary.Family W I J Q) (s : Z) (hs : s ∈ I)
      (P : Z → Prop) : (∃ w, Sieve.atGraph Q s w ∧ P w) ↔ P (ev Q s) := by
    simp only [rep_entry m ((maps_iff (M := Sieve.inside W)).mpr q).1 hs]
    exact ⟨fun ⟨_,rfl,a⟩ => a,fun a => ⟨_,rfl,a⟩⟩
  unfold Sieve.disintegrates Disintegrates Split
  simp only [fam_iff m]
  apply exists_congr
  intro Q
  apply and_congr_right
  intro q
  have sep (P : Z → Z → Prop) :
      Sieve.large I U (fun s => ∃ w, Sieve.atGraph Q s w ∧ P s w) ↔
      I.sep (fun s => P s (ev Q s)) ∈ U := by
    rw [large_iff]
    apply iff_of_eq
    congr 1
    ext s
    rw [mem_sep,mem_sep]
    exact and_congr_right fun a => eq Q q s a (P s)
  simp only [inter_iff,large_iff (I := J)]
  refine and_congr ?_ ?_
  · rw [sep (fun s w => J.sep (fun t => s = t ∩ X) ∈ w)]
    have hj := dom (q.atIndex (u.nonempty u.unit).choose_spec)
    have hq := q.1
    exact ⟨AE.of_sep,fun h => h.to_sep u (Rel.sep m (dom u) (by model))⟩
  · simp only [sep (fun _ w => _ ∈ w)]
    exact ⟨fun h B b => (h B (mem_powers.mp b).1 (fun _ k => (mem_powers.mp b).2 k)).symm,
      fun h B b sub => (h B (mem_powers.mpr ⟨b,fun _ => sub _⟩)).symm⟩

theorem failure (m : ModelsZF W) (dc : DC W) (ta : Weak.Universal W)
    (hb : β.toZFSet ∈ W) (ht : τ.toZFSet ∈ W) (lt : β < τ) (no : Excluded W β τ) :
    Sieve.failure (Sieve.inside W) β.toZFSet τ.toZFSet := by
  have u := (quasi_ultra m dc ta hb).measure
  have v := (quasi_ultra m dc ta ht).measure
  exact ⟨_,_,_,_,(quasi_iff m dc ta hb).mpr ⟨rfl,rfl⟩,(quasi_iff m dc ta ht).mpr ⟨rfl,rfl⟩,
    projects m hb v ((results m dc ta).projection hb ht lt),
    fun h => no.1 ((compare_iff m u v).mp h),fun h => no.2 ((split_iff m hb u).mp h)⟩


end
end SieveTransport
