import SieveInventory
import TransportQuasi

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

open Forcing
theorem least_iff (o : I.IsOrdinal) :
    Sieve.leastPoint I U X x ↔ Least I U X x :=
  ⟨fun h => ⟨h.1.1,fun _ a b => h.1.2 _ b a,
    fun _ l e => h.2 _ l ⟨o.mem_trans l h.1.1,fun _ b a => e _ a b⟩⟩,
   fun h => ⟨⟨h.1,fun _ b a => h.2.1 _ a b⟩,fun _ l e => h.2.2 _ l (fun _ a b => e.2 _ b a)⟩⟩

theorem minima (m : ModelsZF W) (dc : DC W) (ta : Weak.Universal W) :
    Sieve.leastComparison (Sieve.inside W) := by
  intro I U V oi u v
  obtain ⟨hi,o⟩ := ord_iff.mp oi
  have hp : powers W I ∈ W := m.power _ hi
  refine ⟨_,_,_,power_iff.mpr ⟨hp,rfl⟩,(quasi_iff m dc ta hp).mpr ⟨rfl,rfl⟩,?_⟩
  rw [ketonen_iff m,TA.ketonen_iff m dc ta hi o ((measure_iff m).mp u) ((measure_iff m).mp v),
    large_iff]
  apply iff_of_eq
  congr 1
  ext s
  rw [comparisonSet,mem_sep,mem_sep]
  apply and_congr_right
  intro _
  simp only [least_iff o,earlier]
  exact ⟨fun ⟨b,_,k,a,h,g⟩ => ⟨a,b,g,k,h⟩,fun ⟨a,b,g,k,h⟩ => ⟨b,k.1,k,a,h,g⟩⟩

theorem unique (m : ModelsZF W) (dc : DC W) (ta : Weak.Universal W) :
    Sieve.uniqueness (Sieve.inside W) :=
  fun _ hx => ⟨_,_,(quasi_iff m dc ta hx).mpr ⟨rfl,rfl⟩,
    (fine_iff m).mpr (quasi_ultra m dc ta hx),
    fun _ h => fine_eq_quasi m dc ta hx ((fine_iff m).mp h)⟩

/-- Revised D, frozen identifier C. No ambient large cardinal assumption. -/
theorem gameUA (W : Z) : Sieve.C (Sieve.inside W) := by
  intro z d a
  have m := zf_iff.mp z
  have dc := (dc_iff m).mp d
  have ta := (ta_iff m).mp a
  exact ⟨(ua_iff m).mpr (Integration.core m dc ta).2.1,unique m dc ta,
    (orders m dc ta).1,(orders m dc ta).2,minima m dc ta⟩

theorem row_iff (m : ModelsZF W) (u : IsMeasure W I U) (f : Boundary.Family W I J F)
    (E : Z → Z → Prop) (p : Pred₂ W E) :
    Sieve.large I U (fun i => ∃ w, Sieve.atGraph F i w ∧ Sieve.large J w (E i)) ↔
      AE U (fun i => AE (ev F i) (E i)) := by
  have hw := f.1
  have h : Pred W (fun i => AE (ev F i) (E i)) := by
    unfold Pred
    apply Rel.event m
    · model
    · exact p
  apply event m u h
  intro i hi
  have e : Sieve.atGraph F i = (fun z => ev F i = z) := by
    funext z
    exact propext (rep_entry m ((maps_iff (M := Sieve.inside W)).mpr ⟨hw,f.2⟩).1 hi)
  rw [e]
  have k : Pred W (E i) := by
    have l := m.trans _ (dom u) hi
    exact p.fixed (P := fun v : Unit → Z => E (v ())) (w := fun _ => i) (fun _ => l)
  have b := event m (f.atIndex hi) (p := E i) k (fun _ _ => Iff.rfl)
  exact ⟨fun ⟨_,rfl,r⟩ => b.mp r,fun g => ⟨_,rfl,b.mpr g⟩⟩

theorem product_iff (m : ModelsZF W) (u : IsMeasure W I U) (v : IsMeasure W J V) :
    Sieve.productTest (Sieve.inside W) I J U V ↔ ProductTest W I J U V := by
  have e (Q P : Z) (q : Boundary.Family W I J Q) (p : Boundary.Family W J I P)
      (E : Z) (h : E ∈ powers W (prod I J)) :
      (Sieve.large I U (fun i => ∃ w, Sieve.atGraph Q i w ∧
        Sieve.large J w (fun j => Sieve.atGraph E i j)) ↔
       Sieve.large J V (fun j => ∃ w, Sieve.atGraph P j w ∧
        Sieve.large I w (fun i => Sieve.atGraph E i j))) ↔
        Law U Q V P (fun i j => pair i j ∈ E) := by
    have hw := (mem_powers.mp h).1
    simp only [show Sieve.atGraph E = (fun i j => pair i j ∈ E) from
      funext fun _ => funext fun _ => propext at_iff]
    exact iff_congr (row_iff m u q _ (by unfold Pred₂; model))
      (row_iff m v p _ (by unfold Pred₂; model))
  constructor
  · rintro ⟨Q,P,h,k,g⟩
    have q := (fam_iff m).mp h
    have p := (fam_iff m).mp k
    exact ⟨Q,P,q,p,fun E a => (e Q P q p E a).mp (g E (tests_iff.mpr a))⟩
  · rintro ⟨Q,P,q,p,g⟩
    exact ⟨Q,P,(fam_iff m).mpr q,(fam_iff m).mpr p,
      fun E a => (e Q P q p E (tests_iff.mp a)).mpr (g E (tests_iff.mp a))⟩

theorem criterion (W : Z) (z : Sieve.ZF (Sieve.inside W)) :
    Sieve.criterion (Sieve.inside W) := by
  have m := zf_iff.mp z
  intro I J U V u v
  have a := (measure_iff m).mp u
  have b := (measure_iff m).mp v
  exact (compare_iff m a b).trans ((square_iff m a b).trans (product_iff m a b).symm)

end
end SieveTransport
