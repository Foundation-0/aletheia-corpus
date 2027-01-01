import SieveInventory
import TransportCardinal

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

theorem ketonen_iff (m : ModelsZF W) :
    Sieve.ketonen (Sieve.inside W) I U V ↔ Ketonen W I U V := by
  have eq (F A : Z) (h : IsFunc I (measures W I) F) :
      Sieve.large I V (fun i => ∃ w B, Sieve.atGraph F i w ∧ B ∈ w ∧ Sieve.intersect A i B) ↔
      TA.test I (measures W I) F A ∈ V := by
    rw [large_iff]
    apply iff_of_eq
    congr 1
    ext i
    rw [TA.test,mem_sep,mem_sep]
    apply and_congr_right
    intro hi
    constructor
    · rintro ⟨w,B,a,b,k⟩
      exact ⟨w,(pair_mem_prod.mp (h.1 (at_iff.mp a))).2,at_iff.mp a,B,b,
        slice_iff.mpr (inter_iff.mp k)⟩
    · rintro ⟨w,_,a,B,b,k⟩
      exact ⟨w,B,at_iff.mpr a,b,inter_iff.mpr (slice_iff.mp k)⟩
  constructor
  · rintro ⟨F,f,p⟩
    obtain ⟨hf,g⟩ := (fam_iff m).mp f
    exact ⟨F,hf,g,fun A h => (p A (mem_powers.mp h).1
      (fun _ k => (mem_powers.mp h).2 k)).trans (eq F A g)⟩
  · rintro ⟨F,hf,g,p⟩
    exact ⟨F,(fam_iff m).mpr ⟨hf,g⟩,fun A ha sub =>
      (p A (mem_powers.mpr ⟨ha,fun _ => sub _⟩)).trans (eq F A g).symm⟩

theorem member_iff (m : ModelsZF W) (u : IsMeasure W I U)
    (r : TA.Rep W I X F) (s : TA.Rep W I Y G) :
    Sieve.memberRep I U F G ↔ TA.Belongs U F G := by
  have f := r.graph
  have g := s.graph
  have p : Pred W (fun i => ev F i ∈ ev G i) := by model
  refine (event m u (p := fun i => ∃ x y, Sieve.atGraph F i x ∧ Sieve.atGraph G i y ∧ x ∈ y)
    p ?_).trans ?_
  swap
  · constructor
    · rintro ⟨A,h,k⟩
      refine ⟨A,h,fun i hi x a y b => ?_⟩
      have t : ev F i ∈ ev G i := k i hi
      rwa [ev_eq (isFunc_iff.mp r.fn).2.1 a,ev_eq (isFunc_iff.mp s.fn).2.1 b] at t
    · rintro ⟨A,h,k⟩
      exact ⟨A,h,fun _ hi => k _ hi _ (entry r.fn ((u.parts h).2 hi)) _
        (entry s.fn ((u.parts h).2 hi))⟩
  · intro i hi
    simp only [rep_entry m ((rep_iff m).mpr ⟨_,r⟩) hi]
    constructor
    · rintro ⟨x,y,a,b,k⟩
      rwa [a,ev_eq (isFunc_iff.mp s.fn).2.1 (at_iff.mp b)]
    · exact fun h => ⟨_,_,rfl,at_iff.mpr (entry s.fn hi),h⟩

theorem cut_iff (m : ModelsZF W) (u : IsMeasure W I U) (r : TA.Rep W I X F)
    (ha : A ∈ W) : Sieve.cutClass I U F A ↔ TA.CutClass U F A := by
  have f := r.graph
  have p : Pred W (fun i => ev F i = A ∩ i) := by model
  refine (event m u (p := fun i => ∃ z, Sieve.atGraph F i z ∧ Sieve.intersect A i z)
    p ?_).trans ?_
  swap
  · constructor
    · rintro ⟨B,h,k⟩
      exact ⟨B,h,fun i hi x a => (ev_eq (isFunc_iff.mp r.fn).2.1 a).symm.trans (k _ hi)⟩
    · rintro ⟨B,h,k⟩
      exact ⟨B,h,fun _ hi => k _ hi _ (entry r.fn ((u.parts h).2 hi))⟩
  · intro i hi
    simp only [inter_iff,rep_entry m ((rep_iff m).mpr ⟨_,r⟩) hi]
    exact ⟨fun ⟨_,e,h⟩ => e.trans h,fun h => ⟨_,rfl,h⟩⟩

theorem mitchell_iff (m : ModelsZF W) (u : IsMeasure W I U) (v : IsMeasure W I V) :
    Sieve.mitchell (Sieve.inside W) I U V ↔ Mitchell W I U V := by
  have rhs {K f : Z} (r : TA.Rep W I K f) :
      (∃ A ∈ U, Sieve.cutClass I V f A) ↔ ∃ A ∈ U, CutClass V f A :=
    exists_congr fun A => and_congr_right fun h => cut_iff m v r (u.parts h).1
  constructor
  · rintro ⟨g,h,k⟩
    obtain ⟨L,s⟩ := (rep_iff m).mp h
    exact ⟨L,g,s,fun K f r =>
      (member_iff m v r s).symm.trans ((k f ((rep_iff m).mpr ⟨K,r⟩)).trans (rhs r))⟩
  · rintro ⟨L,g,s,k⟩
    refine ⟨g,(rep_iff m).mpr ⟨L,s⟩,fun f h => ?_⟩
    obtain ⟨K,r⟩ := (rep_iff m).mp h
    exact (member_iff m v r s).trans ((k K f r).trans (rhs r).symm)

theorem wellorder {P : Z → Prop} {R : Z → Z → Prop} (w : TA.WellOrdered P R) :
    Sieve.wellorder (Sieve.inside W) P R := by
  obtain ⟨⟨ir,tr,l⟩,min⟩ := w
  refine ⟨ir,tr,l,?_⟩
  intro B _ ne sub
  obtain ⟨a,ha,k⟩ := min (fun z => z ∈ B) sub ne
  refine ⟨a,ha,?_⟩
  intro b hb h
  rcases k b hb with e|e
  · subst b; exact ir a (sub _ ha) h
  · exact ir a (sub _ ha) (tr a b a (sub _ ha) (sub _ hb) (sub _ ha) e h)

theorem orders (m : ModelsZF W) (dc : Forcing.DC W) (ta : Weak.Universal W) :
    Sieve.orders (Sieve.inside W) ∧ Sieve.agreement (Sieve.inside W) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro I h
    obtain ⟨hi,o⟩ := ord_iff.mp h
    exact wellorder ((ketonen_order m dc ta hi o).restrict
      (fun _ u => (measure_iff m).mp u) (fun _ _ _ _ => ketonen_iff m))
  · intro I h
    obtain ⟨hi,o⟩ := ord_iff.mp h.1
    exact wellorder ((mitchell_order m dc ta hi o).restrict
      (fun _ u => (normal_iff m o).mp u) (fun _ _ u v => mitchell_iff m
        ((measure_iff m).mp u.1) ((measure_iff m).mp v.1)))
  · intro I U V h u v
    obtain ⟨hi,o⟩ := ord_iff.mp h.1
    exact (mitchell_iff m ((measure_iff m).mp u.1) ((measure_iff m).mp v.1)).trans
      ((TA.mitchell_iff m dc ta hi o ((measure_iff m).mp u.1) ((normal_iff m o).mp v)).trans
        (ketonen_iff m).symm)

end
end SieveTransport
