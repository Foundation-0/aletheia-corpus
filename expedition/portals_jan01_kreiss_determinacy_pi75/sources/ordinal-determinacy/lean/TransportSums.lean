import SieveInventory
import TransportMeasure

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

variable {q : Z → Z}
theorem graph_rep {M : Sieve.Region Z} (h : M (graphOn I q)) : Sieve.rep M I (graphOn I q) := by
  refine ⟨h,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_graphOn.mp hp
    exact ⟨_,_,hi,pair_iff.mpr rfl⟩
  · intro i hi
    exact ⟨_,at_iff.mpr (pair_graphOn.mpr ⟨hi,rfl⟩),
      fun _ hb => (pair_graphOn.mp (at_iff.mp hb)).2⟩

theorem rep_iff (m : ModelsZF W) : Sieve.rep (Sieve.inside W) I F ↔ ∃ K, TA.Rep W I K F := by
  constructor
  · rintro ⟨hw,d,u⟩
    -- A bounded range for every value is available from two unions of F.
    refine ⟨⋃₀ (⋃₀ F),?_,hw,?_,?_⟩
    · exact m.union _ (m.union _ hw)
    · intro p hp
      obtain ⟨i,y,hi,e⟩ := d p hp
      rw [pair_iff.mp e] at hp ⊢
      exact pair_mem_prod.mpr ⟨hi,mem_sUnion.mpr
        ⟨({i,y} : Z),mem_sUnion.mpr ⟨_,hp,by simp [pair]⟩,by simp⟩⟩
    · intro i hi
      obtain ⟨y,hy,k⟩ := u i hi
      exact ⟨y,at_iff.mp hy,fun _ h => k _ (at_iff.mpr h)⟩
  · rintro ⟨K,r⟩
    exact ((maps_iff (M := Sieve.inside W)).mpr ⟨r.graph,r.fn⟩).1

theorem rep_entry (m : ModelsZF W) (h : Sieve.rep (Sieve.inside W) I F) (hi : i ∈ I) :
    Sieve.atGraph F i x ↔ ev F i = x := by
  obtain ⟨K,r⟩ := (rep_iff m).mp h
  exact ⟨fun u => ev_eq (isFunc_iff.mp r.fn).2.1 (at_iff.mp u),
    by rintro rfl; exact at_iff.mpr (entry r.fn hi)⟩

theorem sum_rule (m : ModelsZF W) (s : Step W I U)
    (hy : Sieve.rep (Sieve.inside W) I Y) (hq : Sieve.rep (Sieve.inside W) I Q)
    (ey : ∀ i ∈ I, ev Y i = ev s.Y i) (eq : ∀ i ∈ I, ev Q i = ev s.W i)
    (hb : B ∈ W) :
    Sieve.large I U (fun i => ∃ y q, Sieve.atGraph Y i y ∧ Sieve.atGraph Q i q ∧
       Sieve.large y q (fun x => Sieve.atGraph B i x)) ↔
    s.big (fun i x => pair i x ∈ B) := by
  have w := s.hw
  unfold Step.big
  apply event m s.base (by model)
  intro i hi
  simp only [rep_entry m hy hi,rep_entry m hq hi,ey i hi,eq i hi,at_iff]
  have t := m.trans _ (dom s.base) hi
  have aux := event m (s.fiber i hi) (p := fun x => pair i x ∈ B)
    (q := fun x => pair i x ∈ B) (by model) (fun _ _ => Iff.rfl)
  exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => aux.mp h,fun h => ⟨_,_,rfl,rfl,aux.mpr h⟩⟩

theorem support_eq (s : Step W I U) {Y : Z}
    (r : ∀ i y, Sieve.atGraph Y i y ↔ i ∈ I ∧ y = ev s.Y i) :
    Sieve.collect T (fun p => ∃ i y z, Sieve.atGraph Y i y ∧ z ∈ y ∧ Sieve.pair i z p) ↔
    T = s.support := by
  have h (p : Z) : (∃ i y z, Sieve.atGraph Y i y ∧ z ∈ y ∧ Sieve.pair i z p) ↔ p ∈ s.support := by
    constructor
    · rintro ⟨i,y,z,e,hp,k⟩
      obtain ⟨hi,rfl⟩ := (r i y).mp e
      rw [pair_iff.mp k]
      exact s.in_support hi hp
    · intro hp
      obtain ⟨i,hi,z,hz,rfl⟩ := (mem_sep.mp hp).2
      exact ⟨i,_,z,(r _ _).mpr ⟨hi,rfl⟩,hz,pair_iff.mpr rfl⟩
  exact ⟨fun g => ZFSet.ext fun p => (g p).trans (h p),by rintro rfl; exact fun p => (h p).symm⟩

theorem sum_of (m : ModelsZF W) (s : Step W I U) :
    Sieve.sumPresentation (Sieve.inside W) I U s.support s.sum := by
  have sy := s.hy
  have sw := s.hw
  have hy : Sieve.rep (Sieve.inside W) I (graphOn I (ev s.Y)) :=
    graph_rep (graph_mem m (dom s.base) (by model))
  have hw : Sieve.rep (Sieve.inside W) I (graphOn I (ev s.W)) :=
    graph_rep (graph_mem m (dom s.base) (by model))
  refine ⟨_,_,hy,hw,?_,s.support_old m,(support_eq s
    (fun _ _ => at_iff.trans pair_graphOn)).mpr rfl,(measure_iff m).mpr (s.sum_measure m),?_⟩
  · intro i y q a b
    obtain ⟨hi,rfl⟩ := pair_graphOn.mp (at_iff.mp a)
    obtain ⟨_,rfl⟩ := pair_graphOn.mp (at_iff.mp b)
    exact (measure_iff m).mpr (s.fiber i hi)
  · intro B hb k
    exact (s.sum_iff (mem_powers.mpr ⟨hb,fun _ => k _⟩)).trans
      (sum_rule m s hy hw (fun _ h => ev_graph h) (fun _ h => ev_graph h) hb).symm

theorem sum_into (m : ModelsZF W) (u : IsMeasure W I U)
    (h : Sieve.sumPresentation (Sieve.inside W) I U T H) :
    ∃ s : Step W I U, T = s.support ∧ H = s.sum := by
  obtain ⟨Y,Q,hy,hq,p,_,c,d,k⟩ := h
  let s : Step W I U := ⟨u,Y,Q,hy.1,hq.1,fun i hi => (measure_iff m).mp
    (p i _ _ ((rep_entry m hy hi).mpr rfl) ((rep_entry m hq hi).mpr rfl))⟩
  have eq : T = s.support := by
    apply (support_eq s (Y := Y) ?_).mp c
    intro i y
    obtain ⟨K,r⟩ := (rep_iff m).mp hy
    constructor
    · intro b
      have hi := (pair_mem_prod.mp (r.fn.1 (at_iff.mp b))).1
      exact ⟨hi,((rep_entry m hy hi).mp b).symm⟩
    · rintro ⟨hi,rfl⟩
      exact (rep_entry m hy hi).mpr rfl
  subst T
  refine ⟨s,rfl,?_⟩
  ext B
  have hB (a : B ∈ powers W s.support) : B ∈ H ↔ B ∈ s.sum := by
    obtain ⟨hb,l⟩ := mem_powers.mp a
    exact (k _ hb (fun _ hz => l hz)).trans ((sum_rule m s hy hq
      (fun _ _ => rfl) (fun _ _ => rfl) hb).trans (s.sum_iff a).symm)
  exact ⟨fun b => (hB (((measure_iff m).mp d).onAlgebra b)).mp b,
    fun b => (hB ((s.sum_measure m).onAlgebra b)).mpr b⟩

end
end SieveTransport
