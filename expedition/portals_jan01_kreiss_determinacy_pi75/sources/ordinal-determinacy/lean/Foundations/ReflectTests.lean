import Foundations.Trace

/-! Reflection of an arbitrary strict or weak comparison and of either
of the two club tests. The comparisons are in the full ambient model. -/
namespace UniversalDet.Foundations.Cross.ReflectionMap
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Preserve Iteration
variable {M X U Y F G H K S : Z} {κ η ζ : Ord} {w : ReflectionMap M κ η ζ}

namespace Trace
variable (p : w.Trace X Y F H)
include p

theorem compares (q : w.Trace U Y G K) (s : Bool) :
    OnClub M (X ∪ U) ((CountableIn M (X ∪ U)).sep
        (CompareAt s X (CountableIn M X) H U (CountableIn M U) K (w.j Y))) ↔
    OnClub M (w.j X ∪ w.j U) ((CountableIn M (w.j X ∪ w.j U)).sep
        (CompareAt s (w.j X) (CountableIn M (w.j X)) (w.j F)
          (w.j U) (CountableIn M (w.j U)) (w.j G) (w.j Y))) := by
  rw [← p.cmp q s,← order w.v s (w.e.maps p.x) (w.e.maps q.x) (w.e.maps p.f) (w.e.maps q.f)]
  have v : InModel (rankIn M η) ![omegaZ,Y,pair X F,pair U G] := by
    intro i; fin_cases i
    · exact w.d.omega_mem
    · exact p.y
    · exact w.d.ordered p.x p.f
    · exact w.d.ordered q.x q.f
  have c := (GHCode.cmp_code s (ι := Fin 4) 0 1 2 3).transfer w.e w.d.trans w.v.trans _ v
  rw [← w.e.ordered w.d.trans w.v.trans p.x p.f (w.d.ordered p.x p.f),
    ← w.e.ordered w.d.trans w.v.trans q.x q.f (w.d.ordered q.x q.f)]
  refine c.trans ?_
  change GHCode.Cmp s (rankIn M ζ) (w.j omegaZ) (w.j Y)
    (w.j (pair X F)) (w.j (pair U G)) ↔ _
  rw [w.omega]

theorem tests (hs : S ∈ rankIn M η) (s : Bool) :
    OnClub M X ((CountableIn M X).sep fun a =>
      ∃ t ∈ w.j Y, pair a t ∈ H ∧ sign s t (w.j S)) ↔
    OnClub M (w.j X) ((CountableIn M (w.j X)).sep fun a =>
      ∃ t ∈ w.j Y, pair a t ∈ w.j F ∧ sign s t (w.j S)) := by
  rw [← p.test hs s,← chosen w.v s (w.e.maps p.x) (w.e.maps p.f)]
  have v : InModel (rankIn M η) ![omegaZ,Y,pair X F,S] := by
    intro i; fin_cases i
    · exact w.d.omega_mem
    · exact p.y
    · exact w.d.ordered p.x p.f
    · exact hs
  have c := (GHCode.chosen_code s (ι := Fin 4) 0 1 2 3).transfer w.e w.d.trans w.v.trans _ v
  rw [← w.e.ordered w.d.trans w.v.trans p.x p.f (w.d.ordered p.x p.f)]
  refine c.trans ?_
  change GHCode.Chosen s (rankIn M ζ) (w.j omegaZ) (w.j Y) (w.j (pair X F)) (w.j S) ↔ _
  rw [w.omega]

end Trace

theorem fixed (hx : X ∈ rankIn M η) (hy : Y ∈ rankIn M η) (hf : F ∈ rankIn M η)
    (fix : ∀ a ∈ M, a.rank ≤ X.rank → w.j a = a)
    (fn : IsFunc (CountableIn M X) (w.j Y) (w.j F)) :
    w.Trace X Y F (w.j F) := by
  have eq := fix _ (low hx) le_rfl
  have src := (w.fn hx hy hf).mpr (by rwa [eq])
  refine ⟨hx,hy,hf,src,fn,?_⟩
  intro a r h
  obtain ⟨ha,k⟩ := countable_parts (pair_mem_prod.mp (src.1 h)).1
  have t := w.e.entry w.d.trans w.v.trans hf h
  rwa [fix _ ha (rank_mono k)] at t

theorem reindexed (hx : X ∈ rankIn M η) (hy : Y ∈ rankIn M η) (hf : F ∈ rankIn M η)
    (fn : IsFunc (CountableIn M (w.j X)) (w.j Y) (w.j F))
    {y : Z} (h : y ∈ w.j Y) :
    w.Trace X Y F (reindex (CountableIn M X) (w.j X) (CountableIn M (w.j X))
      (w.j Y) (graphOn X w.j) (w.j F) y) := by
  have src := (w.fn hx hy hf).mpr fn
  refine ⟨hx,hy,hf,src,reindex_fn _ _ fn h,?_⟩
  intro a r e
  obtain ⟨ha,hr⟩ := pair_mem_prod.mp (src.1 e)
  have t := w.e.entry w.d.trans w.v.trans hf e
  have l := w.count_at hx ha
  exact reindex_iff.mpr ⟨ha,(w.e.mem (w.d.trans _ hy hr) hy).mp hr,.inl ⟨_,l.1,l.2,t⟩⟩

end
end UniversalDet.Foundations.Cross.ReflectionMap
