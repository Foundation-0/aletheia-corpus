import Comparison.Comparison
import Foundations.Projection
import UniversalDet.SuccessorDomains

/-! From the internal quasi-club predicate to actual clubs of W.
The union test uses exactly the ascending chains coded in W. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

open Successor
namespace Exterior


def basic (W Y K : Z) := (CountableIn W Y).sep fun H => (∀ x ∈ K, x ∈ H) ∧ Closed Y H

theorem basic_club (m : ModelsZF W) (dc : DC W) (hy : Y ∈ W) (hk : K ∈ CountableIn W Y) :
    ClosedUnbounded W Y (basic W Y K) := by
  have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      (∀ x ∈ v (some 0), x ∈ v none) ∧ Closed (v (some 1)) (v none)) := by
    unfold Closed Answers Adjoins
    firstOrder
  have c := countable_in m hy
  refine ⟨p.sep m c ![K,Y] (by intro i; fin_cases i; exact (countable_parts hk).1; exact hy),
    fun _ h => (mem_sep.mp h).1,?_,?_⟩
  · intro a ha
    obtain ⟨H,e,s,q⟩ := close m dc hy (combine_small m dc hy hk ha)
    exact ⟨_,mem_sep.mpr ⟨e,fun _ t => s (mem_union.mpr (Or.inl t)),q⟩,
      fun _ t => s (mem_union.mpr (Or.inr t))⟩
  intro f hf k inc
  let H := ⋃₀ (ZFSet.range f)
  have mem (i : ℕ) : f i ⊆ H := fun _ t => mem_sUnion.mpr ⟨_,mem_range.mpr ⟨i,rfl⟩,t⟩
  have stage {x : Z} (t : x ∈ H) : ∃ i, x ∈ f i := by
    obtain ⟨_,u,b⟩ := mem_sUnion.mp t
    obtain ⟨i,rfl⟩ := mem_range.mp u
    exact ⟨i,b⟩
  have mono {i j} (le : i ≤ j) : f i ⊆ f j := by
    induction le with
    | refl => exact fun _ h => h
    | step _ ih => exact fun _ t => inc _ (ih t)
  refine mem_sep.mpr ⟨union_small m dc hy (range_small m c hf (fun i => (mem_sep.mp (k i)).1)),
    fun _ t => mem 0 ((mem_sep.mp (k 0)).2.1 _ t),?_⟩
  intro x hx y hy'
  obtain ⟨i,a⟩ := stage hx
  obtain ⟨j,b⟩ := stage hy'
  have q := (mem_sep.mp (k (max i j))).2.2 x (mono (le_max_left _ _) a) y (mono (le_max_right _ _) b)
  refine ⟨fun _ t e => mem _ (q.1 _ t e),fun _ t e => mem _ (q.2.1 _ t e),?_⟩
  intro ask
  obtain ⟨_,hz,t⟩ := q.2.2 ask
  exact ⟨_,mem _ hz,t⟩

theorem project (d : ModelsZF D) (w : ModelsZFC W) (high : Abundant W)
    (sub : D ⊆ W) (plays : OldPlays D W) (hx : X ∈ D) (q : A ∈ quasi D X) : OnClub W X A := by
  obtain ⟨a,Y,hy,_,s,K,hk,g⟩ := quasi_iff.mp q
  have t := same_countable d sub plays hy
  obtain ⟨ha,u⟩ := mem_powers.mp a
  apply (Foundations.Projection.club w high (sub hx) (sub hy) s (sub ha)
    (by rw [same_countable d sub plays hx]; exact u)).mpr
  refine ⟨_,basic_club w.1 (dc_zfc w) (sub hy) (K := K) (t.symm ▸ hk),?_⟩
  intro H h
  obtain ⟨e,k,b⟩ := mem_sep.mp h
  exact mem_sep.mpr ⟨e,_,g _ (t ▸ e) (fun _ l => k _ l) b,
    fun _ z => (mem_inter.mp z).symm,fun _ i j => mem_inter.mpr ⟨i,j⟩⟩

theorem same_filter (d : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (w : ModelsZFC W) (cnt : (W : Set Z).Countable) (high : Abundant W)
    (sub : D ⊆ W) (plays : OldPlays D W) (hx : X ∈ D) (a : A ∈ powers D (CountableIn D X)) :
    A ∈ quasi D X ↔ OnClub W X A := by
  refine ⟨project d w high sub plays hx,?_⟩
  rintro ⟨C,c,e⟩
  refine ((quasi_ultra d dc ta hx).measure.decides _ a).resolve_right (fun k => ?_)
  obtain ⟨Y,y,t⟩ := project d w high sub plays hx k
  obtain ⟨x,l,u⟩ := Companion.common w cnt high (sub hx) c y
  exact (mem_sdiff.mp (t u)).2 (e l)
end Exterior

end
end UniversalDet.TA
