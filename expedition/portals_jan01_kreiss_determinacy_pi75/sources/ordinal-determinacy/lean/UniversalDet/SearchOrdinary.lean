import UniversalDet.SearchCofinal

/-!
# The ordinary stationary-tower interface

For U of rank less than δ the seed belongs to j(P_{ω₁}(U)).
In the proof of Berkeley 2.8, the all-generics seed criterion is stated
as an equivalence. Only its implication to containment of a club is
needed here. The stationary-set form, with a nonempty support, follows.
-/
namespace UniversalDet.Search.Code.Small
noncomputable section
open ZFSet Iteration
variable {M U A S : Z} {δ : Ord}

/-- The underlying order, full collection of generic ultrapowers, and
the ordinary name and seed facts. The different heights need not share
an index type. Apparent classes of a countable transitive M are represented
externally. For every k, target and map belong to the data of Image. -/
structure OrdinaryTower (M : Z) (δ : Ord) where
  P : Z
  R : Z
  t : Z
  base : Forcing.Base M P R
  top : Forcing.IsTop P R t
  Index : Type 1
  images : Index → Image M
  filters : Index → Z
  gen : ∀ k, Forcing.Generic M P R (filters k)
  all : ∀ g, Forcing.Generic M P R g → ∃ k, filters k = g
  target : ∀ k, (images k).target ⊆ Forcing.extension M (filters k)
  name : ∀ Y ∈ M, Y.rank < δ → ∃ n ∈ M,
    ∀ k, val (filters k) n = graphOn Y (images k).map
  domain : ∀ U ∈ M, U.rank < δ → ∀ k,
    imageSupport (images k).map U ∈ (images k).map (CountableIn M U)
  criterion : ∀ U ∈ M, U.rank < δ → ∀ A ∈ M, A ⊆ CountableIn M U →
    (∀ k, imageSupport (images k).map U ∈ (images k).map A) →
    ∃ C, ClosedUnbounded M U C ∧ C ⊆ A

namespace OrdinaryTower
variable (s : OrdinaryTower M δ)

theorem stationary (hu : U ∈ M) (ne : U.Nonempty) (bound : U.rank < δ)
    (ha : A ∈ M) (stat : StationaryIn (clubs M U) A) :
    ∃ k, imageSupport (s.images k).map U ∈ (s.images k).map A := by
  by_contra! no
  let B := (CountableIn M U).sep (fun z => z ∉ A)
  have m := s.base.model
  have hm := countable_in m hu
  have hB : B ∈ M := by
    have code : Expressible (fun _ (v : Option (Fin 1) → Z) => v none ∉ v (some 0)) := by
      firstOrder
    exact code.sep m hm (fun _ => A) (fun _ => ha)
  have seed (k) : imageSupport (s.images k).map U ∈ (s.images k).map B := by
    have code : Expressible (fun _ (v : Fin 3 → Z) =>
        ∀ z ∈ v 0, ¬ z ∈ v 1 → z ∈ v 2) := by firstOrder
    have hv : InModel M ![CountableIn M U,A,B] :=
      by intro i; fin_cases i; exact hm; exact ha; exact hB
    have ht : ∀ z ∈ CountableIn M U, ¬ z ∈ A → z ∈ B :=
      fun _ hz lack => mem_sep.mpr ⟨hz,lack⟩
    exact (code.transfer (s.images k).elem m.trans (s.images k).trans _ hv).mp ht
      _ (s.domain U hu bound k) (no k)
  obtain ⟨C,hc,le⟩ := s.criterion U hu bound B hB sep_subset seed
  obtain ⟨z,hz,k⟩ := stat C (hc.usable m hu ne)
  exact (mem_sep.mp (le hz)).2 k

def system : TowerSystem M δ where
  P := s.P
  R := s.R
  t := s.t
  base := s.base
  top := s.top
  ImageIndex := s.Index
  images := s.images
  filters := s.filters
  gen := s.gen
  all := s.all
  target := s.target
  name := s.name
  seed := fun _ hu ne bound _ ha _ stat => s.stationary hu ne bound ha stat

theorem image_ordinals (k : s.Index) (hs : S ∈ M) (o : ∀ x ∈ S, x.IsOrdinal) :
    ∀ y ∈ (s.images k).map S, y.IsOrdinal := by
  have code : Expressible (fun _ (v : Fin 1 → Z) =>
      ∀ x ∈ v 0, ∀ u ∈ x, ∀ w ∈ u, w ∈ x ∧ ∀ z ∈ w, z ∈ u) := by firstOrder
  intro y hy
  exact (ordinal_iff _).mpr
    ((code.transfer (s.images k).elem s.base.model.trans (s.images k).trans
      (fun _ => S) (fun _ => hs)).mp (fun x h => (ordinal_iff _).mp (o x h)) _ hy)

/-- Pointwise independence on ordinal sets suffices. The common value
need not be supplied as a parameter of the ground. -/
theorem common_old (count : (M : Set Z).Countable) (hs : S ∈ M)
    (o : ∀ x ∈ S, x.IsOrdinal)
    (independent : ∀ k l, (s.images k).map S = (s.images l).map S) :
    ∃ T ∈ M, ∀ k, (s.images k).map S = T := by
  obtain ⟨i⟩ := s.system.some_index count
  refine ⟨(s.images i).map S,?_,fun k => independent k i⟩
  apply Intersection.old s.base count s.top (s.image_ordinals i hs o)
  intro g gen
  obtain ⟨k,rfl⟩ := s.all g gen
  rw [independent i k]
  exact s.target k ((s.images k).elem.maps hs)

end OrdinaryTower
end
end UniversalDet.Search.Code.Small
