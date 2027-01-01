import V3Invariant.Closed
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

open Limit.Packing CanonicalContinuum.ChainCondition
open CanonicalContinuum.Referee CanonicalContinuum.Low
variable {r g Q E₀ : Z}
local notation "P₀" => levy κ
local notation "R₁" => reverse P₀
local notation "Ω₀" => Ordinal.omega0
open FiniteSupport OwnMoves OwnMoves.CofIndex
namespace Clubs
variable {ν : UniversalDet.Ord}
local notation "Ν" => ν.toZFSet


theorem big (d : CofIndex M Ν Λ) (h : ¬ Omega.CofOmega M ν) : Omega.Big M κ := by
  obtain ⟨F,f⟩ := d.cofinal
  have a : IsFunc Λ Ν (line Ν Λ F) := by
    refine ⟨by unfold line filterPairs; exact sep_subset,?_⟩
    intro i j
    obtain ⟨z,c,p⟩ := d.point f j
    refine ⟨z,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,c⟩,p⟩,?_⟩
    intro y t
    obtain ⟨o,r⟩ := pair_filterPairs.mp t
    have s := (pair_mem_prod.mp o).2
    exact ZFSet.ext fun _=>⟨fun g=>d.point_mono s c r p (fun _ h=>h) g,
      fun g=>d.point_mono c s p r (fun _ h=>h) g⟩
  have u : RegularBound M κ := by
    intro α l G g b
    have q := d.model.compose_mem (Limit.Packing.low d.model d.inside l) d.inside d.alpha g
      (d.line_in f)
    obtain ⟨x,t,r⟩ := d.below _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) _
      q (isFunc_unique (compose_function b a))
    obtain ⟨i,j,z,e,p,h⟩ := d.unbounded f t
    obtain ⟨β,k,rfl⟩ := Ordinal.mem_toZFSet_iff.mp j
    refine ⟨_,k,?_⟩
    intro i o y c
    have y' := (pair_mem_prod.mp (b.1 c)).2
    obtain ⟨v,s,v'⟩ := d.point f y'
    have eq := r i o v s (pair_mem_compose.mpr ⟨o,s,y,y',c,pair_filterPairs.mpr
      ⟨pair_mem_prod.mpr ⟨y',s⟩,v'⟩⟩)
    rcases (d.ordinal.mem y').mem_trichotomous (isOrdinal_toZFSet β) with g|g|g
    · exact (isOrdinal_toZFSet β).isTransitive _ g
    · exact g ▸ (fun _ t=>t)
    exact (mem_irrefl x ((d.ord.mem t).mem_trans
      (d.point_mono e s p v' ((d.ordinal.mem y').isTransitive _ g) h) eq)).elim
  have l := (Limit.noLast_iff _).mp d.noLast
  refine ⟨Rows.cardinal d.inside l u,lt_of_not_ge ?_,u⟩
  intro v
  exact d.large (((OwnMoves.uncountable_iff d.model d.alpha
    ((Limit.noLast_iff _).mp d.limit)).mpr h).sub (Limit.Packing.sub v))

theorem subindex (d : CofIndex M Ν Λ) : Λ ⊆ Ν := by
  rcases le_or_gt κ ν with e|e
  · exact Limit.Packing.sub e
  exact (OwnMoves.large_self d.model d.alpha (d.below _
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr e))).elim

theorem reaches (d : CofIndex M K L) (f : CofMap M K L F) (h : x ∈ K) :
    ∃ i ∈ L, ∃ y ∈ K, pair i y ∈ F ∧ x ∈ y := by
  obtain ⟨z,v,t⟩ := d.limit.2 _ h
  by_contra q
  apply f.high _ v
  intro i a y b g
  rcases (d.ord.mem b).mem_trichotomous (d.ord.mem h) with u|u|u
  · exact (d.ord.mem v).mem_trans u t
  · rwa [u]
  exact (q ⟨_,a,_,b,g,u⟩).elim

def Images (K F C : Z) := K.sep fun y => ∃ i ∈ C, CofIndex.Point K F i y

theorem images (d : CofIndex M Ν Λ) (f : CofMap M Ν Λ F)
    (b : Omega.Club M κ C) : Omega.Club M ν (Images Ν F C) := by
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), CofIndex.Point (v (some 1)) (v (some 2)) i (v none)) := by
    unfold CofIndex.Point BoundsTo; firstOrder
  have m := e.sep d.model d.alpha ![C,Ν,F] (by
    intro i; fin_cases i; exact b.mem; exact d.alpha; exact f.mem)
  apply (Omega.closed_iff m).mp
  refine ⟨fun _ t=>(mem_sep.mp t).1,?_,?_⟩
  · intro z h
    obtain ⟨i,j,x,u,q,r⟩ := d.unbounded f h
    obtain ⟨l,s,t,p⟩ := (Omega.unbounded_iff.mpr b.unbounded) _ j
    obtain ⟨y,a,g⟩ := d.point f s
    exact ⟨_,a,d.point_mono u a q g ((d.ordinal.mem s).isTransitive _ t) r,
      mem_sep.mpr ⟨a,_,p,g⟩⟩
  intro z h ne q
  obtain ⟨j,hj,b',a,p,g⟩ := d.unbounded f h
  obtain ⟨i,⟨v,x,l,w,u⟩,r⟩ := mem_wf.has_min
    {i | i ∈ Λ ∧ ∃ x ∈ Ν, CofIndex.Point Ν F i x ∧ z ⊆ x}
      ⟨_,hj,_,a,p,(d.ord.mem a).isTransitive _ g⟩
  have lower (t) (t₀ : t ∈ i) :
      ∃ s ∈ i, t ∈ s ∧ s ∈ C ∧ ∃ y ∈ z, y ∈ Ν ∧ CofIndex.Point Ν F s y := by
    have a' := d.ordinal.isTransitive _ v t₀
    obtain ⟨p,k,d'⟩ := d.point f a'
    have low : p ∈ z := by
      rcases (d.ord.mem k).mem_trichotomous (d.ord.mem h) with g|g|g
      · exact g
      · exact (r _ ⟨a',_,k,d',fun _ s=>g.symm ▸ s⟩ t₀).elim
      exact (r _ ⟨a',_,k,d',(d.ord.mem k).isTransitive _ g⟩ t₀).elim
    obtain ⟨y,o,s,j⟩ := q _ low
    obtain ⟨g,m,n,a⟩ := mem_sep.mp j
    have high : t ∈ m := by
      rcases (d.ordinal.mem a').mem_trichotomous (d.ordinal.mem (b.sub n)) with z|z|z
      · exact z
      · exact (mem_irrefl _ (d.point_mono g k a d' (fun _ t=>z ▸ t) s)).elim
      exact (mem_irrefl _ (d.point_mono g k a d' ((d.ordinal.mem a').isTransitive _ z) s)).elim
    have up : m ∈ i := by
      rcases (d.ordinal.mem (b.sub n)).mem_trichotomous (d.ordinal.mem v) with e|e|e
      · exact e
      · exact (mem_irrefl _ (d.point_mono l g w a (fun _ t=>e.symm ▸ t) (u o))).elim
      exact (mem_irrefl _ (d.point_mono l g w a
        ((d.ordinal.mem (b.sub n)).isTransitive _ e) (u o))).elim
    exact ⟨_,up,high,n,_,o,g,a⟩
  have hi : Omega.Unbounded i C := by
    intro t n
    obtain ⟨s,a,g,q,_⟩ := lower t n
    exact ⟨s,a,g,q⟩
  have ni : Limit.NoLast i := by
    refine ⟨?_,fun t n=>by obtain ⟨s,a,g,_⟩ := hi t n; exact ⟨s,a,g⟩⟩
    obtain ⟨z,h,_⟩ := ne.1
    by_contra k
    exact w.2 _ (u h) (fun _ a=> (k ⟨_,a,rfl⟩).elim)
  have inC := ((Omega.closed_iff b.mem).mpr b).2.2 _ v ni hi
  rcases ((d.ord.mem h).subset_iff_eq_or_mem (d.ord.mem l)).mp u with e|e
  · exact mem_sep.mpr ⟨h,_,inC,e.symm ▸ w⟩
  exfalso
  apply w.2 _ e
  intro t t₀ y y₀ g
  obtain ⟨_,_,s,_,_,j,_,a⟩ := lower t t₀
  exact (d.ord.mem h).mem_trans (a.1 _ s _ y₀ g) j

end Clubs
end
end V3Invariant
