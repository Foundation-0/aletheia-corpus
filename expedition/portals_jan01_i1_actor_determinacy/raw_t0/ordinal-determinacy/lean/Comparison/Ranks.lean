import Comparison.Decode
import UniversalDet.IterationRank

/-! Obtain an ordinal-valued graph in D from the absence of a
D-sequence following the relation. Uses DC in D on the unlabelled
part, then the actual set ranks of the unique labels. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Search.Code.Foundation Forcing
variable {S R G x y k : Z}

def NoPath (D S R : Z) :=
  ∀ w : Play (Letter S), playZ w ∈ D → (∀ n, pair (w n).val (w (n+1)).val ∈ R) → False

theorem good (m : ModelsZF D) (dc : DC D) (hs : S ∈ D) (hr : R ∈ D)
    (h : NoPath D S R) : S ⊆ Good D S R := by
  intro x hx
  by_contra bad
  let A := S \ Good D S R
  have ha := m.difference hs (good_in m hs hr)
  have total (y : Z) (hy : y ∈ A) : ∃ z ∈ A, pair y z ∈ R := by
    obtain ⟨e,q⟩ := mem_sdiff.mp hy
    obtain ⟨z,hz,r,t⟩ := bad_child m hs hr e q
    exact ⟨_,mem_sdiff.mpr ⟨hz,t⟩,r⟩
  obtain ⟨w,hw,_,e⟩ := dc A ha R hr total ⟨x,mem_sdiff.mpr ⟨hx,bad⟩⟩
  exact h (fun n => ⟨_,(mem_sdiff.mp (w n).property).1⟩) hw e

def rankTable (D S R G : Z) :=
  filterPairs (prod S G) fun x k => ∃ u ∈ D, Label D S R x u ∧ Iteration.RankIs D u k

theorem rankTable_mem (m : ModelsZF D) (hs : S ∈ D) (hr : R ∈ D) (hg : G ∈ D) :
    rankTable D S R G ∈ D := by
  let j := fun i : Fin 2 => some (some (some i))
  have code : Expressible (fun V (v : Option (Option (Option (Fin 2))) → Z) =>
      ∃ u ∈ V, Label V (v (j 0)) (v (j 1)) (v (some none)) u ∧ Iteration.RankIs V u (v none)) := by
    apply Expressible.bound
    apply Expressible.conj
    · unfold Label Labels
      firstOrder
    · apply Iteration.rank_is
  obtain ⟨φ,p⟩ := code
  have env : InModel D ![S,R] := by intro i; fin_cases i; exact hs; exact hr
  have t := m.product hs hg
  apply m.filter t _ _ env φ
  intro x hx y hy z hz
  exact p D m.trans _ _ (((env.cons (m.trans _ t hz)).cons hx).cons hy)

theorem rank_entry (m : ModelsZF D) (hg : G ∈ D) :
    pair x k ∈ rankTable D S R G ↔
      (x ∈ S ∧ k ∈ G) ∧ ∃ u ∈ D, Label D S R x u ∧ k = u.rank.toZFSet := by
  rw [rankTable,pair_filterPairs,pair_mem_prod]
  apply and_congr_right
  intro e
  exact exists_congr fun u => and_congr_right fun hu =>
    and_congr Iff.rfl (Iteration.rankIs_iff m hu (m.trans _ hg e.2))

structure Ranking (S R G F : Z) : Prop where
  ord : G.IsOrdinal
  fn : IsFunc S G F
  decreases : ∀ {x y a b : Z}, pair x y ∈ R → pair x a ∈ F → pair y b ∈ F → b ∈ a

theorem rank_exists (m : ModelsZF D) (dc : DC D) (hs : S ∈ D) (hr : R ∈ D)
    (h : NoPath D S R) : ∃ G ∈ D, ∃ F ∈ D, Ranking S R G F := by
  obtain ⟨A,ha,eq⟩ := allLabels m hs hr
  have hg := m.rankOrdinal ha
  have entry := fun {x k : Z} => rank_entry (S := S) (R := R) (x := x) (k := k) m hg
  refine ⟨_,hg,_,rankTable_mem m hs hr hg,isOrdinal_toZFSet _,⟨?_,?_⟩,?_⟩
  · unfold rankTable filterPairs
    exact sep_subset
  · intro x hx
    have ok := good m dc hs hr h hx
    obtain ⟨u,hu,t⟩ := (good_iff.mp ok).2
    have ub := Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (rank_lt_of_mem ((eq u).mpr ⟨hu,x,ok,t⟩))
    refine ⟨_,entry.mpr ⟨⟨hx,ub⟩,u,hu,t,rfl⟩,?_⟩
    intro k hk
    obtain ⟨_,v,hv,p,rfl⟩ := entry.mp hk
    rw [Label.unique m hx hv hu p t]
  · intro x y a b e f g
    obtain ⟨⟨hx,_⟩,u,hu,p,rfl⟩ := entry.mp f
    obtain ⟨⟨hy,_⟩,v,hv,q,rfl⟩ := entry.mp g
    obtain ⟨z,hz,t⟩ := p.next hx hu hy e
    rw [Label.unique m hy hv (m.trans _ hu hz) q t]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem hz)

theorem Ranking.index (r : Ranking S R G F)
    (total : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pair x y ∈ R ∨ pair y x ∈ R) :
    Index S G F := by
  refine ⟨r.ord,r.fn,?_⟩
  intro x y k a b
  by_contra ne
  rcases total x (pair_mem_prod.mp (r.fn.1 a)).1 y (pair_mem_prod.mp (r.fn.1 b)).1 ne with t|t
  · exact mem_irrefl _ (r.decreases t a b)
  · exact mem_irrefl _ (r.decreases t b a)

end
end UniversalDet.TA
