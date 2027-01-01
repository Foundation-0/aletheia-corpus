import UniversalDet.SuccessorDescent
import UniversalDet.SuccessorInput

/-!
# Successor rule over a countable presentation

The hypotheses are the actual structural cuts, the splicing property,
dependent choice in the ground, and the external literature listed in
SearchLedger, SuccessorStep, SuccessorLedger. No existence of another
generic or assertion of common carrier membership is an input.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Order
variable {s : Presentation} {U D G H P R : Z} {N : Z → Expanded} {L : Language}

theorem ordinals_in (c : Joint s U D P R G H) (cuts : Limit.CommonCuts s U D P R)
    (sp : Splices s D P R) (lit : Literature N L)
    (S : Z) (hs : OrdSet (N (extension D G)).carrier S) : S ∈ D := by
  obtain ⟨u,k,_⟩ := lit _ c.model c.small (large_of_common c.left cuts)
  obtain ⟨v,l,_⟩ := lit _ c.swap.model c.swap.small (large_of_common c.right cuts)
  have hr := c.left.ordinals (c.model.1.rankOrdinal (u.canonical.describes.sub hs.1))
  let Y := (S.rank+1).toZFSet
  have hy : Y ∈ D := by
    unfold Y
    rw [Ordinal.toZFSet_add_one]
    exact c.left.union.model.adjoin hr hr
  have ne : Y.Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ S.rank)⟩
  have sub : S ⊆ Y := by
    intro x hx
    rw [← (hs.2 x hx).toZFSet_rank_eq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((rank_lt_of_mem hx).trans (lt_succ S.rank))
  obtain ⟨δ,lt,h,e⟩ := cuts (S.rank+1) hy
  have tag : Tag s U D P R δ := ⟨h,e⟩
  have low : Y.rank < δ := (Ordinal.rank_toZFSet _).trans_lt lt
  obtain ⟨a⟩ := Side.assemble c tag sp cuts hy (isOrdinal_toZFSet _) ne low u.canonical.toInner k
  obtain ⟨b⟩ := Side.assemble c.swap tag sp cuts hy (isOrdinal_toZFSet _) ne low v.canonical.toInner l
  exact a.capture b hs sub ((lt_succ S.rank).trans lt)

variable (u : Presented s U D G P R) (cnt : (U : Set Z).Countable) (dc : DC D)
    (cuts : Limit.CommonCuts s U D P R) (sp : Splices s D P R) (lit : Literature N L)
include u cnt dc cuts sp lit

theorem identify_universal : (N (extension D G)).carrier = next s L D := by
  have h := uniform_cuts cuts
  obtain ⟨H,c⟩ := Joint.exists_over u cnt dc h
  have b := (lit _ c.model c.small (large_of_common u cuts)).1
  exact identify u cnt h b.canonical (ordinals_in c cuts sp lit)

theorem independent (gen : Generic U P R H) :
    (N (extension D G)).carrier = (N (extension D H)).carrier := by
  have v : Presented s U D H P R := { u with generic := gen }
  exact (identify_universal u cnt dc cuts sp lit).trans
    (identify_universal v cnt dc cuts sp lit).symm

theorem subset_universal : (N (extension D G)).carrier ⊆ D := by
  rw [identify_universal u cnt dc cuts sp lit]
  exact sep_subset

theorem step_universal : Step D (next s L D) := by
  have large := large_of_common u cuts
  have small := extension_countable (show (D : Set Z).Countable from
    cnt.mono (fun _ h => u.trans _ u.ground h)) G
  obtain ⟨b,_,p⟩ := lit _ (u.model ((uniform_cuts cuts).one u.generic)) small large
  exact step_of_identity u b.canonical.toInner large p (identify_universal u cnt dc cuts sp lit)

theorem source_universal (sol : Solovay (extension D G)) :
    Source (extension D G) (next s L D) := by
  have m := u.model ((uniform_cuts cuts).one u.generic)
  have small := extension_countable (show (D : Set Z).Countable from
    cnt.mono (fun _ h => u.trans _ u.ground h)) G
  exact (lit _ m small (large_of_common u cuts)).1.source sol
    (identify_universal u cnt dc cuts sp lit)

end
end UniversalDet.Successor
