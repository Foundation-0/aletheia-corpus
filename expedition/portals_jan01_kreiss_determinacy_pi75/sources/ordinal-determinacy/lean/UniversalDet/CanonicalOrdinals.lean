import UniversalDet.ClubCriterion
import UniversalDet.FixedExtract
import UniversalDet.MeasureInput

/-! §8. A test-by-test recovery suffices for all ordinal subsets.
There is no choice of a uniform representative for the functions. -/
namespace UniversalDet.ClubGame
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Successor Companion Order
variable {s : Presentation} {D U G H P R Y S : Z} {δ : Ord} {N : Z → Expanded}
    {L : Language}

theorem absorb (a : Side s U D P R G H Y δ N L) (b : Side s U D P R H G Y δ N L)
    (detect : Detects a.base.tower N) (high : Abundant (extension D G))
    (dec : Decisions D (extension D G)) (hs : S ∈ D) (sub : S ⊆ Y) :
    S ∈ (N (extension D G)).carrier := by
  apply detect _ ⟨a.base.sub hs,fun _ h => a.base.ordinal.mem (sub h)⟩
  apply fixed_of_tests a hs sub
  rintro f hf ⟨α,hα⟩
  obtain ⟨i,g,hg,hfg,hgf⟩ := agree_stage a b hf hα
  obtain ⟨X,hx,small,T,ht,_,hit⟩ := Fixed.extract a.joint high i (abundant_at b i)
    a.base.bound hs hf hg hfg hgf
  exact decided a.base high dec hf hs hx small ht hit

theorem ordinal_subsets (u : Presented s U D G P R) (cnt : (U : Set Z).Countable) (dc : DC D)
    (cuts : Limit.CommonCuts s U D P R) (sp : Splices s D P R) (lit : Successor.Literature N L)
    (detect : Detection N) (games : AllGroundGames D (extension D G)) :
    Measure.OrdinalEquality D (N (extension D G)).carrier := by
  obtain ⟨H,c⟩ := Joint.exists_over u cnt dc (uniform_cuts cuts)
  have large := large_of_common u cuts
  have berkeley := (lit _ c.model c.small large).1
  have high := abundant c.model.1 large berkeley
  have dec := decide u.union.model c.model.1 u.sub (u.old dc c.cuts) high.towers games
  intro η hη S hs sub
  let Y := (η+1).toZFSet
  have hy : Y ∈ D := by
    unfold Y
    rw [Ordinal.toZFSet_add_one]
    exact u.union.model.adjoin hη hη
  have ne : Y.Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ η)⟩
  have le : S ⊆ Y := fun _ h => (isOrdinal_toZFSet _).isTransitive _
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ η)) (sub h)
  obtain ⟨d,lt,low,k⟩ := cuts _ hy
  have tag : Tag s U D P R d := ⟨low,k⟩
  have bd : Y.rank < d := (Ordinal.rank_toZFSet _).trans_lt lt
  obtain ⟨a,det⟩ := detecting c tag sp cuts hy (isOrdinal_toZFSet _) ne bd lit detect
  obtain ⟨b,_⟩ := detecting c.swap tag sp cuts hy (isOrdinal_toZFSet _) ne bd lit detect
  exact absorb a b det high dec hs le

end
end UniversalDet.ClubGame
