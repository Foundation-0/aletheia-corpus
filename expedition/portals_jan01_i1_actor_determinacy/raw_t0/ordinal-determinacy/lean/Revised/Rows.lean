import Expanded.Outer

/-! Stability of the actual rows under bounded changes. A sign can be
read back from the pair of verdicts, without countable completeness. -/
namespace UniversalDet.Revised.Rows
noncomputable section
open ZFSet Forcing Iteration Search.Code TA Boundary MitchellChoice
open Expanded Expanded.Indexing
variable {W I A B U X Y S F d h i : Z} {κ : Ord}

theorem same (u : FiniteUltra W I U) (a : A ∈ powers W I) (b : B ∈ powers W I)
    (t : S ∈ U) (e : ∀ i ∈ S, i ∈ A ↔ i ∈ B) : A ∈ U ↔ B ∈ U := by
  constructor
  · intro p
    apply u.upward _ (u.inter _ t _ p) _ b
    intro j l
    exact (e _ (mem_inter.mp l).1).mp (mem_inter.mp l).2
  intro p
  apply u.upward _ (u.inter _ t _ p) _ a
  intro j l
  exact (e _ (mem_inter.mp l).1).mpr (mem_inter.mp l).2

theorem sign (u : FiniteUltra W I U) (a : A ∈ powers W I) (b : B ∈ powers W I)
    (t : S ∈ U) {P : Prop} (e : ∀ i ∈ S, i ∈ A ↔ (i ∈ B ↔ P)) :
    (A ∈ U ↔ B ∈ U) ↔ P := by
  constructor
  · intro k
    by_contra n
    have hit {C : Z} (m : C ∈ U) : C.Nonempty := by
      by_contra l
      have z : C = ∅ := by
        ext x
        exact iff_of_false (fun w => l ⟨x,w⟩) (notMem_empty _)
      exact u.proper (z ▸ m)
    rcases u.decides _ a with l|l
    · obtain ⟨i,r⟩ := hit (u.inter _ t _ (u.inter _ l _ (k.mp l)))
      obtain ⟨z,g⟩ := mem_inter.mp r
      exact n (((e i z).mp (mem_inter.mp g).1).mp (mem_inter.mp g).2)
    rcases u.decides _ b with m|m
    · obtain ⟨i,r⟩ := hit (u.inter _ l _ (k.mpr m))
      exact (mem_sdiff.mp (mem_inter.mp r).1).2 (mem_inter.mp r).2
    obtain ⟨i,r⟩ := hit (u.inter _ t _ (u.inter _ l _ m))
    obtain ⟨z,g⟩ := mem_inter.mp r
    exact (mem_sdiff.mp (mem_inter.mp g).1).2
      ((e i z).mpr (iff_of_false (mem_sdiff.mp (mem_inter.mp g).2).2 n))
  intro p
  exact same u a b t fun i j => (e i j).trans ⟨fun h => h.mpr p,fun h => iff_of_true h p⟩

theorem bounded (m : ModelsZF W) (k : CardinalIn W κ) (big : Ordinal.omega0 ≤ κ)
    (reg : RegularBound W κ) (c : Coordinates κ.toZFSet F d) (hf : F ∈ W)
    (u : Named.Uniform W κ.toZFSet U) (hi : i ∈ κ.toZFSet) (hh : h ∈ κ.toZFSet)
    (agree : ∀ j ∈ κ.toZFSet, h ⊆ j → (j ∈ X ↔ j ∈ Y))
    (a : pair i A ∈ lines W κ.toZFSet F X) (b : pair i B ∈ lines W κ.toZFSet F Y) :
    A ∈ U ↔ B ∈ U := by
  obtain ⟨_,f,l⟩ := (Named.uniform_iff m k big reg).mp u
  obtain ⟨v,hv,q⟩ := c.tail m k.1 reg hf hh
  apply same f (pair_mem_prod.mp (pair_filterPairs.mp a).1).2
    (pair_mem_prod.mp (pair_filterPairs.mp b).1).2 (l v hv)
  intro j hj
  obtain ⟨z,g⟩ := mem_sep.mp hj
  rw [c.tests (isOrdinal_toZFSet _) hi z a,c.tests (isOrdinal_toZFSet _) hi z b]
  exact agree _ (value c.2.2.1.1 (pair_mem_prod.mpr ⟨hi,z⟩)) (q j z g i hi)

end
end UniversalDet.Revised.Rows
