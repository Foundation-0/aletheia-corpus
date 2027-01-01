import Comparison.Lists
import Comparison.Transfer

/-! The minimum is described by its graph, including for the empty
trace. Its defining predicate uses only bounded quantifiers. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

def Hits (U s a : Z) := ∀ A ∈ s, A ∈ U → a ∈ A
def Least (I U s a : Z) := a ∈ I ∧ Hits U s a ∧ ∀ b ∈ a, ¬ Hits U s b

theorem least_exists (m : ModelsZF D) (ord : I.IsOrdinal) (u : IsMeasure D I U)
    (hs : s ∈ CountableIn D X) : ∃ a, Least I U s a := by
  obtain ⟨S,hS,ok⟩ := u.common m hs
  obtain ⟨x,hx⟩ := u.nonempty hS
  have hit : Hits U s x := fun A h k => ok A h k hx
  obtain ⟨a,⟨ha,good⟩,bad⟩ := ZFSet.mem_wf.has_min {y | y ∈ I ∧ Hits U s y}
    ⟨x,(u.parts hS).2 hx,hit⟩
  exact ⟨a,ha,good,fun y hy t => bad y ⟨ord.mem_trans hy ha,t⟩ hy⟩

theorem Least.le (p : Least I U s a) (ord : I.IsOrdinal) (hb : b ∈ I) (q : Hits U s b) :
    a ⊆ b := ((ord.mem hb).notMem_iff_subset (ord.mem p.1)).mp (fun k => p.2.2 _ k q)

theorem Least.unique (p : Least I U s a) (ord : I.IsOrdinal) (q : Least I U s b) :
    a = b := by
  rcases (ord.mem p.1).mem_trichotomous (ord.mem q.1) with h|h|h
  · exact (q.2.2 _ h p.2.1).elim
  · exact h
  · exact (p.2.2 _ h q.2.1).elim

def traces (D I : Z) := CountableIn D (powers D I)
def trace (D I M : Z) := M ∩ powers D I

theorem Context.count (c : Context D I Y M) (hm : M ∈ CountableIn D Y) :
    trace D I M ∈ traces D I :=
  subset_count c.zf hm (c.zf.intersection (countable_parts hm).1 (c.old c.algebra))
    (fun _ h => (mem_inter.mp h).1) (fun _ h => (mem_inter.mp h).2)

theorem Context.realizes_min (c : Context D I Y M) (u : IsMeasure D I U)
    (p : Least I U (trace D I M) a) : Realizes I M U a :=
  c.realizes u p.1 (fun A ha k => p.2.1 A (mem_inter.mpr ⟨ha,u.onAlgebra k⟩) k)

theorem Realizes.hits (r : Realizes I M U a) : Hits U (trace D I M) a :=
  fun A h k => (r.2 A (mem_inter.mp h).1 (mem_powers.mp (mem_inter.mp h).2).2).mpr k

def earlier (I U V s : Z) :=
  ∃ b ∈ I, Least I V s b ∧ ∃ a ∈ b, Least I U s a
def comparisonSet (D I U V : Z) := (traces D I).sep (earlier I U V)

theorem earlier_iff (ord : I.IsOrdinal) (p : Least I U s a) (q : Least I V s b) :
    earlier I U V s ↔ a ∈ b := by
  constructor
  · rintro ⟨x,_,l,y,h,k⟩
    rwa [p.unique ord k,q.unique ord l]
  · exact fun h => ⟨b,q.1,q,a,h,p⟩

theorem comparison_internal (m : ModelsZF D) (hi : I ∈ D)
    (hu : U ∈ D) (hv : V ∈ D) : comparisonSet D I U V ∈ D := by
  have p : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      earlier (v (some 0)) (v (some 1)) (v (some 2)) (v none)) := by
    unfold earlier Least Hits
    firstOrder
  exact p.sep m (countable_in m (m.power _ hi)) ![I,U,V]
    (by intro j; fin_cases j; exact hi; exact hu; exact hv)

theorem Context.min_different (c : Context D I Y M) (u : IsMeasure D I U)
    (v : IsMeasure D I V) (hu : U ∈ M) (hv : V ∈ M) (ne : U ≠ V)
    (p : Least I U (trace D I M) a) (q : Least I V (trace D I M) b) :
    a ≠ b := by
  rintro rfl
  exact ne (distinct_realizers c.large hu hv u v (c.realizes_min u p) (c.realizes_min v q))

/-- The order test is based on the ordinal-valued function itself. -/
def minimumGraph (D I U : Z) := filterPairs (prod (traces D I) I) (Least I U)

theorem minimum_internal (m : ModelsZF D) (hi : I ∈ D) (hu : U ∈ D) :
    minimumGraph D I U ∈ D := by
  have p : Expressible (fun _ (v : Option (Option (Option (Fin 2))) → Z) =>
      Least (v (some (some (some 0)))) (v (some (some (some 1)))) (v (some none)) (v none)) := by
    unfold Least Hits
    firstOrder
  obtain ⟨φ,k⟩ := p
  have w : InModel D ![I,U] := by intro j; fin_cases j; exact hi; exact hu
  have t := m.product (countable_in m (m.power _ hi)) hi
  apply m.filter t _ _ w φ
  intro x hx y hy z hz
  exact k D m.trans _ _ (((w.cons (m.trans _ t hz)).cons hx).cons hy)

theorem minimum_fn (m : ModelsZF D) (ord : I.IsOrdinal) (u : IsMeasure D I U) :
    IsFunc (traces D I) I (minimumGraph D I U) := by
  refine ⟨by unfold minimumGraph filterPairs; exact sep_subset,?_⟩
  intro x hx
  obtain ⟨y,p⟩ := least_exists m ord u hx
  exact ⟨y,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hx,p.1⟩,p⟩,
    fun _ h => Least.unique (pair_filterPairs.mp h).2 ord p⟩

end
end UniversalDet.TA
