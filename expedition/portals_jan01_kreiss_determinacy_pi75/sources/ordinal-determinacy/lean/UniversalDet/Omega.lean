import UniversalDet.OmegaInter

/-!
# The normal ω-club filter

All families tested for diagonal closure or completeness are graphs
belonging to W. Single-set membership in the filter is formalized by
Trace on internal subsets, or equivalently by membership in traceSet.
The latter belongs to W and is OD from the single parameter κ.
-/
namespace UniversalDet.Omega
noncomputable section
open ZFSet Order
variable {W I F S T : Z} {κ μ : Ord}

def tail (κ μ : Ord) := κ.toZFSet.sep fun a => μ.toZFSet ∈ a

def meet (W : Z) (κ : Ord) (I F : Z) := κ.toZFSet.sep fun x =>
  ∀ i ∈ I, ∀ S ∈ W, pair i S ∈ F → x ∈ S

theorem meet_mem (m : ModelsZF W) (b : Big W κ) (hi : I ∈ W) (hf : F ∈ W) :
    meet W κ I F ∈ W := by
  have h : Expressible (fun M (v : Option (Fin 2) → Z) =>
      ∀ i ∈ v (some 0), ∀ S ∈ M, pair i S ∈ v (some 1) → v none ∈ S) := by
    firstOrder
  exact h.sep m b.card.1 ![I,F] (by intro j; fin_cases j; exact hi; exact hf)

theorem Big.tail (b : Big W κ) (m : ModelsZF W) (lt : μ < κ) :
    Club W κ (Omega.tail κ μ) := by
  have c : Expressible (fun _ (v : Option (Fin 1) → Z) => v (some 0) ∈ v none) :=
    Expressible.member _ _
  refine ⟨c.sep m b.card.1 (fun _ => μ.toZFSet) (fun _ => b.low m lt),sep_subset,?_,?_⟩
  · intro β hβ
    have h := (b.limit m).succ_lt (max_lt hβ lt)
    exact ⟨_,h,(le_max_left β μ).trans_lt (lt_succ _),mem_sep.mpr
      ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr h,Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((le_max_right β μ).trans_lt (lt_succ _))⟩⟩
  intro a ha lim h
  obtain ⟨i,hi,_,e⟩ := h _ lim.pos
  have lo := Ordinal.toZFSet_mem_toZFSet_iff.mp (mem_sep.mp e).2
  exact mem_sep.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr ha,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (lo.trans hi)⟩

theorem Big.top (b : Big W κ) (m : ModelsZF W) : Club W κ κ.toZFSet := by
  refine ⟨b.card.1,fun _ e => e,?_,fun _ h _ _ => Ordinal.toZFSet_mem_toZFSet_iff.mpr h⟩
  intro β hβ
  have h := (b.limit m).succ_lt hβ
  exact ⟨_,h,lt_succ _,Ordinal.toZFSet_mem_toZFSet_iff.mpr h⟩

theorem Family.complete (f : Family W κ μ.toZFSet F) (m : ModelsZFC W) (b : Big W κ)
    (lt : μ < κ) : Trace W κ (meet W κ μ.toZFSet F) := by
  apply ((f.diagonal m b).inter (b.tail m.1 lt).trace m b).mono
  intro x hx
  obtain ⟨d,t⟩ := mem_inter.mp hx
  obtain ⟨α,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (mem_sep.mp t).1
  refine mem_sep.mpr ⟨(mem_sep.mp t).1,?_⟩
  intro i hi
  exact (mem_sep.mp d).2 i ((isOrdinal_toZFSet α).isTransitive _ (mem_sep.mp t).2 hi) hi

theorem Big.proper (b : Big W κ) (m : ModelsZFC W) : ¬ Trace W κ ∅ := by
  intro s
  obtain ⟨_,_,_,_,k⟩ := s.unbounded m b b.uncountable
  exact notMem_empty _ k

theorem Trace.disjoint (s : Trace W κ S) (t : Trace W κ T) (m : ModelsZFC W)
    (b : Big W κ) (disj : ∀ x ∈ S, x ∉ T) : False := by
  obtain ⟨_,_,_,_,e⟩ := (s.inter t m b).unbounded m b b.uncountable
  exact disj _ (mem_inter.mp e).1 (mem_inter.mp e).2

/-- A normal, nonprincipal, κ-complete filter with the club and
cofinality-ω conclusions made explicit. -/
structure Normal (W : Z) (κ : Ord) : Prop where
  proper : ¬ Trace W κ ∅
  top : Trace W κ κ.toZFSet
  mono : ∀ {S T}, Trace W κ S → S ⊆ T → Trace W κ T
  inter : ∀ {S T}, Trace W κ S → Trace W κ T → Trace W κ (S ∩ T)
  unbounded : ∀ {S}, Trace W κ S → ∀ {β}, β < κ →
    ∃ a < κ, β < a ∧ CofOmega W a ∧ a.toZFSet ∈ S
  clubs : ∀ {C}, Club W κ C → Trace W κ C
  tails : ∀ {μ}, μ < κ → Trace W κ (tail κ μ)
  complete : ∀ {μ}, μ < κ → ∀ {F}, Family W κ μ.toZFSet F →
    Trace W κ (meet W κ μ.toZFSet F)
  diagonal : ∀ {F}, Family W κ κ.toZFSet F →
    Trace W κ (Omega.diagonal W κ κ.toZFSet F)

theorem normal (m : ModelsZFC W) (b : Big W κ) : Normal W κ :=
  ⟨b.proper m,(b.top m.1).trace,fun s => s.mono,fun s t => s.inter t m b,
    fun s _ h => s.unbounded m b h,fun c => c.trace,fun h => (b.tail m.1 h).trace,
    fun h _ f => f.complete m b h,fun f => f.diagonal m b⟩

end
end UniversalDet.Omega
