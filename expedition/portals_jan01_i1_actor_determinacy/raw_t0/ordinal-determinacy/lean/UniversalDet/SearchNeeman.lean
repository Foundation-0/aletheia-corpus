import UniversalDet.SearchBerkeley

/-! The order used for the Neeman application is the collapse **of**
θ. The higher full collapse used in the comparison collapses **below**
δ, a different ordinal chosen after the support. -/
namespace UniversalDet.Search.Code.Collapse
noncomputable section
open ZFSet UniversalDet.Search.Code.Small
variable {M p : Z} {θ : Ord} {N : Z → Expanded} {L : Language}

def neeman (θ : Ord) := (prod omegaZ θ.toZFSet).powerset.sep (FiniteCollapse θ)

theorem neeman_mem : p ∈ neeman θ ↔ FiniteCollapse θ p :=
  ⟨fun h => (mem_sep.mp h).2,fun h => mem_sep.mpr ⟨mem_powerset.mpr h.2.2,h⟩⟩

theorem neeman_in (m : ModelsZF M) (hθ : θ.toZFSet ∈ M) : neeman θ ∈ M := by
  have h := m.product m.omega_mem hθ
  have eq : neeman θ = ((prod omegaZ θ.toZFSet).powerset ∩ M).sep
      (fun p => FiniteIn M omegaZ p ∧ UniqueValues p) := by
    ext p
    rw [neeman_mem,mem_sep,mem_inter,mem_powerset]
    constructor
    · intro k
      have hp := Forcing.finite_mem m k.1 (fun _ z => m.trans _ h (k.2.2 z))
      exact ⟨⟨k.2.2,hp⟩,(finite_iff m hp).mpr k.1,k.2.1⟩
    · exact fun k => ⟨(finite_iff m k.1.2).mp k.2.1,k.2.2,k.1.1⟩
  have e : Expressible (fun W (v : Option (Fin 1) → Z) =>
      FiniteIn W (v (some 0)) (v none) ∧ UniqueValues (v none)) := by
    apply Expressible.conj
    · unfold FiniteIn
      firstOrder
    exact unique_expressible none
  rw [eq]
  exact e.sep m (m.power _ h) (fun _ => omegaZ) (fun _ => m.omega_mem)

theorem neeman_top (θ : Ord) : Forcing.IsTop (neeman θ) (reverse (neeman θ)) ∅ := by
  have h : (∅ : Z) ∈ neeman θ := neeman_mem.mpr
    ⟨⟨[],by simp⟩,fun _ _ _ h => (notMem_empty _ h).elim,fun _ z => (notMem_empty _ z).elim⟩
  exact ⟨h,fun _ hp => reverse_mem.mpr ⟨hp,h,fun _ z => (notMem_empty _ z).elim⟩⟩

theorem neeman_extensions (m : ModelsZF M) (θ : Ord) :
    Includes M (neeman θ) (reverse (neeman θ)) (Collapsed M θ) := by
  rintro E ⟨_,_,g,hg,_,h⟩
  exact ⟨g,reverse_generic (fun _ => neeman_mem) hg,
    (Iteration.raw_valuation h m.trans).universe_eq⟩

theorem pairs (m : ModelsZFC M) (count : (M : Set Z).Countable)
    (base : Canonical M N L) (high : High M N L) (hθ : θ.toZFSet ∈ M)
    (preserve : PreservesZFC M (neeman θ) (reverse (neeman θ))) :
    HasPairs (N M).carrier M (Collapsed M θ) :=
  pairs_at_order m count base high (reverse_order m.1 (neeman_in m.1 hθ))
    (neeman_top θ) preserve (neeman_extensions m.1 θ)

end
end UniversalDet.Search.Code.Collapse
