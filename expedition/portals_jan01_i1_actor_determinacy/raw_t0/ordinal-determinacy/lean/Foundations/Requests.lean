import Foundations.CollapseSchedule

/-! The union of the generic filter is an internal total sequence.
Every internal request that has a response at every finite history
is realized at arbitrarily late indices of this one sequence. -/
namespace UniversalDet.Foundations.Schedule
noncomputable section
open ZFSet Search.Code Search.Code.Collapse Companion Forcing Iteration
variable {M X E g R : Z} {δ : Ord}

def Realizes (M : Z) (x : Play (Letter X)) :=
  ∀ R ∈ M, Responds X R → ∀ N : ℕ, ∃ n > N,
    pair (posZ (prefixAt x n)) (x n).val ∈ R

abbrev GenericMap (M : Z) (δ : Ord) (g : Z) :=
  MeetsGround M (FiniteCollapse δ) (fun p q => q ⊆ p) g

theorem generic_request (m : ModelsZF M) (hd : δ.toZFSet ∈ M)
    (k : GenericMap M δ g) (hr : R ∈ M) (r : Responds δ.toZFSet R) (N : ℕ) :
    Request M omegaZ δ.toZFSet R (natZ N) (⋃₀ g) := by
  obtain ⟨p,hp,h⟩ := k.meet _ (request_mem m hd hr N) (request_dense m hd r N)
  obtain ⟨i,hi,lt,s,hs,⟨fn,sub⟩,y,hy,e,t⟩ := (mem_sep.mp h).2
  exact ⟨i,hi,lt,s,hs,⟨fn,fun _ z => mem_sUnion_of_mem (sub _ z) hp⟩,y,hy,e,
    mem_sUnion_of_mem t hp⟩

theorem generic_total (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (ne : δ.toZFSet.Nonempty)
    (k : GenericMap M δ g) : IsFunc omegaZ δ.toZFSet (⋃₀ g) := by
  apply isFunc_iff.mpr
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,h⟩ := mem_sUnion.mp hz
    exact (k.cond _ hp).2.2 h
  · intro i a b ha hb
    obtain ⟨p,hp,h⟩ := mem_sUnion.mp ha
    obtain ⟨q,hq,e⟩ := mem_sUnion.mp hb
    obtain ⟨t,ht,l,r⟩ := k.directed _ hp _ hq
    exact (k.cond _ ht).2.1 (l h) (r e)
  · intro i hi
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain ⟨y,hy⟩ := ne
    have r : Responds δ.toZFSet (prod (Positions M δ.toZFSet) δ.toZFSet) :=
      fun l => ⟨⟨y,hy⟩,pair_mem_prod.mpr ⟨position m hd l,hy⟩⟩
    obtain ⟨j,_,lt,s,_,⟨fn,sub⟩,_⟩ :=
      generic_request m hd k (m.product (positions_in m hd) hd) r n
    obtain ⟨a,ha,e⟩ := (isFunc_iff.mp fn).2.2 _ lt
    exact ⟨a,ha,sub _ e⟩

theorem schedule (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (ne : δ.toZFSet.Nonempty)
    (col : Collapsed M δ E) :
    ∃ x : Play (Letter δ.toZFSet), Tracks E _ x ∧ Realizes M x := by
  obtain ⟨em,_,g,k,_,v⟩ := col
  have b : Forcing.Base M (neeman δ) (reverse (neeman δ)) := ⟨m,reverse_order m (neeman_in m hd)⟩
  have hg : g ∈ E := by
    rw [Small.extension_eq (raw_valuation v m.trans).universe_eq]
    exact b.generic_mem (reverse_generic (fun _ => neeman_mem) k)
  obtain ⟨x,eq⟩ := isFunc_iff_play.mp (generic_total m hd ne k)
  refine ⟨x,show playZ x ∈ E by rw [eq]; exact em.1.union _ hg,?_⟩
  intro R hr r N
  have a := generic_request m hd k hr r N
  rw [← eq] at a
  obtain ⟨i,hi,lt,s,_,cut,y,_,hit,e⟩ := a
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  rw [← (cut_play x n).mp cut,← (at_nat x n).mp e] at hit
  exact ⟨n,natZ_lt.mp lt,hit⟩

theorem hits (m : ModelsZF M) (hx : X ∈ M) {x : Play (Letter X)}
    (r : Realizes M x) (a : Letter X) (N : ℕ) : ∃ n > N, x n = a := by
  have h := m.product (positions_in m hx) (m.sing (m.trans _ hx a.property))
  obtain ⟨n,lt,e⟩ := r _ h (fun l =>
    ⟨a,pair_mem_prod.mpr ⟨position m hx l,mem_singleton.mpr rfl⟩⟩) N
  exact ⟨n,lt,Subtype.ext (mem_singleton.mp (pair_mem_prod.mp e).2)⟩

end
end UniversalDet.Foundations.Schedule
