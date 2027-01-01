import UniversalDet.CompanionRestrict
import UniversalDet.SearchNeeman
import UniversalDet.DefBinder

/-! A collapse generic meets every ground request for a next symbol
arbitrarily late. Requests may depend on the entire initial segment.
The conditions are arbitrary finite partial maps, allowing holes. -/
namespace UniversalDet.Foundations.Schedule
noncomputable section
open ZFSet Search.Code Search.Code.Collapse Companion
variable {M X p R g : Z} {δ : Ord}

theorem index_bound (h : finite p) : ∃ n : ℕ, ∀ i : ℕ, ∀ y, pair (natZ i) y ∈ p → i < n := by
  obtain ⟨l,h⟩ := h
  simp only [h]
  clear h
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons z l ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases hz : ∃ j : ℕ, ∃ y, pair (natZ j) y = z
    · obtain ⟨j,y,rfl⟩ := hz
      refine ⟨max (j+1) n,?_⟩
      intro i t h
      rcases List.mem_cons.mp h with k|k
      · obtain rfl := natZ_inj.mp (pair_inj.mp k).1
        exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      · exact lt_of_lt_of_le (hn i t k) (le_max_right _ _)
    · exact ⟨n,fun i t h => hn i t ((List.mem_cons.mp h).resolve_left
        fun e => hz ⟨i,t,e⟩)⟩

theorem fill (hp : FiniteCollapse δ p) (d : Letter δ.toZFSet) (N : ℕ) :
    ∃ n > N, ∃ f : Play (Letter δ.toZFSet), p ⊆ posZ (prefixAt f n) := by
  classical
  have pick (i : ℕ) : ∃ a : Letter δ.toZFSet, ∀ y, pair (natZ i) y ∈ p → a.val = y := by
    by_cases k : ∃ y, pair (natZ i) y ∈ p
    · obtain ⟨y,h⟩ := k
      exact ⟨⟨y,(pair_mem_prod.mp (hp.2.2 h)).2⟩,fun _ e => hp.2.1 h e⟩
    · exact ⟨d,fun y h => (k ⟨y,h⟩).elim⟩
  obtain ⟨n,hn⟩ := index_bound hp.1
  let f : Play (Letter δ.toZFSet) := fun i => (pick i).choose
  refine ⟨max (N+1) n,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),f,?_⟩
  intro z hz
  obtain ⟨i,hi,y,_,rfl⟩ := mem_prod.mp (hp.2.2 hz)
  obtain ⟨k,rfl⟩ := omegaZ_cases hi
  exact (Match.history_mem _ _ _).mpr ⟨k,lt_of_lt_of_le (hn _ _ hz) (le_max_right _ _),
    pair_inj.mpr ⟨rfl,((pick k).choose_spec _ hz).symm⟩⟩

theorem step (f : Play (Letter δ.toZFSet)) (n : ℕ) (a : Letter δ.toZFSet) :
    FiniteCollapse δ (insert (pair (natZ n) a.val) (posZ (prefixAt f n))) := by
  have h := OrdinalDefinition.extend (Match.history f n) a.property
  refine ⟨?_,(isFunc_iff.mp h).2.1,?_⟩
  · refine ⟨pair (natZ n) a.val :: (List.range n).map (fun i => pair (natZ i) (f i).val),?_⟩
    intro z
    simp only [mem_insert_iff,Match.history_mem,List.mem_cons,List.mem_map,List.mem_range]
    exact or_congr Iff.rfl (exists_congr fun i => and_congr Iff.rfl eq_comm)
  · intro z hz
    obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp (h.1 hz)
    obtain ⟨k,_,rfl⟩ := natZ_cases hi
    exact pair_mem_prod.mpr ⟨natZ_in_omega k,hy⟩

def Responds (X R : Z) :=
  ∀ l : List (Letter X), ∃ a : Letter X, pair (posZ l) a.val ∈ R

def Request (M ω X R N p : Z) :=
  ∃ n ∈ ω, N ∈ n ∧ ∃ s ∈ M, Cut X n p s ∧
    ∃ y ∈ X, pair s y ∈ R ∧ pair n y ∈ p

theorem request_mem (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (hr : R ∈ M) (N : ℕ) :
    (neeman δ).sep (Request M omegaZ δ.toZFSet R (natZ N)) ∈ M := by
  have c : Expressible (fun D (v : Option (Fin 4) → Z) =>
    Request D (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v none)) := by
    unfold Request Cut
    firstOrder
  exact c.sep m (neeman_in m hd) ![omegaZ,δ.toZFSet,R,natZ N] (by
    intro i; fin_cases i; exact m.omega_mem; exact hd; exact hr; exact natZ_mem m N)

theorem request_dense (m : ModelsZF M) (hd : δ.toZFSet ∈ M)
    (r : Responds δ.toZFSet R) (N : ℕ) :
    Dense (FiniteCollapse δ) (fun p q => q ⊆ p)
      ((neeman δ).sep (Request M omegaZ δ.toZFSet R (natZ N))) := by
  refine ⟨fun _ h => neeman_mem.mp (mem_sep.mp h).1,?_,?_⟩
  · intro p hp
    obtain ⟨d,_⟩ := r []
    obtain ⟨n,lt,f,h⟩ := fill hp d N
    obtain ⟨a,hit⟩ := r (prefixAt f n)
    exact ⟨_,mem_sep.mpr ⟨neeman_mem.mpr (step f n a),_,natZ_in_omega n,natZ_lt.mpr lt,_,
      posZ_internal m hd _,⟨Match.history f n,fun _ e => mem_insert_of_mem _ e⟩,
      _,a.property,hit,mem_insert _ _⟩,fun _ e => mem_insert_of_mem _ (h e)⟩
  · intro p hp q hq sub
    obtain ⟨i,hi,lt,s,hs,⟨h,l⟩,y,hy,k,e⟩ := (mem_sep.mp hp).2
    exact mem_sep.mpr ⟨neeman_mem.mpr hq,i,hi,lt,s,hs,⟨h,fun _ t => sub (l _ t)⟩,
      y,hy,k,sub e⟩

end
end UniversalDet.Foundations.Schedule
