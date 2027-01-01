import Continuum.PatchRule
namespace CanonicalContinuum.Matrix
open ZFSet UniversalDet UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M A L U V B C X Y Z' D E F H J i j k x y z : Z}
variable {K R S t u W : Z}

def Initial (A L U B K x : Z) :=
  ∀ j ∈ K, j ∈ A → j ∉ U → (j ∈ x ↔ bit L U B j x)

def OnBranch (A L U K V R t x : Z) :=
  ∀ i ∈ A, i ∉ K → i ∉ V → Past L (U ∩ K) i x t → (i ∈ x ↔ bit L V R i x)

/-- At an early cell every retained assignment with the indicated local
history has the same value as a member of the chosen slice. -/
theorem early_rule (b : Split M A L U B) (r : Split M A L V R)
    (inc : R ⊆ slice B U K t) (lo : Lower L K) (hx : x ∈ space M A)
    (a : Initial A L U B K x) (hi : i ∈ A) (k : i ∈ K) (v : i ∉ V)
    (h : Past L (U ∩ K) i x t) (w : i ∈ U → (i ∈ x ↔ i ∈ t)) :
    i ∈ x ↔ bit L V R i x := by
  obtain ⟨y,hy,_⟩ := r.total _ hx
  obtain ⟨p,q⟩ := mem_sep.mp (inc hy)
  have l := b.early lo a p k hi
    (fun j jh z => (h j jh z).trans (q j jh).symm)
    (fun u => (w u).trans (q i (mem_inter.mpr ⟨u,k⟩)).symm)
  exact r.of_trace hi v ⟨y,hy,l⟩

theorem branch_trace (b : Split M A L U B) (r : Split M A L V R)
    (inc : R ⊆ slice B U K t) (lo : Lower L K) (hx : x ∈ space M A)
    (a : Initial A L U B K x) (h : OnBranch A L U K V R t x)
    (hi : i ∈ A) (k : i ∉ K) (match' : Past L (U ∩ K) i x t) :
    Traces A L B i x := by
  have sub : R ⊆ B := fun _ e => sep_subset (inc e)
  apply Traces.weaken _ sub
  refine r.realize hx hi ?_ (fun v => h i hi k v match')
  intro j hj l v
  have p : Past L (U ∩ K) j x t := fun _ m e => match' _ m (b.frame.trans e l)
  by_cases q : j ∈ K
  · exact early_rule b r inc lo hx a hj q v p
      (fun u => match' j (mem_inter.mpr ⟨u,q⟩) l)
  exact h j hj q v p

theorem branch_member (b : Split M A L U B) (r : Split M A L V R)
    (inc : R ⊆ slice B U K t) (lo : Lower L K) (hx : x ∈ space M A)
    (a : Initial A L U B K x) (h : OnBranch A L U K V R t x)
    (w : Agree (U ∩ K) x t) : x ∈ R := by
  apply (r.valid hx).mpr
  intro i hi v
  have p : Past L (U ∩ K) i x t := fun _ j _ => w _ j
  by_cases k : i ∈ K
  · exact early_rule b r inc lo hx a hi k v p (fun u => w _ (mem_inter.mpr ⟨u,k⟩))
  exact h _ hi k v p

theorem branches (r : Split M A L V R) (s : Split M A L V S)
    (vu : V ⊆ U) (o : Overlap A L U K t u R S)
    (hx : x ∈ bodyOf M A ((U ∩ K) ∪ V) (patch L U B K V R S t u)) :
    Initial A L U B K x ∧ OnBranch A L U K V R t x ∧ OnBranch A L U K V S u x := by
  obtain ⟨m,h⟩ := mem_sep.mp hx
  refine ⟨?_,?_,?_⟩
  · intro i a hi l
    have n : i ∉ (U ∩ K) ∪ V := by
      intro c
      rcases mem_union.mp c with p|p
      · exact l (mem_inter.mp p).1
      exact l (vu p)
    exact (h i hi n).trans (choose_yes a)
  · intro i hi k v e
    have n : i ∉ (U ∩ K) ∪ V :=
      fun p => (mem_union.mp p).elim (fun c => k (mem_inter.mp c).2) v
    exact (h i hi n).trans (by simp [patch,chooseRule,k,e])
  intro i hi k v e
  have n : i ∉ (U ∩ K) ∪ V :=
    fun p => (mem_union.mp p).elim (fun c => k (mem_inter.mp c).2) v
  apply (h i hi n).trans
  by_cases a : Past L (U ∩ K) i x t
  · simpa [patch,chooseRule,k,a] using overlap_bits r s o hi k v m a e
  simp [patch,chooseRule,k,a,e]

/-- Simultaneous refinement. Both slices retain every prescribed branch,
and the entire old front remains free, even on unmatched assignments. -/
theorem patch_two (b : Split M A L U B) (r : Split M A L V R) (s : Split M A L V S)
    (k : K ∈ M) (lo : Lower L K) (ht : t ∈ space M A) (hu : u ∈ space M A)
    (ir : R ⊆ slice B U K t) (is' : S ⊆ slice B U K u)
    (o : Overlap A L U K t u R S) :
    ∃ C, Split M A L ((U ∩ K) ∪ V) C ∧ C ⊆ B ∧
      slice C U K t = R ∧ slice C U K u = S := by
  have f := b.frame
  have vs := (b.sliced k ht).free_mono r ir
  have vu : V ⊆ U := fun _ v => (mem_sdiff.mp (vs v)).1
  let C := bodyOf M A ((U ∩ K) ∪ V) (patch L U B K V R S t u)
  have c : Split M A L ((U ∩ K) ∪ V) C :=
    (patch_policy b r s k (in_space.mp ht).2 (in_space.mp hu).2).build f
      (f.model.un (f.model.intersection b.free k) r.free)
      (fun _ v => (mem_union.mp v).elim (fun w => b.cells (mem_inter.mp w).1)
        (fun w => r.cells w))
  have parts (x) (j : x ∈ C) := branches r s vu o j
  have early (i) (a : i ∈ K) (_hi : i ∈ A) (w : i ∉ (U ∩ K) ∪ V) :
      i ∉ U := fun z => w (mem_union.mpr (.inl (mem_inter.mpr ⟨z,a⟩)))
  refine ⟨C,c,?_,?_,?_⟩
  · intro x j
    have hx := c.matrices j
    obtain ⟨a,p,q⟩ := parts _ j
    apply (b.valid hx).mpr
    intro i hi v
    by_cases e : i ∈ K
    · exact a _ e hi v
    by_cases m : Past L (U ∩ K) i x t
    · exact b.of_trace hi v (branch_trace b r ir lo hx a p hi e m)
    by_cases n : Past L (U ∩ K) i x u
    · exact b.of_trace hi v (branch_trace b s is' lo hx a q hi e n)
    have z : i ∉ (U ∩ K) ∪ V :=
      fun y => (mem_union.mp y).elim (fun l => v (mem_inter.mp l).1) (fun l => v (vu l))
    exact ((mem_sep.mp j).2 i hi z).trans (by simp [patch,chooseRule,fallback,e,m,n,v])
  · ext x
    rw [slice,mem_sep]
    constructor
    · rintro ⟨j,w⟩
      exact branch_member b r ir lo (c.matrices j) (parts _ j).1 (parts _ j).2.1 w
    intro j
    obtain ⟨z,w⟩ := mem_sep.mp (ir j)
    refine ⟨mem_sep.mpr ⟨r.matrices j,?_⟩,w⟩
    intro i hi n
    by_cases a : i ∈ K
    · exact (b.read z hi (early i a hi n)).trans (by simp [patch,chooseRule,a])
    have v : i ∉ V := fun y => n (mem_union.mpr (.inr y))
    have m : Past L (U ∩ K) i x t := fun _ l _ => w _ l
    exact (r.read j hi v).trans (by simp [patch,chooseRule,a,m])
  ext x
  rw [slice,mem_sep]
  constructor
  · rintro ⟨j,w⟩
    exact branch_member b s is' lo (c.matrices j) (parts _ j).1 (parts _ j).2.2 w
  intro j
  obtain ⟨z,w⟩ := mem_sep.mp (is' j)
  refine ⟨mem_sep.mpr ⟨s.matrices j,?_⟩,w⟩
  intro i hi n
  by_cases a : i ∈ K
  · exact (b.read z hi (early i a hi n)).trans (by simp [patch,chooseRule,a])
  have v : i ∉ V := fun y => n (mem_union.mpr (.inr y))
  have m : Past L (U ∩ K) i x u := fun _ l _ => w _ l
  refine (s.read j hi v).trans (Iff.symm ?_)
  by_cases e : Past L (U ∩ K) i x t
  · simpa [patch,chooseRule,a,e] using overlap_bits r s o hi a v (s.matrices j) e m
  simp [patch,chooseRule,a,e,m]

end
end CanonicalContinuum.Matrix
