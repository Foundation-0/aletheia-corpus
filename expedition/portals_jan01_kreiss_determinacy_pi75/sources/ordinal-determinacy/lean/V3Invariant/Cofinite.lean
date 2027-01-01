import V3Invariant.Lattice
namespace V3Invariant.Degrees
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Definition CanonicalContinuum.Rebuild
open UniversalDet.Boundary
noncomputable section
variable {M V W I R F J L B X Y Q A K C D U p q z x y i j k b r t G H T : Z}
variable {κ β α : UniversalDet.Ord}
local notation "Λ" => κ.toZFSet
local notation "P₀" => poset M I R κ.toZFSet I
local notation "S₀" => inclusion P₀
local notation "V₀" => extension M G

open UniversalDet.Search.Code.Collapse

def ContainsTail (J : Z) := ∃ n ∈ omegaZ, ∀ i ∈ omegaZ, i ∉ n → i ∈ J

theorem finite_iff_tail (m : ModelsZF M) (a : J ∈ M) :
    FiniteIn M omegaZ (omegaZ \ J) ↔ ContainsTail J := by
  classical
  rw [finite_iff m (m.difference m.omega_mem a)]
  constructor
  · rintro ⟨l,e⟩
    have b : ∃ n : ℕ, ∀ i : ℕ, natZ i ∈ l → i < n := by
      clear e
      induction l with
      | nil => exact ⟨0,by simp⟩
      | cons x xs ih =>
        obtain ⟨n,t⟩ := ih
        by_cases h : x ∈ omegaZ
        · obtain ⟨k,rfl⟩ := omegaZ_cases h
          refine ⟨max (k+1) n,?_⟩
          intro i j
          rcases List.mem_cons.mp j with u|v
          · obtain rfl := natZ_inj.mp u
            exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
          exact lt_of_lt_of_le (t i v) (le_max_right _ _)
        refine ⟨n,fun i j=>t i ((List.mem_cons.mp j).resolve_left ?_)⟩
        rintro rfl
        exact h (natZ_in_omega i)
    obtain ⟨n,u⟩ := b
    refine ⟨_,natZ_in_omega n,?_⟩
    intro i t h
    obtain ⟨k,rfl⟩ := omegaZ_cases t
    by_contra c
    exact h (natZ_lt.mpr (u k ((e _).mp (mem_sdiff.mpr ⟨t,c⟩))))
  rintro ⟨x,u,w⟩
  obtain ⟨n,rfl⟩ := omegaZ_cases u
  refine ⟨((List.range n).map natZ).filter (fun i=>decide (i ∉ J)),?_⟩
  intro i
  rw [List.mem_filter,decide_eq_true_eq,mem_sdiff,List.mem_map]
  refine ⟨fun a=>⟨?_,a.2⟩,?_⟩
  · have s : i ∈ natZ n := Classical.byContradiction fun h=>a.2 (w _ a.1 h)
    obtain ⟨k,t,rfl⟩ := natZ_cases s
    exact ⟨_,List.mem_range.mpr t,rfl⟩
  rintro ⟨⟨k,_,rfl⟩,h⟩
  exact ⟨natZ_in_omega k,h⟩

def diagonal := im omegaZ (fun i=>pair i i)

theorem diagonal_mem (m : ModelsZF M) : diagonal ∈ M :=
  im_mem m m.omega_mem (by model)

theorem diagonal_iff : pair i j ∈ diagonal ↔ i ∈ omegaZ ∧ i = j := by
  rw [diagonal,im_iff]
  constructor
  · rintro ⟨x,h,e⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨h,rfl⟩
  rintro ⟨h,rfl⟩
  exact ⟨_,h,rfl⟩

theorem antichain (m : ModelsZF M) : OrderData M omegaZ diagonal := by
  refine ⟨⟨m,m.omega_mem,diagonal_mem m,?_,fun _ i=>diagonal_iff.mpr ⟨i,rfl⟩,?_⟩,
    fun h _=>(diagonal_iff.mp h).2⟩
  · intro z i
    obtain ⟨x,h,rfl⟩ := im_iff.mp i
    exact pair_mem_prod.mpr ⟨h,h⟩
  exact fun _ _ _ i j=>diagonal_iff.mpr ⟨(diagonal_iff.mp i).1,
    (diagonal_iff.mp i).2.trans (diagonal_iff.mp j).2⟩

def Fr (M : Z) := (space M omegaZ).sep ContainsTail

theorem fr_iff : J ∈ Fr M ↔ J ⊆ omegaZ ∧ J ∈ M ∧ ContainsTail J := by
  rw [Fr,mem_sep,in_space,and_assoc]

theorem fr_finite (m : ModelsZF M) :
    J ∈ Fr M ↔ J ⊆ omegaZ ∧ J ∈ M ∧ FiniteIn M omegaZ (omegaZ \ J) := by
  rw [fr_iff]
  exact and_congr_right fun _=>and_congr_right fun i=>(finite_iff_tail m i).symm

theorem cofinite_filter (m : ModelsZF M) : AllFilters M omegaZ diagonal (Fr M) := by
  have w := m.omega_mem
  refine ⟨Boundary.Rel.sep m (m.power _ w) (by unfold ContainsTail; model),
    ?_,fr_iff.mpr ⟨fun _ i=>i,w,_,natZ_in_omega 0,fun _ i _=>i⟩,?_,?_⟩
  · intro J h
    obtain ⟨s,a,_⟩ := fr_iff.mp h
    exact (antichain m).lattice_iff.mpr ⟨a,s,fun v r=>(diagonal_iff.mp r).2.symm ▸ v⟩
  · intro J H _ v s t
    obtain ⟨n,u,b⟩ := (fr_iff.mp t).2.2
    exact fr_iff.mpr ⟨v.2.1,v.1,n,u,fun _ i j=>s (b _ i j)⟩
  intro J H a b u v
  obtain ⟨n,s,t⟩ := (fr_iff.mp u).2.2
  obtain ⟨p,q,r⟩ := (fr_iff.mp v).2.2
  obtain ⟨k,rfl⟩ := omegaZ_cases s
  obtain ⟨l,rfl⟩ := omegaZ_cases q
  have e := a.inter b m
  apply fr_iff.mpr
  refine ⟨e.2.1,e.1,_,natZ_in_omega (max k l),?_⟩
  intro i h j
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  exact mem_inter.mpr ⟨t _ h (fun y=>j (natZ_lt.mpr ((natZ_lt.mp y).trans_le (le_max_left _ _)))),
    r _ h (fun y=>j (natZ_lt.mpr ((natZ_lt.mp y).trans_le (le_max_right _ _))))⟩

/-- On the countably infinite antichain, even agreement modulo the cofinite
filter on every finite initial segment need not give a common cofinite
set witnessing agreement through the first ω levels. -/
theorem cofinite_example (m : ModelsZF M) (u : omegaZ ⊆ K) :
    OrderData M omegaZ diagonal ∧ (∀ i j, relates diagonal i j → i = j) ∧
    AllFilters M omegaZ diagonal (Fr M) ∧
    (∀ J, J ∈ Fr M ↔ J ⊆ omegaZ ∧ J ∈ M ∧ FiniteIn M omegaZ (omegaZ \ J)) ∧
    ∃ t ∈ assignments M omegaZ K, ∃ s ∈ assignments M omegaZ K,
      (∀ a ∈ omegaZ, Matches (Fr M) {a} t s ∧ Matches (Fr M) (through a) t s) ∧
      ¬ Matches (Fr M) omegaZ t s := by
  have f : diagonal ⊆ prod omegaZ K := by
    intro x h
    obtain ⟨i,s,rfl⟩ := im_iff.mp h
    exact pair_mem_prod.mpr ⟨s,u s⟩
  refine ⟨antichain m,fun _ _ h=>(diagonal_iff.mp h).2,cofinite_filter m,fun _=>fr_finite m,
    _,in_space.mpr ⟨f,diagonal_mem m⟩,_,in_space.mpr ⟨empty_subset _,m.empty⟩,?_,?_⟩
  · intro a h
    obtain ⟨n,rfl⟩ := omegaZ_cases h
    have c : through (natZ n) = natZ (n+1) := by
      change insert (natZ n) (natZ n) = _
      rw [natZ,natZ,Nat.cast_add,Nat.cast_one,Ordinal.toZFSet_add_one]
    have y : omegaZ \ natZ (n+1) ∈ Fr M := fr_iff.mpr
      ⟨fun _ v=>(mem_sdiff.mp v).1,m.difference m.omega_mem (natZ_mem m _),
        _,natZ_in_omega _,fun _ i l=>mem_sdiff.mpr ⟨i,l⟩⟩
    have v : Matches (Fr M) (through (natZ n)) diagonal ∅ := by
      rw [c]
      refine ⟨_,y,?_⟩
      intro i j k t
      exact iff_of_false (fun p=>(mem_sdiff.mp j).2 ((diagonal_iff.mp p).2.symm ▸ t))
        (notMem_empty _)
    exact ⟨v.restrict (fun _ z=>mem_insert_iff.mpr (.inl (mem_singleton.mp z))),v⟩
  rintro ⟨J,t,e⟩
  obtain ⟨n,h,s⟩ := (fr_iff.mp t).2.2
  have a := s n h (fun z=>lt_irrefl _ (rank_lt_of_mem z))
  exact notMem_empty _ ((e n a n h).mp (diagonal_iff.mpr ⟨h,rfl⟩))

end
end V3Invariant.Degrees
