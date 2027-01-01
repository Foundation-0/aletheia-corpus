import Boundary.Indexed
import UniversalDet.Alternation
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}


theorem finite_graph (m : ModelsZF D) (f : Z → Z) (h : ∀ i ∈ omegaZ, f i ∈ D)
    (n : ℕ) : graphOn (natZ n) f ∈ D := by
  induction n with
  | zero =>
    have e : graphOn (natZ 0) f = ∅ := by ext x; simp [mem_graphOn,natZ]
    exact e.symm ▸ m.empty
  | succ n ih =>
    have e : graphOn (natZ (n+1)) f = insert (pair (natZ n) (f (natZ n))) (graphOn (natZ n) f) := by
      ext x
      simp only [mem_graphOn,mem_insert_iff,natZ_step]
      constructor
      · rintro ⟨_,rfl|a,rfl⟩
        · exact .inl rfl
        · exact .inr ⟨_,a,rfl⟩
      · rintro (rfl|⟨i,a,rfl⟩)
        · exact ⟨_,.inl rfl,rfl⟩
        · exact ⟨_,.inr a,rfl⟩
    rw [e]
    exact m.adjoin (m.ordered (natZ_mem m n) (h _ (natZ_in_omega n))) ih

def plus (D a b c : Z) :=
  ∃ F ∈ D, ev F (natZ 0) = a ∧ ev F b = c ∧
    ∀ i ∈ b, ev F (insert i i) = insert (ev F i) (ev F i)

theorem plus_nat (m : ModelsZF D) (a b : ℕ) : plus D (natZ a) (natZ b) z ↔ z = natZ (a+b) := by
  constructor
  · rintro ⟨F,_,k,rfl,t⟩
    have p (i : ℕ) (l : i ≤ b) : ev F (natZ i) = natZ (a+i) := by
      induction i with
      | zero => exact k
      | succ n ih =>
        rw [natZ_step,t _ (natZ_lt.mpr l),ih (Nat.le_of_succ_le l),Nat.add_succ,natZ_step]
    exact p _ le_rfl
  · rintro rfl
    let f (i : Z) := ((a : Ord) + i.rank).toZFSet
    have r (i : ℕ) : f (natZ i) = natZ (a+i) := by simp [f,natZ]
    have k (i : ℕ) (h : i ≤ b) :
        ev (graphOn (natZ (b+1)) f) (natZ i) = natZ (a+i) :=
      (ev_graph (natZ_lt.mpr (Nat.lt_succ_of_le h))).trans (r i)
    refine ⟨_,finite_graph m f (by intro i t; obtain ⟨j,rfl⟩ := omegaZ_cases t; rw [r]; exact natZ_mem m _) (b+1),k _ (Nat.zero_le b),k _ le_rfl,?_⟩
    intro i hi
    obtain ⟨n,v,rfl⟩ := natZ_cases hi
    rw [← natZ_step,k _ v,k _ v.le,Nat.add_succ,natZ_step]

def diffBit (x y i : Z) := ¬ (i ∈ x ↔ i ∈ y)

def tailXor (D n x y : Z) :=
  omegaZ.sep (fun i => ∃ j ∈ omegaZ, plus D n i j ∧ diffBit x y j)

theorem tail_iff (m : ModelsZF D) (n i : ℕ) :
    natZ i ∈ tailXor D (natZ n) x y ↔ diffBit x y (natZ (n+i)) := by
  rw [tailXor,mem_sep,and_iff_right (natZ_in_omega i)]
  exact ⟨fun ⟨_,_,a,b⟩ => (plus_nat m n i).mp a ▸ b,
    fun b => ⟨_,natZ_in_omega _,(plus_nat m n i).mpr rfl,b⟩⟩

theorem tail_real (m : ModelsZF D) (a : i ∈ omegaZ) (hx : x ∈ D) (hy : y ∈ D) :
    tailXor D i x y ∈ Cantor D := by
  have w := m.omega_mem
  have b := m.trans _ w a
  have z := natZ_mem m 0
  refine mem_powers.mpr ⟨Rel.sep m w ?_,sep_subset⟩
  unfold plus diffBit
  uniform

def padZeros (D n z : Z) :=
  omegaZ.sep fun j => ∃ i ∈ z, plus D n i j

theorem padded (m : ModelsZF D) (n : ℕ) (hz : z ∈ Cantor D) :
    padZeros D (natZ n) z ∈ Cantor D ∧ (∀ i ∈ natZ n, i ∉ padZeros D (natZ n) z) ∧
    ∀ i : ℕ, natZ (n+i) ∈ padZeros D (natZ n) z ↔ natZ i ∈ z := by
  have a := (mem_powers.mp hz).1
  have b := (mem_powers.mp hz).2
  have k := natZ_mem m n
  have e := natZ_mem m 0
  refine ⟨mem_powers.mpr ⟨Rel.sep m m.omega_mem ?_,sep_subset⟩,?_,?_⟩
  · unfold plus
    uniform
  · intro i hi h
    obtain ⟨_,j,t,u⟩ := mem_sep.mp h
    obtain ⟨l,rfl⟩ := omegaZ_cases (b t)
    rw [(plus_nat m n l).mp u] at hi
    exact (Nat.not_lt.mpr (Nat.le_add_right n l)) (natZ_lt.mp hi)
  · intro i
    rw [padZeros,mem_sep,and_iff_right (natZ_in_omega _)]
    constructor
    · rintro ⟨j,t,u⟩
      obtain ⟨l,rfl⟩ := omegaZ_cases (b t)
      exact Nat.add_left_cancel (natZ_inj.mp ((plus_nat m n l).mp u)) ▸ t
    · exact fun t => ⟨_,t,(plus_nat m n i).mpr rfl⟩

theorem real_ext (hx : x ∈ Cantor D) (hy : y ∈ Cantor D)
    (e : ∀ n : ℕ, natZ n ∈ x ↔ natZ n ∈ y) : x = y := by
  ext z
  by_cases k : z ∈ omegaZ
  · obtain ⟨_,rfl⟩ := omegaZ_cases k
    exact e _
  exact iff_of_false (fun t => k ((mem_powers.mp hx).2 t)) (fun t => k ((mem_powers.mp hy).2 t))


end
end UniversalDet.Boundary

