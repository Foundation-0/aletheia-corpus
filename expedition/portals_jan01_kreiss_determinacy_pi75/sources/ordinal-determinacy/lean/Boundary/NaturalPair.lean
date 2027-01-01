import Boundary.Martin
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}


def times (D a b c : Z) :=
  ∃ F ∈ D, ev F (natZ 0) = natZ 0 ∧ ev F b = c ∧
    ∀ i ∈ b, plus D (ev F i) a (ev F (insert i i))

theorem times_nat (m : ModelsZF D) (a b : ℕ) :
    times D (natZ a) (natZ b) z ↔ z = natZ (a*b) := by
  constructor
  · rintro ⟨F,_,k,rfl,t⟩
    have p (i : ℕ) (l : i ≤ b) : ev F (natZ i) = natZ (a*i) := by
      induction i with
      | zero => rwa [Nat.mul_zero]
      | succ n ih =>
        have r := t _ (natZ_lt.mpr l)
        rw [ih (Nat.le_of_succ_le l),← natZ_step,plus_nat m] at r
        rwa [Nat.mul_succ]
    exact p _ le_rfl
  · rintro rfl
    let f (i : Z) := ((a : Ord) * i.rank).toZFSet
    have r (i : ℕ) : f (natZ i) = natZ (a*i) := by simp [f,natZ]
    have k (i : ℕ) (h : i ≤ b) :
        ev (graphOn (natZ (b+1)) f) (natZ i) = natZ (a*i) :=
      (ev_graph (natZ_lt.mpr (Nat.lt_succ_of_le h))).trans (r i)
    refine ⟨_,finite_graph m f (by
      intro i t; obtain ⟨j,rfl⟩ := omegaZ_cases t; rw [r]; exact natZ_mem m _) (b+1),
      by simpa using k _ (Nat.zero_le b),k _ le_rfl,?_⟩
    intro i hi
    obtain ⟨n,v,rfl⟩ := natZ_cases hi
    rw [← natZ_step,k _ v,k _ v.le,plus_nat m,Nat.mul_succ]

def numPair (D i j k : Z) :=
  (i ∈ j ∧ ∃ p ∈ omegaZ, times D j j p ∧ plus D p i k) ∨
  (i ∉ j ∧ ∃ p ∈ omegaZ, times D i i p ∧ ∃ q ∈ omegaZ, plus D p i q ∧ plus D q j k)

theorem numPair_nat (m : ModelsZF D) (a b : ℕ) :
    numPair D (natZ a) (natZ b) z ↔ z = natZ (Nat.pair a b) := by
  unfold numPair
  simp only [times_nat m,natZ_lt,Nat.pair]
  split
  · rename_i l
    simp only [l,true_and,not_true_eq_false,false_and,or_false]
    exact ⟨by rintro ⟨_,_,rfl,h⟩; exact (plus_nat m _ _).mp h,
      fun h => ⟨_,natZ_in_omega _,rfl,(plus_nat m _ _).mpr h⟩⟩
  · rename_i l
    simp only [l,false_and,not_false_eq_true,true_and,false_or]
    constructor
    · rintro ⟨_,_,rfl,q,_,t,h⟩
      rw [(plus_nat m _ _).mp t] at h
      exact (plus_nat m _ _).mp h
    · exact fun h => ⟨_,natZ_in_omega _,rfl,_,natZ_in_omega _,(plus_nat m _ _).mpr rfl,
        (plus_nat m _ _).mpr h⟩

def numTable (D : Z) := (prod (prod omegaZ omegaZ) omegaZ).sep fun p =>
  ∃ i ∈ omegaZ, ∃ j ∈ omegaZ, ∃ k ∈ omegaZ, p = pair (pair i j) k ∧ numPair D i j k

set_option maxHeartbeats 1400000 in
theorem table_mem (m : ModelsZF D) : numTable D ∈ D := by
  have w := m.omega_mem
  have z := natZ_mem m 0
  have h := m.empty
  apply Rel.sep m (m.product (m.product w w) w)
  unfold numPair times plus
  uniform

def num (D i j : Z) := ev (numTable D) (pair i j)

theorem num_eq (m : ModelsZF D) (a b : ℕ) :
    num D (natZ a) (natZ b) = natZ (Nat.pair a b) := by
  have t {i j k : Z} (h : pair (pair i j) k ∈ numTable D) :
      i ∈ omegaZ ∧ j ∈ omegaZ ∧ numPair D i j k := by
    obtain ⟨_,_,l,_,r,_,_,e,c⟩ := mem_sep.mp h
    obtain ⟨d,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp d
    exact ⟨l,r,c⟩
  apply ev_eq
  · intro x y z h k
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (mem_sep.mp h).1).1
    obtain ⟨i,rfl⟩ := omegaZ_cases hi
    obtain ⟨j,rfl⟩ := omegaZ_cases hj
    exact ((numPair_nat m _ _).mp (t h).2.2).trans ((numPair_nat m _ _).mp (t k).2.2).symm
  · exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega _,natZ_in_omega _⟩,
      natZ_in_omega _⟩,_,natZ_in_omega _,_,natZ_in_omega _,_,natZ_in_omega _,rfl,
      (numPair_nat m _ _).mpr rfl⟩

theorem num_mem (m : ModelsZF D) (a : i ∈ omegaZ) (b : j ∈ omegaZ) :
    num D i j ∈ omegaZ := by
  obtain ⟨_,rfl⟩ := omegaZ_cases a
  obtain ⟨_,rfl⟩ := omegaZ_cases b
  rw [num_eq m]
  exact natZ_in_omega _

theorem num_inj (m : ModelsZF D) (a : i ∈ omegaZ) (b : j ∈ omegaZ)
    (c : x ∈ omegaZ) (d : y ∈ omegaZ) :
    num D i j = num D x y ↔ i = x ∧ j = y := by
  obtain ⟨_,rfl⟩ := omegaZ_cases a
  obtain ⟨_,rfl⟩ := omegaZ_cases b
  obtain ⟨_,rfl⟩ := omegaZ_cases c
  obtain ⟨_,rfl⟩ := omegaZ_cases d
  rw [num_eq m,num_eq m,natZ_inj,Nat.pair_eq_pair,natZ_inj,natZ_inj]


end
end UniversalDet.Boundary

