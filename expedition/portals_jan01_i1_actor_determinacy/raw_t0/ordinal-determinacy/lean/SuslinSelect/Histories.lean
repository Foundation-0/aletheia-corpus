import SuslinSelect.Data

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
open Stronger.Cone Companion Boundary.ChoiceGame
open Game CodesAD

theorem number_onto (n : ℕ) : ∃ l : Pos, Stronger.Cone.code l = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨[],rfl⟩
    | succ n =>
      obtain ⟨l,r⟩ := ih n.unpair.1 (Nat.lt_succ_of_le (Nat.unpair_left_le _))
      let a : Move := ⟨_,natZ_in_omega n.unpair.2⟩
      have k : val a = n.unpair.2 := natZ_inj.mp (val_spec a)
      exact ⟨l ++ [a],by rw [code_next l a,r,k,Nat.pair_unpair]⟩

def Recorded (D p i : Z) :=
  ∃ n ∈ omegaZ, ∃ H ∈ D,
    IsFunc n omegaZ p ∧ certificate D p n H ∧ ev H n = i

theorem recorded (m : ModelsZF D) (l : Pos) :
    Recorded D (posZ l) i ↔ natZ (Stronger.Cone.code l) = i := by
  constructor
  · rintro ⟨n,h,T,_,f,p,rfl⟩
    obtain ⟨j,rfl⟩ := omegaZ_cases h
    obtain ⟨s,b,e⟩ := posZ_onto f
    have z : s = l := posZ_injective e
    subst s
    subst j
    rw [cert_codes m l p _ le_rfl,List.take_length]
  rintro rfl
  obtain ⟨T,h,r⟩ := certificate_exists m l
  exact ⟨_,natZ_in_omega _,_,h,posZ_isFunc l,r,by
    rw [cert_codes m l r _ le_rfl,List.take_length]⟩

def table (D w : Z) := (prod (Positions D omegaZ) omegaZ).sep fun z =>
  ∃ i ∈ omegaZ, Recorded D (left z) i ∧ ev w i = right z

theorem table_fn (m : ModelsZF D) : Fn D (table D) := by
  have a := positions_in m m.omega_mem
  have w := m.omega_mem
  have e := m.empty
  have z := natZ_mem m 0
  have t := table_mem m
  unfold table Recorded certificate left right num
  uniform

theorem table_entry (m : ModelsZF D) (h : w ∈ sequences D omegaZ) (l : Pos) :
    pair (posZ l) i ∈ table D w ↔ ev w (natZ (Stronger.Cone.code l)) = i := by
  rw [table,mem_sep,left_pair,right_pair]
  constructor
  · rintro ⟨_,_,_,b,g⟩
    rwa [(recorded m l).mp b]
  rintro rfl
  exact ⟨pair_mem_prod.mpr ⟨Companion.position m m.omega_mem _,value (stream.mp h).2
    (natZ_in_omega _)⟩,_,natZ_in_omega _,(recorded m l).mpr rfl,rfl⟩

theorem table_typed (m : ModelsZF D) (h : w ∈ sequences D omegaZ) :
    IsFunc (Positions D omegaZ) omegaZ (table D w) := by
  refine ⟨sep_subset,?_⟩
  intro p l
  obtain ⟨r,rfl⟩ := Companion.as_list l
  exact ⟨_,(table_entry m h r).mpr rfl,fun _ t => ((table_entry m h r).mp t).symm⟩

end
end VerificationMaster.SuslinSelect
