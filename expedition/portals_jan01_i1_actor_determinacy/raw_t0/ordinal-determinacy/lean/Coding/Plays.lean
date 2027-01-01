import Coding.Moves

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000


open Companion Boundary.ChoiceGame
variable {r : Seat} {ι : Type} {W : Z}

def AtZero (x : Z) := ∀ y ∈ x, y ≠ y

theorem at_zero : AtZero z ↔ z = natZ 0 := by
  have e : natZ 0 = ∅ := by simp [natZ]
  rw [e]
  exact ⟨fun t => ZFSet.ext fun y =>
    ⟨fun h => (t y h rfl).elim,fun h => (notMem_empty _ h).elim⟩,
    by rintro rfl _ l; exact (notMem_empty _ l).elim⟩

def TurnIndex (r : Seat) (D W i j : Z) :=
  ∃ o ∈ W, AtZero o ∧ match r with
    | .first => Doubling D W o i j
    | .second => ∃ k ∈ W, Doubling D W o i k ∧ Succ k j

theorem turn_code (r : Seat) (w i j : ι) :
    Expressible (fun D v => TurnIndex r D (v w) (v i) (v j)) := by
  unfold TurnIndex AtZero
  cases r <;> dsimp <;> unfold Doubling Succ <;> firstOrder

theorem turn_index_iff (m : ModelsZF D) (h : i ∈ omegaZ) :
    TurnIndex r D omegaZ i j ↔ pair i j ∈ Companion.rounds r := by
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  rw [rounds_at]
  unfold TurnIndex
  simp_rw [at_zero]
  have reduce (p : Z → Prop) :
      (∃ o ∈ omegaZ, o = natZ 0 ∧ p o) ↔ p (natZ 0) :=
    ⟨by rintro ⟨_,_,rfl,e⟩; exact e,fun h => ⟨_,natZ_in_omega 0,rfl,h⟩⟩
  rw [reduce]
  · cases r
    · exact doubling_iff m _ _
    constructor
    · rintro ⟨k,_,e,l⟩
      obtain rfl := (doubling_iff m n _).mp e
      exact (succ_iff _ _).mp l
    intro t
    exact ⟨_,natZ_in_omega _,(doubling_iff m n _).mpr rfl,(succ_iff _ _).mpr t⟩

theorem on_turn (m : ModelsZF D) (h : i ∈ omegaZ) :
    (∃ j ∈ omegaZ, TurnIndex r D omegaZ j i) ↔ i ∈ Weak.Device.rounds r D := by
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  rw [Weak.Device.round_iff m]
  constructor
  · rintro ⟨j,hj,g⟩
    obtain ⟨k,rfl⟩ := omegaZ_cases hj
    have e := natZ_inj.mp ((rounds_at _ _ _).mp ((turn_index_iff m hj).mp g))
    rw [← e,player_turn]
  intro t
  exact ⟨_,natZ_in_omega (n/2),(turn_index_iff m (natZ_in_omega _)).mpr
    ((rounds_at _ _ _).mpr (congrArg natZ (turn_index t).symm))⟩

def Reads (r : Seat) (D W x A : Z) :=
  (∀ i ∈ A, i ∈ W) ∧ ∀ i ∈ W, i ∈ A ↔
    ∃ j ∈ W, ∃ o ∈ W, ∃ u ∈ W, TurnIndex r D W i j ∧ AtZero o ∧ Succ o u ∧ pair j u ∈ x

theorem reads_code (r : Seat) (w x a : ι) :
    Expressible (fun D v => Reads r D (v w) (v x) (v a)) := by
  unfold Reads AtZero Succ
  cases r <;> firstOrder

theorem reads_iff (m : ModelsZF D) (h : IsFunc omegaZ omegaZ x) :
    Reads r D omegaZ x A ↔ A = side r x := by
  have g (i : Z) (hi : i ∈ omegaZ) : i ∈ side r x ↔
      ∃ j ∈ omegaZ, ∃ o ∈ omegaZ, ∃ u ∈ omegaZ,
      TurnIndex r D omegaZ i j ∧ AtZero o ∧ Succ o u ∧ pair j u ∈ x := by
    rw [side,mem_sep,and_iff_right hi]
    constructor
    · rintro ⟨j,e,b,k⟩
      have l := entry h e
      rw [k] at l
      exact ⟨_,e,_,natZ_in_omega 0,_,natZ_in_omega 1,(turn_index_iff m hi).mpr b,
        at_zero.mpr rfl,(succ_iff _ _).mpr rfl,l⟩
    rintro ⟨j,e,o,_,u,_,a,p,k,l⟩
    obtain rfl := at_zero.mp p
    obtain rfl := (succ_iff _ _).mp k
    exact ⟨_,e,(turn_index_iff m hi).mp a,ev_eq (isFunc_iff.mp h).2.1 l⟩
  constructor
  · intro d
    ext i
    by_cases hi : i ∈ omegaZ
    · exact (d.2 i hi).trans (g _ hi).symm
    exact iff_of_false (fun a => hi (d.1 i a)) (fun b => hi (mem_sep.mp b).1)
  rintro rfl
  exact ⟨fun _ a => (mem_sep.mp a).1,g⟩

def Board (D W P : Z) := ∀ f ∈ D, f ∈ P ↔ ∃ i ∈ W, IsFunc i W f

theorem board_iff (m : ModelsZF D) (h : P ∈ D) : Board D omegaZ P ↔ P = Positions D omegaZ := by
  have e (f : Z) (a : f ∈ D) : f ∈ Positions D omegaZ ↔ ∃ i ∈ omegaZ, IsFunc i omegaZ f := by
    refine ⟨fun p => (mem_sep.mp p).2,?_⟩
    rintro ⟨i,l,g⟩
    refine mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr ?_,a⟩,_,l,g⟩
    intro z hz
    obtain ⟨u,b,v,d,rfl⟩ := mem_prod.mp (g.1 hz)
    exact pair_mem_prod.mpr ⟨(show omegaZ.IsOrdinal from isOrdinal_toZFSet _).mem_trans b l,d⟩
  constructor
  · intro p
    ext f
    exact ⟨fun t => (e _ (m.trans _ h t)).mpr ((p _ (m.trans _ h t)).mp t),fun t =>
      (p _ (m.trans _ (positions_in m m.omega_mem) t)).mpr (mem_sep.mp t).2⟩
  rintro rfl
  exact e

end
end VerificationMaster.Coding
