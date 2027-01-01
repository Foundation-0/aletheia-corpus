import UniversalDet.CompanionRestrict

/-! Rounds of an alternating game, with the two index maps in ZF. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code
variable {W : Z}

def playerIndex (seat : Seat) (n : ℕ) := match seat with
  | .first => 2*n
  | .second => 2*n+1

def rounds (seat : Seat) := seqZ (fun i => natZ (playerIndex seat i))

theorem rounds_at (seat : Seat) (i : ℕ) (z : Z) :
    pair (natZ i) z ∈ rounds seat ↔ natZ (playerIndex seat i) = z :=
  seqZ_apply _ _ _

theorem player_turn (seat : Seat) (n : ℕ) : turn (playerIndex seat n) = seat := by
  cases seat <;> unfold playerIndex turn <;> simp

theorem turn_index {seat : Seat} {n : ℕ} (h : turn n = seat) :
    n = playerIndex seat (n/2) := by
  cases seat <;> simp [turn,playerIndex] at * <;> omega

def Doubling (M w o n z : Z) :=
  ∃ k ∈ M, ∃ h ∈ M, Succ n k ∧ IsFunc k w h ∧ pair o o ∈ h ∧ pair n z ∈ h ∧
    ∀ i ∈ n, ∃ j ∈ k, ∃ x ∈ w, ∃ y ∈ w, ∃ t ∈ w,
      Succ i j ∧ pair i x ∈ h ∧ pair j y ∈ h ∧ Succ x t ∧ Succ t y

theorem doubling_iff (m : ModelsZF W) (n : ℕ) (z : Z) :
    Doubling W omegaZ (natZ 0) (natZ n) z ↔ natZ (2*n) = z := by
  constructor
  · rintro ⟨k,_,h,_,e,fn,h0,hz,step⟩
    obtain rfl := (succ_iff _ _).mp e
    have hit (i : ℕ) (hi : i ≤ n) : pair (natZ i) (natZ (2*i)) ∈ h := by
      induction i with
      | zero => exact h0
      | succ i ih =>
        have lt : i < n := hi
        obtain ⟨j,_,x,_,y,_,u,_,eq,l,r,q,v⟩ := step _ (natZ_lt.mpr lt)
        obtain rfl := (succ_iff _ _).mp eq
        obtain rfl := (fn.2 _ (natZ_lt.mpr (Nat.lt_succ_of_le lt.le))).unique (ih lt.le) l
        obtain rfl := (succ_iff _ _).mp q
        obtain rfl := (succ_iff _ _).mp v
        rw [show 2*(i+1) = 2*i+1+1 by omega]
        exact r
    exact (fn.2 _ (natZ_lt.mpr (Nat.lt_succ_self n))).unique (hit n le_rfl) hz
  rintro rfl
  let f : Play (Letter omegaZ) := fun i => ⟨_,natZ_in_omega (2*i)⟩
  let l := prefixAt f (n+1)
  have entry (i : ℕ) (hi : i ≤ n) : pair (natZ i) (natZ (2*i)) ∈ posZ l :=
    (Match.history_mem f (n+1) _).mpr ⟨i,Nat.lt_succ_of_le hi,rfl⟩
  refine ⟨_,natZ_mem m (n+1),_,posZ_internal m m.omega_mem l,(succ_iff _ _).mpr rfl,
    Match.history f _,entry 0 (Nat.zero_le _),entry _ le_rfl,?_⟩
  intro i hi
  obtain ⟨r,lt,rfl⟩ := natZ_cases hi
  exact ⟨_,natZ_lt.mpr (Nat.succ_lt_succ lt),_,natZ_in_omega (2*r),_,natZ_in_omega (2*(r+1)),
    _,natZ_in_omega (2*r+1),(succ_iff _ _).mpr rfl,entry _ lt.le,entry _ lt,
    (succ_iff _ _).mpr rfl,(succ_iff _ _).mpr (by congr 1)⟩

theorem rounds_mem (m : ModelsZF W) (seat : Seat) : rounds seat ∈ W := by
  let T := fun (M w o n z : Z) => match seat with
    | .first => Doubling M w o n z
    | .second => ∃ y ∈ w, Doubling M w o n y ∧ Succ y z
  have corr (n : ℕ) (z : Z) :
      T W omegaZ (natZ 0) (natZ n) z ↔ natZ (playerIndex seat n) = z := by
    unfold T
    cases seat
    · exact doubling_iff m n z
    constructor
    · rintro ⟨y,_,k,h⟩
      obtain rfl := (doubling_iff m n _).mp k
      exact (succ_iff _ _).mp h
    exact fun e => ⟨_,natZ_in_omega (2*n),(doubling_iff m n _).mpr rfl,(succ_iff _ _).mpr e⟩
  let v := ![omegaZ,natZ 0]
  let B := fun M (r : Option (Fin 2) → Z) => ∃ n ∈ r (some 0), ∃ z ∈ r (some 0),
    r none = pair n z ∧ T M (r (some 0)) (r (some 1)) n z
  have eq : rounds seat = (prod omegaZ omegaZ).sep fun x => B W (bindVar x v) := by
    ext x
    rw [mem_sep]
    constructor
    · intro k
      obtain ⟨i,rfl⟩ := mem_range.mp k
      have hi := natZ_in_omega i
      have hu := natZ_in_omega (playerIndex seat i)
      exact ⟨pair_mem_prod.mpr ⟨hi,hu⟩,_,hi,_,hu,rfl,(corr i _).mpr rfl⟩
    rintro ⟨_,n,hn,z,_,e,h⟩
    obtain ⟨i,rfl⟩ := omegaZ_cases hn
    change x = _ at e
    rw [e]
    exact (rounds_at _ _ _).mpr ((corr i z).mp h)
  have code : Expressible B := by
    unfold B T
    cases seat <;> dsimp <;> unfold Doubling Succ <;> firstOrder
  rw [eq]
  exact code.sep m (m.product m.omega_mem m.omega_mem) v
    (by intro i; fin_cases i; exact m.omega_mem; exact natZ_mem m 0)

end
end UniversalDet.Companion
