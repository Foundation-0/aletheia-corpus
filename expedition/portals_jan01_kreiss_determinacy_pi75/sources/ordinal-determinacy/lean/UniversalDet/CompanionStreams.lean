import UniversalDet.CompanionMoves

/-! First-order decoding of both streams, including partial input histories. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small
variable {W D X H Y : Z}

def input (z : Play (Letter (prod X H))) : Play (Letter X) :=
  fun i => (unpack (z (playerIndex .first i))).1

def message (z : Play (Letter (prod X H))) (i : ℕ) : Z :=
  (unpack (z (playerIndex .second i))).2.val

def InputAt (w R T X H z i a : Z) :=
  ∃ j ∈ w, ∃ u ∈ T, ∃ b ∈ H, a ∈ X ∧ pair i j ∈ R ∧ pair j u ∈ z ∧ u = pair a b

theorem input_at (z : Play (Letter (prod X H))) (i : ℕ) (a : Z) :
    InputAt omegaZ (rounds .first) (prod X H) X H (playZ z) (natZ i) a ↔
      (input z i).val = a := by
  constructor
  · rintro ⟨j,_,u,_,b,_,_,r,k,e⟩
    obtain rfl := (rounds_at _ _ _).mp r
    obtain rfl := (at_nat _ _).mp k
    exact (pair_inj.mp ((parts _).symm.trans e)).1
  rintro rfl
  let u := z (playerIndex .first i)
  exact ⟨_,natZ_in_omega _,_,u.property,_,(unpack u).2.property,(unpack u).1.property,
    (rounds_at _ _ _).mpr rfl,(at_nat z _).mpr rfl,parts _⟩

theorem input_mem (m : ModelsZF W) (hx : X ∈ W) (hh : H ∈ W)
    {z : Play (Letter (prod X H))} (hz : playZ z ∈ W) : playZ (input z) ∈ W := by
  let v := ![omegaZ,rounds .first,prod X H,X,H,playZ z]
  let C := fun (_ : Z) (a : Option (Fin 6) → Z) =>
    ∃ i ∈ a (some 0), ∃ u ∈ a (some 3), a none = pair i u ∧
      InputAt (a (some 0)) (a (some 1)) (a (some 2)) (a (some 3)) (a (some 4))
        (a (some 5)) i u
  have code : Expressible C := by unfold C InputAt; firstOrder
  have eq : playZ (input z) = (prod omegaZ X).sep fun e => C W (bindVar e v) := by
    ext e
    rw [mem_sep]
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := mem_range.mp h
      have p := (input z i).property
      exact ⟨pair_mem_prod.mpr ⟨natZ_in_omega i,p⟩,_,natZ_in_omega i,_,p,rfl,
        (input_at _ _ _).mpr rfl⟩
    rintro ⟨_,i,hi,u,_,k,a⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases (show i ∈ omegaZ from hi)
    change e = _ at k
    rw [k]
    exact (at_nat _ _).mpr ((input_at _ _ _).mp a)
  rw [eq]
  exact code.sep m (m.product m.omega_mem hx) v (by
    intro i
    fin_cases i
    · exact m.omega_mem
    · exact rounds_mem m _
    · exact m.product hx hh
    · exact hx
    · exact hh
    · exact hz)

def Reads (w R T X H z x : Z) :=
  ∀ i ∈ w, ∀ a ∈ X, InputAt w R T X H z i a → pair i a ∈ x

theorem reads_iff (z : Play (Letter (prod X H))) (x : Play (Letter X)) :
    Reads omegaZ (rounds .first) (prod X H) X H (playZ z) (playZ x) ↔ input z = x := by
  constructor
  · intro h
    funext i
    exact Subtype.ext ((at_nat _ _).mp
      (h _ (natZ_in_omega i) _ (input z i).property ((input_at _ _ _).mpr rfl))).symm
  rintro rfl i hi a _ h
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  exact (at_nat _ _).mpr ((input_at _ _ _).mp h)

def Posted (w R T X H z e : Z) :=
  ∃ i ∈ w, ∃ j ∈ w, ∃ u ∈ T, ∃ a ∈ X, ∃ b ∈ H,
    pair i j ∈ R ∧ pair j u ∈ z ∧ u = pair a b ∧ e ∈ b

theorem posted_iff (z : Play (Letter (prod X H))) (e : Z) :
    Posted omegaZ (rounds .second) (prod X H) X H (playZ z) e ↔ ∃ i, e ∈ message z i := by
  constructor
  · rintro ⟨i,hi,j,_,u,_,a,_,b,_,h,k,g,p⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain rfl := (rounds_at _ _ _).mp h
    obtain rfl := (at_nat _ _).mp k
    obtain ⟨_,rfl⟩ := pair_inj.mp ((parts _).symm.trans g)
    exact ⟨n,p⟩
  rintro ⟨i,p⟩
  let u := z (playerIndex .second i)
  exact ⟨_,natZ_in_omega i,_,natZ_in_omega (playerIndex .second i),_,u.property,
    _,(unpack u).1.property,_,(unpack u).2.property,(rounds_at _ _ _).mpr rfl,
    (at_nat z _).mpr rfl,parts _,p⟩

def Writes (w R T X H J z y : Z) :=
  ∀ e ∈ J, e ∈ y ↔ Posted w R T X H z e

def Sends (z : Play (Letter (prod X H))) (y : Play (Letter Y)) :=
  ∀ e ∈ prod omegaZ Y, e ∈ playZ y ↔ ∃ i, e ∈ message z i

theorem writes_iff (z : Play (Letter (prod X H))) (y : Play (Letter Y)) :
    Writes omegaZ (rounds .second) (prod X H) X H (prod omegaZ Y) (playZ z) (playZ y) ↔
      Sends z y :=
  forall_congr' fun e => forall_congr' fun _ => iff_congr Iff.rfl (posted_iff z e)

theorem Sends.unique {z : Play (Letter (prod X H))} {y y' : Play (Letter Y)}
    (h : Sends z y) (k : Sends z y') : y = y' := by
  apply playZ_injective
  ext e
  constructor
  · intro a
    have p := (play_isFunc y).1 a
    exact (k e p).mpr ((h e p).mp a)
  intro a
  have p := (play_isFunc y').1 a
  exact (h e p).mpr ((k e p).mp a)

theorem feed_reads {d : ModelsZF D} {t : Strategy (Letter (prod X (packets D Y)))}
    {x : Play (Letter X)} {z} (h : Runs .second t (feed d X Y) x z) : input z = x := by
  funext i
  unfold input
  rw [show z (playerIndex .first i) = move (x i) (pass d Y) from h.2 i,unpack_move]

theorem reply_sends {d : ModelsZF D} {hy : Y ∈ D} {x : Letter X}
    {t : Strategy (Letter (prod X (packets D Y)))} {y : Play (Letter Y)} {z}
    (h : Runs .first t (reply d hy x) y z) : Sends z y := by
  have e (i : ℕ) : message z i = {pair (natZ i) (y i).val} := by
    unfold message
    rw [show z (playerIndex .second i) = move x (send d hy i (y i)) from h.2 i,unpack_move]
    rfl
  intro a _
  constructor
  · intro k
    obtain ⟨i,rfl⟩ := mem_range.mp k
    exact ⟨i,by rw [e]; exact mem_singleton.mpr rfl⟩
  rintro ⟨i,b⟩
  rw [e] at b
  obtain rfl := mem_singleton.mp b
  exact (at_nat _ _).mpr rfl

end
end UniversalDet.Companion
