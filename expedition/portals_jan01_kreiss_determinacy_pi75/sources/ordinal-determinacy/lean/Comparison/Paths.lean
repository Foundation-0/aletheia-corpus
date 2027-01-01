import Comparison.CutGame

/-! A countable answer alphabet supplies one simultaneous binary
tree by taking the least numbered permitted token at each Cut turn.
The rule is fixed before any real is supplied. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
namespace Cut
variable {R S P n k j x y p q r l G K W E O : Z} {w : Weak.Program D X}

open Tape
variable {u v : Tape.Stream B C}

open Classical in
def Bit (I zero r i : Z) := if i ∈ r then I else zero

def Plays (ω L I zero r n state z : Z) :=
  ∃ i ∈ ω, pair i n ∈ L ∧ ((i ∈ r ∧ z = pair state I) ∨ (i ∉ r ∧ z = pair state zero))

theorem plays_iff {n : ℕ} (odd : turn n ≠ .first) :
    Plays omegaZ (rounds .second) I ∅ r (natZ n) q z ↔
      z = pair q (Bit I ∅ r (natZ (n/2))) := by
  constructor
  · rintro ⟨i,hi,k,t⟩
    obtain ⟨m,rfl⟩ := omegaZ_cases hi
    have e := natZ_inj.mp ((rounds_at _ _ _).mp k)
    simp only [playerIndex] at e
    have l : n/2 = m := by omega
    rw [l]
    rcases t with ⟨a,b⟩|⟨a,b⟩
    · rwa [Bit,ite_eq_left a]
    · rwa [Bit,ite_eq_right a]
  · rintro rfl
    refine ⟨_,natZ_in_omega _,Tuples.odd_round odd,?_⟩
    unfold Bit
    split
    · exact .inl ⟨by assumption,rfl⟩
    · exact .inr ⟨by assumption,rfl⟩

def Path (D E F q I r : Z) (u : Tape.Stream B C) :=
  ∀ n, (turn n = .first → First D omegaZ (prod B C) E F
    (posZ (prefixAt (visible u) n)) (state q u n) (u n).val) ∧
    (turn n ≠ .first → (u n).val = pair (state q u n) (Bit I ∅ r (natZ (n/2))))

def select : Rule 9 := fun W v n _ l q z =>
  (n ∈ v 0 → First W (v 1) (v 2) (v 3) (v 4) l q z) ∧
  (n ∉ v 0 → Plays (v 1) (v 5) (v 6) (v 7) (v 8) n q z)

theorem select_code : Coded select := by
  intro β g n p l r z; unfold select First Plays; firstOrder

theorem Path.respects (h : Path D w.rule F w.start.val I r u) : Respects w .first u := by
  intro n
  constructor
  · intro e
    obtain ⟨_,_,rfl,k,_⟩ := (h n).1 e
    exact k
  · exact fun e => (pair_inj.mp ((entry u w.start.val n).symm.trans ((h n).2 e))).1

structure Board (D I B C F : Z) (w : Weak.Program D (Sets D I)) : Prop where
  zf : ModelsZF D
  dc : DC D
  dom : I ∈ D
  ne : I.Nonempty
  states : B ∈ D
  moves : C ∈ D
  subB : B ⊆ w.state
  subC : C ⊆ Sets D I
  start : w.start.val ∈ B
  yes : I ∈ C
  no : (∅ : Z) ∈ C
  rule : Available w B C
  list : F ∈ D
  onto : Onto omegaZ (prod B C) F

variable {cut : Weak.Program D (Sets D I)}

theorem Board.realize (d : Board D I B C F cut) (hr : r ∈ Reals D) :
    ∃ u : Tape.Stream B C, playZ u ∈ D ∧ Path D cut.rule F cut.start.val I r u := by
  have m := d.zf
  let v := ![Weak.Device.rounds .first D,omegaZ,prod B C,cut.rule,F,rounds .second,I,∅,r]
  have hv : InModel D v := by
    intro i; fin_cases i
    exact Weak.Device.rounds_mem m _
    exact m.omega_mem
    exact m.product d.states d.moves
    exact cut.instructions
    exact d.list
    exact rounds_mem m _
    exact d.dom
    exact m.empty
    exact (mem_powers.mp hr).1
  obtain ⟨u,hu,t⟩ := run m d.dc d.states d.moves d.start ⟨_,d.yes⟩ (@select_code) hv
  refine ⟨_,hu,?_⟩
  intro n
  have st := state_mem d.start u n
  have e : ∃ z ∈ prod B C, step select D v cut.start.val u n z := by
    by_cases h : turn n = .first
    · obtain ⟨_,a,b⟩ := first_exists m cut.instructions d.onto (d.rule (prefixAt (visible u) n) _ st)
      exact ⟨_,a,fun _ => b,fun k => (k ((Weak.Device.round_iff m n).mpr h)).elim⟩
    have bit : Bit I ∅ r (natZ (n/2)) ∈ C := by unfold Bit; split; exact d.yes; exact d.no
    exact ⟨_,pair_mem_prod.mpr ⟨st,bit⟩,fun k => (h ((Weak.Device.round_iff m n).mp k)).elim,
      fun _ => (plays_iff h).mpr rfl⟩
  exact ⟨fun a => (t n e).1 ((Weak.Device.round_iff m n).mpr a),
    fun no => (plays_iff no).mp ((t n e).2 (fun k => no ((Weak.Device.round_iff m n).mp k)))⟩

theorem Path.bit (p : Path D E F q I r u) (ne : I.Nonempty) {n : ℕ} (odd : turn n ≠ .first) :
    (visible u n).val = I ↔ natZ (n/2) ∈ r := by
  have e := (pair_inj.mp ((entry u q n).symm.trans ((p n).2 odd))).2
  rw [e]
  unfold Bit
  split
  · exact iff_of_true rfl (by assumption)
  · obtain ⟨i,h⟩ := ne
    exact iff_of_false (fun t => notMem_empty i (t.symm ▸ h)) (by assumption)
end Cut

end
end UniversalDet.TA
