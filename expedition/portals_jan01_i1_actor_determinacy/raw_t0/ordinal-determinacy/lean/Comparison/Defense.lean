import Comparison.Minimize

/-! DC implements the all-minimizers policy against an arbitrary
referee for Empty. Its answers remain unchanged in the tape. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tape
namespace Tuples
variable {R S P n k j x y p q r l G O E N : Z} {w : Weak.Program D X}

variable {e : Weak.Program D (moves D I Y U)}

def Policy (D I Y G F : Z) (y : Tape.Stream B X) :=
  ∀ n, turn n = .first → Keeps D I (Positions D Y) G F (posZ (prefixAt y (n+1)))
    (visible y n).val (visible y (n+1)).val

theorem Policy.shrinks {y : Tape.Stream B (moves D I Y U)} (k : Policy D I Y G F y) :
    Shrinks (visible y) :=
  fun n a => (k n a).sub (data (visible y (n+1)).property).2

theorem defense (c : Arena D I Y U) (hg : G ∈ D) (hf : F ∈ D)
    (rk : Ranking (nodes D I Y e.state (moves D I Y U)) (children e I Y) G F) :
    ∃ y : Tape.Stream e.state (moves D I Y U), playZ y ∈ D ∧
      Respects e .first y ∧ Policy D I Y G F y := by
  have m := c.zf
  have hx := moves_mem c
  have hp := positions_in m c.domain
  let v := ![Weak.Device.rounds .first D,e.rule,moves D I Y U,I,Positions D Y,G,F]
  have hv : InModel D v := by
    intro i; fin_cases i
    exact Weak.Device.rounds_mem m _
    exact e.instructions
    exact hx
    exact c.index
    exact hp
    exact hg
    exact hf
  obtain ⟨y,hy,h⟩ := run m c.dc e.states hx e.start.property ⟨_,opening c⟩ (@minimize_code) hv
  have act (n : ℕ) : step minimize D v e.start.val y n (y n).val := by
    apply h n
    have r := state_mem e.start.property y n
    by_cases a : turn n = .first
    · obtain ⟨z,k⟩ := e.total (prefixAt (visible y) n) ⟨_,r⟩
      obtain ⟨sub,l⟩ := mem_sep.mp k
      exact ⟨_,sub,fun _ => ⟨_,m.ordered (posZ_internal m hx (prefixAt (visible y) n))
        (m.trans _ e.states r),rfl,l⟩,fun no => (no ((Weak.Device.round_iff m n).mpr a)).elim⟩
    · cases n with
      | zero => exact (a rfl).elim
      | succ n =>
        have z := m.product e.states hx
        have k := keep_move c (visible y n).property (posZ_internal m z (prefixAt y (n+1)))
          hg hf rk.ord rk.fn (position m z _)
        exact ⟨_,pair_mem_prod.mpr ⟨r,k⟩,
          fun t => (a ((Weak.Device.round_iff m _).mp t)).elim,
          fun _ => ⟨_,natZ_lt.mpr (Nat.lt_succ_self n),_,(visible y n).property,_,k,
            (succ_iff _ _).mpr rfl,history_at _ (Nat.lt_succ_self n),rfl,keeps_keep⟩⟩
  refine ⟨y,hy,?_,?_⟩
  · intro n
    constructor
    · intro a
      obtain ⟨_,_,rfl,k⟩ := (act n).1 ((Weak.Device.round_iff m n).mpr a)
      exact k
    · intro a
      obtain ⟨_,_,_,_,_,_,_,_,k,_⟩ := (act n).2 (fun l => a ((Weak.Device.round_iff m n).mp l))
      exact (pair_inj.mp ((entry y e.start.val n).symm.trans k)).1
  · intro n a
    have no : turn (n+1) ≠ .first := fun h => (next_turn n).mp h a
    obtain ⟨j,t,R,_,S,_,s,b,k,u⟩ :=
      (act (n+1)).2 (fun l => no ((Weak.Device.round_iff m (n+1)).mp l))
    obtain rfl := prior (visible y) t s b
    obtain rfl := (pair_inj.mp ((entry y e.start.val (n+1)).symm.trans k)).2
    exact u

end Tuples

end
end UniversalDet.TA
