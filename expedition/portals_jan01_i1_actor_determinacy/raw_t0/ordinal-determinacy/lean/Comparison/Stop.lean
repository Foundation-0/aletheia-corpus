import Comparison.Offer

/-! There is an actual reached finite history ending at a Cut turn
where no offered cut and allowed reply in the hull can keep a. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
namespace Cut
variable {R S P n k j x y p q r l G K W E O : Z} {w : Weak.Program D X}

open Tape
variable {u v : Tape.Stream B C} {cut : Weak.Program D (Sets D I)}

structure BoardFor (D I B C : Z) (w : Weak.Program D (Sets D I)) : Prop where
  zf : ModelsZF D
  dc : DC D
  dom : I ∈ D
  states : B ∈ D
  letters : C ∈ D
  subB : B ⊆ w.state
  subC : C ⊆ Sets D I
  start : w.start.val ∈ B
  zero : (∅ : Z) ∈ C
  win : w.Wins .second (game D I)

variable (board : BoardFor D I B C cut)
include board

theorem can_answer {i : ℕ} (even : turn i = .first)
    (h : Alive D I B C cut.rule cut.start.val a u i) :
    ∃ z ∈ prod B C, step continueCut D (params D I B C cut.rule a) cut.start.val u (i+1) z := by
  have m := board.zf
  obtain ⟨eq,_,hb,_,hc,z,_,k,r,p⟩ := h.1 even
  have e := (offer_next (w := cut) m (m.power _ board.dom) board.subC (visible u) i).mp r
  unfold Allows at e
  rw [← eq] at e
  have ne : turn (i+1) ≠ .first := fun h => (Tuples.next_turn i).mp h even
  exact ⟨z,k.symm ▸ pair_mem_prod.mpr ⟨hb,hc⟩,
    fun t => (ne ((Weak.Device.round_iff m (i+1)).mp t)).elim,
    fun _ => ⟨_,natZ_lt.mpr (Nat.lt_succ_self i),_,(visible u i).property,_,hb,_,hc,
      _,fst_in m.trans (m.trans _ cut.instructions e),(succ_iff _ _).mpr rfl,
      history_at (visible u) (Nat.lt_succ_self i),k,rfl,e,p⟩⟩

theorem not_forever (ha : a ∈ I) (hu : playZ u ∈ D)
    (all : ∀ n, Alive D I B C cut.rule cut.start.val a u n) : False := by
  have good : Respects cut .second u := by
    intro n
    constructor
    · intro e
      exact ((all n).2 (by rw [e]; decide)).1
    · intro e
      have f : turn n = .first := by cases k : turn n <;> simp_all
      exact ((all n).1 f).1
  have m := board.zf
  have bad := finish m (m.power _ board.dom) board.states board.letters board.win
    board.subB board.subC u hu good
  apply bad
  apply (game_iff m board.subC (visible_mem m board.states board.letters u hu)).mpr
  refine ⟨a,ha,?_⟩
  intro n e
  exact ((all (n+1)).2 (fun t => (Tuples.next_turn n).mp t e)).2 n rfl

def Stuck (D I B C E a l r : Z) :=
  ∀ A ∈ C, ¬ CanKeep D omegaZ (Sets D I) B C E I a l r A

theorem stopped (ha : a ∈ I) :
    ∃ u : Tape.Stream B C, playZ u ∈ D ∧ ∃ n, turn n = .first ∧
      (∀ i < n, Alive D I B C cut.rule cut.start.val a u i) ∧
      Stuck D I B C cut.rule a (posZ (prefixAt (visible u) n)) (state cut.start.val u n) := by
  classical
  have m := board.zf
  have v : InModel D (params D I B C cut.rule a) := by
    intro i; fin_cases i
    exact Weak.Device.rounds_mem m _
    exact board.letters
    exact m.omega_mem
    exact m.power _ board.dom
    exact board.states
    exact cut.instructions
    exact board.dom
    exact m.trans _ board.dom ha
  obtain ⟨y,hy,h⟩ := run m board.dc board.states board.letters board.start ⟨_,board.zero⟩
    (@continue_code) v
  let P := fun i => Alive D I B C cut.rule cut.start.val a y i
  have fail : ∃ n, ¬ P n := by
    by_contra k
    exact not_forever board ha hy (fun i => Classical.byContradiction fun t => k ⟨i,t⟩)
  let n := Nat.find fail
  have first : ∀ i < n, P i := fun i t => Classical.byContradiction (Nat.find_min fail t)
  have no : ¬ ∃ z ∈ prod B C, step continueCut D (params D I B C cut.rule a) cut.start.val y n z :=
    fun e => Nat.find_spec fail (alive_of_step m (h n e))
  have even : turn n = .first := by
    have aux (i : ℕ) (hi : n = i+1) : turn (i+1) = .first := by
      apply (Tuples.next_turn i).mpr
      intro e
      apply no
      rw [hi]
      exact can_answer board e (first i (by omega))
    cases k : n with
    | zero => rfl
    | succ i => exact aux _ k
  refine ⟨_,hy,n,even,first,?_⟩
  intro A aC e
  exact no ⟨_,pair_mem_prod.mpr ⟨state_mem board.start y n,aC⟩,fun _ => ⟨_,aC,rfl,e⟩,
    fun k => (k ((Weak.Device.round_iff m n).mpr even)).elim⟩
end Cut

end
end UniversalDet.TA
