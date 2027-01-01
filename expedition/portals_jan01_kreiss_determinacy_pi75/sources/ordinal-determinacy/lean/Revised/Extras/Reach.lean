import Revised.Extras.Eliminate

/-! Any finite transcript extends to a full internal transcript. The
unrestricted tails of x and r below are never parameters of the internal
construction. Only a finite prefix and a single default move are used. -/
namespace UniversalDet.Revised.Extras
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Search.Code.Small Companion Weak
variable {D X B C J A R : Z} {b : Seat}

variable {w : Program D X} {x : Play (Letter X)} {r : Play (Letter w.state)} {n : ℕ}

def Through (w : Program D X) (b : Seat) (x : Play (Letter X)) (r : Play (Letter w.state))
    (n : ℕ) : Prop :=
  r 0 = w.start ∧ ∀ i < n,
    (turn i = b → pair (r (i+1)).val (x i).val ∈ w.ask (prefixAt x i) (r i)) ∧
    (turn i ≠ b → r (i+1) = r i)

theorem prefix_eq {x y : Play (Letter X)} (a : ∀ i < n, x i = y i) :
    prefixAt x n = prefixAt y n := by
  unfold prefixAt
  exact congrArg List.ofFn (funext fun i => a _ i.isLt)

open TA.Tape

def prescribe : Rule 5 := fun W v i _ l r z =>
  (i ∈ v 0 → pair i z ∈ v 1) ∧
  (i ∉ v 0 →
    (i ∈ v 2 → ∃ k ∈ W, k = pair l r ∧ pair k z ∈ v 3) ∧
    (i ∉ v 2 → z = pair r (v 4)))

theorem continuation (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (h : Through w b x r n) :
    ∃ y : Tape.Stream w.state X, playZ y ∈ D ∧ Respects w b y ∧
      (∀ i < n, visible y i = x i) ∧
      (∀ i ≤ n, state w.start.val y i = (r i).val) := by
  let u : Tape.Stream w.state X := fun i => move (r (i+1)) (x i)
  let v := ![natZ n, posZ (prefixAt u n), Device.rounds b D,w.rule,(x 0).val]
  have hv : InModel D v := by
    intro j; fin_cases j
    exact natZ_mem m n
    exact posZ_internal m (m.product w.states hx) _
    exact Device.rounds_mem m b
    exact w.instructions
    exact m.trans _ hx (x 0).property
  have code : Coded prescribe := by intro β g i p l r z; unfold prescribe; firstOrder
  obtain ⟨y,hy,t⟩ := run m dc w.states hx w.start.property ⟨_,(x 0).property⟩ (@code) hv
  have initial (i) (hi : i < n) : y i = u i := by
    have a : natZ i ∈ natZ n := natZ_lt.mpr hi
    have k := (t i ⟨_,(u i).property,fun _ => history_at u hi,fun e => (e a).elim⟩).1 a
    have f := posZ_isFunc (prefixAt u n)
    rw [Search.prefix_length] at f
    exact Subtype.ext ((f.2 _ a).unique k (history_at u hi))
  have letters (i) (hi : i < n) : visible y i = x i := by
    unfold visible
    rw [initial _ hi]
    unfold u
    rw [unpack_move]
  have states (i) (hi : i ≤ n) : state w.start.val y i = (r i).val := by
    cases i with
    | zero => exact congrArg Subtype.val h.1.symm
    | succ j =>
      rw [state,initial _ hi]
      unfold u
      rw [unpack_move]
  refine ⟨y,hy,?_,letters,states⟩
  intro i
  by_cases e : i < n
  · refine ⟨?_,fun k => (states _ e).trans
      ((congrArg Subtype.val ((h.2 i e).2 k)).trans (states _ e.le).symm)⟩
    intro k
    rw [initial _ e,states _ e.le,prefix_eq (n := i) (x := visible y) (y := x)
      (fun j a => letters _ (lt_trans a e))]
    exact (mem_sep.mp ((h.2 i e).1 k)).2
  have out : natZ i ∉ natZ n := fun z => e (natZ_lt.mp z)
  have hr := state_mem w.start.property y i
  have ex : ∃ z ∈ prod w.state X, step prescribe D v w.start.val y i z := by
    by_cases j : turn i = b
    · obtain ⟨z,hz⟩ := w.total (prefixAt (visible y) i) ⟨_,hr⟩
      obtain ⟨a,c⟩ := mem_sep.mp hz
      exact ⟨_,a,fun l => (out l).elim,fun _ => ⟨fun _ =>
        ⟨_,m.ordered (posZ_internal m hx (prefixAt (visible y) i)) (m.trans _ w.states hr),
          rfl,c⟩,fun l => (l ((Device.round_iff m i).mpr j)).elim⟩⟩
    exact ⟨_,pair_mem_prod.mpr ⟨hr,(x 0).property⟩,fun l => (out l).elim,fun _ =>
      ⟨fun a => (j ((Device.round_iff m i).mp a)).elim,fun _ => rfl⟩⟩
  obtain ⟨c,d⟩ := (t i ex).2 out
  constructor
  · intro j
    obtain ⟨_,_,rfl,z⟩ := c ((Device.round_iff m i).mpr j)
    exact z
  intro j
  exact (pair_inj.mp ((entry y w.start.val i).symm.trans
    (d (fun a => j ((Device.round_iff m i).mp a))))).1

theorem attainable (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) (win : w.Wins b A)
    (h : Through w b x r n) :
    ∃ y : Play (Letter X), playZ y ∈ D ∧ Weak.Outcome b (playZ y) A ∧
      ∀ i < n, y i = x i := by
  obtain ⟨y,t,a,p,_⟩ := continuation m dc hx h
  exact ⟨_,visible_mem m w.states hx y t,finish m hx w.states hx win
    (fun _ k => k) (fun _ k => k) y t a,p⟩

end
end UniversalDet.Revised.Extras
