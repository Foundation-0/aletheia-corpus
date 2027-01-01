import HarnessLisp.Isomorphism
import HarnessLisp.UnmarkedEvolution

/-! A resource measure on the unmarked call relation. The controller
    repeats a fixed finite list of address instructions. Every value
    comes from the seed or a previous call. Snapshots are unbounded. -/
namespace HarnessLisp.Width
open Unmarked Recovery

/-- Call one register on another and overwrite a register. Aliasing
    is permitted in all three positions. -/
structure Op (k : Nat) where
  fn : Fin k
  arg : Fin k
  dest : Fin k

structure Frame (M : System) (k : Nat) where
  state : M.S
  slot : Fin k → M.X

variable {M N : System} {k : Nat}

def Step (a : Op k) (f g : Frame M k) : Prop :=
  ∃ y, M.run f.state (f.slot a.fn) (f.slot a.arg) y g.state ∧
    ∀ i, g.slot i = if i = a.dest then y else f.slot i

inductive Steps : List (Op k) → Frame M k → Frame M k → Prop where
  | nil {f} : Steps [] f f
  | cons {a w f g h} : Step a f g → Steps w g h → Steps (a :: w) f h

def Shows (a : Op k) (f : Frame M k) (s : M.S) (p x : M.X) :=
  f.state = s ∧ f.slot a.fn = p ∧ f.slot a.arg = x

/-- One autonomous trace has two observation points per cycle.
    Every request occurs at the first point, including divergent ones.
    Every successful call actually runs at the second. The program
    called first in each cycle changes its behavior on every cycle. -/
structure Schedule (M : System) (k : Nat) where
  seed : M.X
  first : Op k
  rest : List (Op k)
  prepare : List (Op k)
  dispatch : Op k
  start : Nat → Frame M k
  shown : Nat → Frame M k
  ready : Nat → Frame M k
  boot : start 0 = ⟨M.start, fun _ => seed⟩
  cycle : ∀ n, Steps (first :: rest) (start n) (shown n) ∧
    Steps prepare (shown n) (ready n) ∧ Step dispatch (ready n) (start (n+1))
  expose : ∀ s p x, ∃ n, Shows dispatch (shown n) s p x
  execute : ∀ s p x y t, M.run s p x y t → ∃ n, Shows dispatch (ready n) s p x
  rewrite : ∀ i j, M.SameAction ((start i).slot first.fn) ((start j).slot first.fn) → i = j

def Feasible (M : System) (k : Nat) := Nonempty (Schedule M k)

/-- The minimum is specified relationally. A machine unable to perform
    the workload at any finite width has no finite minimum. -/
def Minimum (M : System) (k : Nat) :=
  Feasible M k ∧ ∀ n, Feasible M n → k ≤ n

theorem unique {j : Nat} (h : Minimum M k) (q : Minimum M j) : k = j :=
  Nat.le_antisymm (h.2 _ q.1) (q.2 _ h.1)

/-- The marked dispatch realizes the entire graph, including the
    result and the final snapshot, by determinism. -/
theorem Schedule.exact_call (c : Schedule M k) (s p x y t) :
    M.run s p x y t ↔ ∃ n, Shows c.dispatch (c.ready n) s p x ∧
      (c.start (n+1)).slot c.dispatch.dest = y ∧ (c.start (n+1)).state = t := by
  have law (n) (h : Shows c.dispatch (c.ready n) s p x) :
      M.run s p x ((c.start (n+1)).slot c.dispatch.dest) (c.start (n+1)).state := by
    obtain ⟨z, hit, out⟩ := (c.cycle n).2.2
    rw [h.1, h.2.1, h.2.2] at hit
    rwa [out, if_pos rfl]
  constructor
  · intro run
    obtain ⟨n, h⟩ := c.execute _ _ _ _ _ run
    exact ⟨n, h, M.det (law n h) run⟩
  · rintro ⟨n, h, rfl, rfl⟩
    exact law n h

/-- A location for the request and the ability to make one further
    call suffice here. These frames need not share a seed or a trace. -/
def Resumable (M : System) (k : Nat) : Prop :=
  ∃ a : Op k, ∀ s p x, ∃ (f g : Frame M k) (b : Op k), Shows a f s p x ∧ Step b f g

theorem resumable (h : Feasible M k) : Resumable M k := by
  obtain ⟨c⟩ := h
  refine ⟨c.dispatch, fun s p x => ?_⟩
  obtain ⟨n, showReq⟩ := c.expose s p x
  have next {w} {f : Frame M k} (before : Steps w (c.shown n) f)
      (after : Step c.dispatch f (c.start (n+1))) : ∃ a g, Step a (c.shown n) g := by
    cases before with
    | nil => exact ⟨_, _, after⟩
    | cons k _ => exact ⟨_, _, k⟩
  obtain ⟨_, before, after⟩ := c.cycle n
  obtain ⟨a, g, step⟩ := next before after
  exact ⟨_, g, a, showReq, step⟩

/-- A single failing self-application is enough. At its exposure, two
    slots would both contain the failing program, leaving no way out. -/
theorem lower (distinct : ∃ x y : M.X, x ≠ y)
    (blocked : ∃ s d, ¬ M.Succeeds s d d) (h : Resumable M k) : 3 ≤ k := by
  obtain ⟨a, showReq⟩ := h
  obtain ⟨x, y, ne⟩ := distinct
  obtain ⟨_, _, _, ⟨_, hx, hy⟩, _⟩ := showReq M.start x y
  have diff : a.fn ≠ a.arg := by
    intro eq
    rw [eq] at hx
    exact ne (hx.symm.trans hy)
  obtain ⟨s, d, stop⟩ := blocked
  obtain ⟨f, g, _, ⟨hs, hp, ha⟩, z, call, _⟩ := showReq s d d
  apply Nat.le_of_not_lt
  intro small
  have full (i : Fin k) : f.slot i = d := by
    have : i = a.fn ∨ i = a.arg := by omega
    rcases this with rfl | rfl
    · exact hp
    · exact ha
  rw [hs, full, full] at call
  exact stop ⟨z, g.state, call⟩

def Frame.map (e : Hom M N) (f : Frame M k) : Frame N k :=
  ⟨e.state f.state, fun i => e.code (f.slot i)⟩

private theorem map_step (e : Hom M N) {a : Op k} {f g : Frame M k} (h : Step a f g) :
    Step a (f.map e) (g.map e) := by
  obtain ⟨_, hit, eq⟩ := h
  refine ⟨_, e.run hit, ?_⟩
  intro i
  by_cases h : i = a.dest <;> simp only [Frame.map, eq, h, if_true, if_false]

private theorem map_steps (e : Hom M N) {w} {f g : Frame M k} (h : Steps w f g) :
    Steps w (f.map e) (g.map e) := by
  induction h with
  | nil => exact .nil
  | cons first _ ih => exact .cons (map_step e first) ih

private theorem map_shows (e : Iso M N) {a : Op k} {f : Frame M k} {s p x}
    (h : Shows a f (e.invHom.state s) (e.invHom.code p) (e.invHom.code x)) :
    Shows a (f.map e.toHom) s p x := by
  simp only [Shows, Frame.map, h.1, h.2.1, h.2.2, e.rightS, e.rightX, and_self]

private theorem transport (e : Iso M N) (h : Feasible M k) : Feasible N k := by
  obtain ⟨c⟩ := h
  refine ⟨⟨e.toHom.code c.seed, c.first, c.rest, c.prepare, c.dispatch,
    fun i => (c.start i).map e.toHom, fun i => (c.shown i).map e.toHom,
    fun i => (c.ready i).map e.toHom, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [c.boot, Frame.map, e.toHom.start]
  · intro n
    obtain ⟨u, v, w⟩ := c.cycle n
    exact ⟨map_steps _ u, map_steps _ v, map_step _ w⟩
  · intro s p x
    obtain ⟨n, ok⟩ := c.expose (e.invHom.state s) (e.invHom.code p) (e.invHom.code x)
    exact ⟨n, map_shows e ok⟩
  · intro s p x y t call
    obtain ⟨n, ok⟩ := c.execute _ _ _ _ _ (e.invHom.run call)
    exact ⟨n, map_shows e ok⟩
  · intro i j same
    apply c.rewrite
    intro s x y t
    have e' := same (e.toHom.state s) (e.toHom.code x) (e.toHom.code y) (e.toHom.state t)
    constructor
    · intro hit
      simpa only [Frame.map, e.leftX, e.leftS] using e.invHom.run (e'.mp (e.toHom.run hit))
    · intro hit
      simpa only [Frame.map, e.leftX, e.leftS] using e.invHom.run (e'.mpr (e.toHom.run hit))

theorem invariant (e : Iso M N) : Feasible M k ↔ Feasible N k :=
  ⟨transport e, transport ⟨e.invHom, e.toHom, e.rightX, e.leftX, e.rightS, e.leftS⟩⟩

theorem minimum_iff (e : Iso M N) : Minimum M k ↔ Minimum N k :=
  ⟨fun h => ⟨(invariant e).mp h.1, fun _ w => h.2 _ ((invariant e).mpr w)⟩,
   fun h => ⟨(invariant e).mpr h.1, fun _ w => h.2 _ ((invariant e).mp w)⟩⟩

end HarnessLisp.Width
