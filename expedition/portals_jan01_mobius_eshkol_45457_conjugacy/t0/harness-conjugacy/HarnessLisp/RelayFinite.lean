import HarnessLisp.RelayProduct
import HarnessLisp.RelayReference
import HarnessLisp.DataCircuit
import HarnessLisp.SerialCode

/-! A single hidden bit costs exactly two routes, even among systems
    with effective evaluation and effective composition with fixed suffixes. -/
namespace HarnessLisp.Relay
open Unmarked RichTree RichTree.X PointTest

private def bit : System where
  X := Bool
  S := Unit
  start := ()
  run _ p _ y _ := y = p
  det h g := ⟨h.trans g.symm, Subsingleton.elim ..⟩

private abbrev pair := sync T bit

private theorem reads (h : Reads T id) : Reads pair Prod.fst := by
  refine ⟨fun z => ⟨(z, false), rfl⟩, fun c => ?_⟩
  obtain ⟨p, law⟩ := h.2 c
  refine ⟨(p, false), fun s x z => ⟨?_, ?_⟩⟩
  · intro hit
    obtain ⟨y, t, run, eq⟩ := (law s.1 x.1 z).mp hit
    exact ⟨(y, false), (t, ()), ⟨run, rfl⟩, eq⟩
  · rintro ⟨y, t, run, eq⟩
    exact (law s.1 x.1 z).mpr ⟨y.1, t.1, run.1, eq⟩

private theorem routes (h : Routes T id 1) : Routes pair Prod.fst 2 := by
  obtain ⟨send, recv, law⟩ := h
  let tag : Bool → Fin 2 := fun b => if b then 1 else 0
  let val : Fin 2 → Bool := fun i => i == 1
  have decode (b : Bool) : b = val (tag b) := by cases b <;> rfl
  refine ⟨fun _ => (send 0, false), fun i => (recv 0, val i), fun s x => ?_⟩
  obtain ⟨i, y, t, run, restore⟩ := law s.1 x.1
  have eq : i = 0 := by omega
  subst i
  exact ⟨tag x.2, (y, false), (t, ()), ⟨run, rfl⟩,
    fun u z same => ⟨restore u.1 z.1 same, decode x.2⟩⟩

/-- A single receiver always returns its fixed bit. The argument is
    independent of which reading the channel uses. -/
private theorem one (d : pair.X → X) : ¬ Routes pair d 1 := by
  rintro ⟨_, recv, law⟩
  let b : Bool := (recv 0).2
  obtain ⟨i, y, _, _, restore⟩ := law pair.start (nil, !b)
  have eq : i = 0 := by omega
  subst i
  have bad : (!b) = b := (restore pair.start y rfl).2
  exact (show ∀ x : Bool, (!x) ≠ x by decide) b bad

open TreeOrder DataFlow FlowEval

-- The left child of the successor is empty for a false bit. For
-- a true bit it stores the successor of the original left child.
private def first (z : X) := l (next z)
private def second (z : X) := r (next z)
private def join (a b : X) := prev (cell a b)

private theorem first_join (a b) : first (join a b) = a := by
  unfold first join
  rw [next_prev _ (by intro e; cases e)]
  rfl

private theorem second_join (a b) : second (join a b) = b := by
  unfold second join
  rw [next_prev _ (by intro e; cases e)]
  rfl

private theorem join_parts (x) : join (first x) (second x) = x := by
  obtain ⟨a, b, e⟩ := next_cell x
  unfold first second join
  rw [e]
  change prev (cell a b) = x
  rw [← e, prev_next]

private def pack (x : X) : Bool → X
  | false => join nil x
  | true => join (next (first x)) (second x)

private def datum (z : X) :=
  if first z = nil then second z else join (prev (first z)) (second z)

private def flag (z : X) := if first z = nil then false else true

private theorem unpack (x : X) (b : Bool) :
    datum (pack x b) = x ∧ flag (pack x b) = b := by
  cases b with
  | false => simp only [pack, datum, flag, first_join, second_join, if_true, and_self]
  | true =>
    have ne : next (first x) ≠ nil := by
      obtain ⟨a, c, e⟩ := next_cell (first x)
      rw [e]
      intro h
      cases h
    simp only [pack, datum, flag, first_join, second_join, if_neg ne, prev_next,
      join_parts, and_self]

private theorem repack (z : X) : pack (datum z) (flag z) = z := by
  by_cases h : first z = nil
  · simp only [datum, flag, if_pos h, pack]
    exact h ▸ join_parts z
  · simp only [datum, flag, if_neg h, pack, first_join, second_join, next_prev _ h, join_parts]

private def format : DataModel.Format pair where
  val v := pack v.1 v.2
  obj z := (datum z, flag z)
  put s := s.1
  get s := (s, ())
  obj_val z := Prod.ext (unpack z.1 z.2).1 (unpack z.1 z.2).2
  val_obj := repack
  get_put _ := rfl
  put_get _ := rfl
  empty := rfl

private theorem td : Total datum := by
  have a := step.comp .fst
  have b := step.comp .snd
  have h := Total.test a (.lit nil) b (.comp (.pair (a.comp previous) b) previous)
  exact h

private theorem tp (b : Bool) : Total (fun x => pack x b) := by
  cases b with
  | false => exact .comp (.pair (.lit nil) .copy) previous
  | true => exact .comp (.pair (.comp (.comp step .fst) step) (.comp step .snd)) previous

private theorem mix : Total (fun z => pack (r z) (flag (l z))) := by
  have h := Total.test (.comp .fst (.comp step .fst)) (.lit nil)
    (.comp .snd (tp false)) (.comp .snd (tp true))
  suffices (fun z => pack (r z) (flag (l z))) =
      (fun z => if first (l z) = nil then pack (r z) false else pack (r z) true) by
    rw [this]
    exact h
  funext z
  unfold flag
  split <;> rfl

private theorem run_iff (s p x y t : X) :
    format.run s p x y t ↔ T.run s (datum p) (datum x) (datum y) t ∧ flag y = flag p :=
  Iff.rfl

private theorem evaluation : DataInternal.Computed format.run := by
  have req := Total.pair (.comp .fst td) (.pair (.comp .snd .fst) (.comp (.comp .snd .snd) td))
  have task := Program.pair (.total .fst) (.comp (.total req) (.base evaluator))
  have rejoin := Total.pair (.comp (.pair .fst (.comp .snd .fst)) mix) (.comp .snd .snd)
  refine DataInternal.computed_of_effective ⟨_, .comp task (.total rejoin), ?_⟩
  intro s p x y t
  rw [run_iff]
  constructor
  · rintro ⟨hit, eq⟩
    refine ⟨_, ⟨p, cell (datum y) t, rfl, ⟨_, rfl, (exact_run ..).mpr hit⟩, rfl⟩, ?_⟩
    change cell (pack (datum y) (flag p)) t = cell y t
    rw [← eq, repack]
  · rintro ⟨_, ⟨_, _, rfl, ⟨_, rfl, eval⟩, rfl⟩, eq⟩
    obtain ⟨_, _, _, z, u, e, o, hit⟩ := (exact_step ..).mp eval
    cases e
    cases o
    change cell (pack z (flag p)) u = cell y t at eq
    cases eq
    rw [(unpack ..).1, (unpack ..).2]
    exact ⟨hit, rfl⟩

private theorem post : Post format.run := by
  intro q
  have base := SerialCode.post
    (SerialCode.of_strong DataMain.tree UniversalIso.computed ⟨RichLive.strong⟩)
  obtain ⟨f, total, law⟩ := base (datum q)
  refine ⟨fun p => pack (f (datum p)) (flag q), (td.comp total).comp (tp (flag q)), ?_⟩
  intro p s x z v
  rw [run_iff, (unpack ..).1, (unpack ..).2]
  constructor
  · rintro ⟨hit, eq⟩
    obtain ⟨y, t, a, b⟩ := (law (datum p) s (datum x) (datum z) v).mp hit
    refine ⟨pack y (flag p), t, ?_⟩
    rw [run_iff, run_iff, (unpack ..).1, (unpack ..).2]
    exact ⟨⟨a, rfl⟩, b, eq⟩
  · rintro ⟨y, t, a, b⟩
    obtain ⟨h, _⟩ := (run_iff ..).mp a
    obtain ⟨i, eq⟩ := (run_iff ..).mp b
    exact ⟨(law (datum p) s (datum x) (datum z) v).mpr ⟨datum y, t, h, i⟩, eq⟩

theorem two :
    ∃ M : System, Software M ∧ (∃ d, Reads M d ∧ Routes M d 2) ∧
      ¬ ∃ d, Reads M d ∧ Routes M d 1 := by
  refine ⟨pair, ⟨format, evaluation, post⟩, ⟨_, reads reference.1, routes reference.2⟩, ?_⟩
  rintro ⟨d, _, h⟩
  exact one d h

end HarnessLisp.Relay
