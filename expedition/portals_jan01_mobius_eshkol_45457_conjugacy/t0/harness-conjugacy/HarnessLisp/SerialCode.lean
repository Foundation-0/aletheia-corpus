import HarnessLisp.RelayCost
import HarnessLisp.DataInternal
import HarnessLisp.TreeFold

/-! Extract an effective operation on program codes from the internal
    image operations. Two fixed programs and repeated composition then
    implement parameter insertion. No syntax of native programs is used. -/
namespace HarnessLisp.SerialCode
open Unmarked DataFlow DataInternal RichTree RichTree.X

def Composes (R : Run) :=
  ∃ f, Total f ∧ ∀ p q s x z v, R s (f (cell p q)) x z v ↔
    ∃ y t, R s p x y t ∧ R t q y z v

/-- First install the left program, then build its composition with the
    right program. Both calls are total on the inputs used here. -/
theorem of_strong {M : System} (a : DataModel.Format M) (e : Computed a.run)
    (h : Nonempty M.Strong) : Composes a.run := by
  obtain ⟨b, eval⟩ := e
  obtain ⟨w⟩ := h
  obtain ⟨d, install⟩ := w.install
  obtain ⟨c, build⟩ := w.build
  have push (p : X) : ∃ u, a.run nil (a.val d) p p u ∧
      (w.image.log (a.get u))[0]? = some (a.obj p) := by
    obtain ⟨t, hit, log⟩ := install (a.get nil) (a.obj p)
    exact ⟨a.put t, by simpa only [DataModel.Format.run, a.obj_val, a.get_put] using hit,
      by rw [a.get_put, log]; rfl⟩
  let u p := (push p).choose
  have saved : Total (fun p => cell p (u p)) :=
    .circuit b (.pair (.lit (a.val d)) (.pair (.lit nil) .copy))
      (fun p => (eval ..).mp (push p).choose_spec.1)
  have make (p q : X) : ∃ r, a.run (u p) (a.val c) q r (u p) ∧
      M.Serial (a.obj p) (a.obj q) (a.obj r) := by
    obtain ⟨r, hit, law⟩ := build _ _ (push p).choose_spec.2 (a.obj q)
    exact ⟨a.val r, by simpa only [DataModel.Format.run, a.obj_val, u] using hit,
      by rwa [a.obj_val]⟩
  let f z := (make (l z) (r z)).choose
  have code : Total (fun z => cell (f z) (u (l z))) :=
    .circuit b (.pair (.lit (a.val c)) (.pair (.comp .fst (.comp saved .snd)) .snd))
      (fun z => (eval ..).mp (make (l z) (r z)).choose_spec.1)
  refine ⟨f, code.comp .fst, fun p q s x z v => ?_⟩
  change M.run _ _ _ _ _ ↔ _
  rw [(make p q).choose_spec.2]
  constructor
  · rintro ⟨y, t, first, second⟩
    exact ⟨a.val y, a.put t,
      by simpa only [DataModel.Format.run, a.obj_val, a.get_put] using first,
      by simpa only [DataModel.Format.run, a.obj_val, a.get_put] using second⟩
  · rintro ⟨y, t, first, second⟩
    exact ⟨a.obj y, a.get t, first, second⟩

theorem post {R : Run} (h : Composes R) : Relay.Post R := by
  obtain ⟨make, total, law⟩ := h
  exact fun q => ⟨_, .comp (.pair .copy (.lit q)) total, fun p => law p q⟩

/-- A table indexed by all trees supplies a program prepending each
    index to the input. The successor adds just one composition. -/
private theorem insert {R : Run} (full : Full R) (c : Relay.Post R) :
    ∃ table, Total table ∧ ∀ a s x y t, R s (table a) x y t ↔
      cell a x = y ∧ s = t := by
  obtain ⟨base, init⟩ := full _ (.total (.pair (.pair (.lit nil) .snd) .fst))
  obtain ⟨inc, advance⟩ := full _ (.total (.pair
    (.pair (.comp (.comp .snd .fst) TreeOrder.step) (.comp .snd .snd)) .fst))
  obtain ⟨f, tf, law⟩ := c inc
  let update (a p : X) := if a = nil then base else f p
  have tu : Total (fun z => update (l z) (r z)) :=
    .test .fst (.lit nil) (.lit base) (.comp .snd tf)
  obtain ⟨table, total, first, step⟩ := TreeFold.fold (f := update) tu
  refine ⟨table, total, fun a s x y t => ?_⟩
  obtain ⟨n, rfl⟩ := TreeOrder.covers a
  induction n generalizing y t with
  | zero =>
    rw [TreeOrder.enum_zero, first]
    simp only [update, if_pos rfl, init, l, r, X.cell.injEq]
  | succ n ih =>
    have ne : TreeOrder.next (TreeOrder.enum n) ≠ nil := by
      obtain ⟨_, _, eq⟩ := TreeOrder.next_cell (TreeOrder.enum n)
      rw [eq]
      intro h
      cases h
    rw [TreeOrder.enum_succ, step]
    dsimp only [update]
    rw [if_neg ne, law]
    constructor
    · rintro ⟨z, u, left, right⟩
      obtain ⟨rfl, rfl⟩ := (ih _ _).mp left
      exact X.cell.inj ((advance ..).mp right)
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, _, (ih _ _).mpr ⟨rfl, rfl⟩, (advance ..).mpr rfl⟩

/-- The code supplier is uniform even though the original realizations
    of individual partial transformations were chosen nonuniformly. -/
theorem acceptable {R : Run} (e : Computed R) (full : Full R)
    (c : Relay.Post R) : DataCriterion.Acceptable R := by
  obtain ⟨table, total, prepend⟩ := insert full c
  obtain ⟨b, eval⟩ := e
  -- One fixed suffix interprets ((code, parameter), input).
  -- Its effective translation works even when there is no uniform
  -- choice of the compiler for a given suffix.
  have key := Total.snd.comp .fst
  have route := Total.pair (key.comp .fst) (.pair .fst (.pair (key.comp .snd) (.comp .snd .snd)))
  obtain ⟨p, run⟩ := full _ (.comp (.total route) (.base b))
  obtain ⟨f, tf, law⟩ := c p
  refine ⟨effective ⟨b, eval⟩, _, total.comp tf, ?_⟩
  intro F h
  have routeF := Total.pair (Total.snd.comp .fst) (.pair .fst (.comp .snd .snd))
  obtain ⟨k, work⟩ := full _ (.comp (.total routeF) h)
  refine ⟨k, fun s a x y t => ?_⟩
  change R s (f (table (cell k a))) x y t ↔ _
  rw [law]
  constructor
  · rintro ⟨z, u, left, right⟩
    obtain ⟨rfl, rfl⟩ := (prepend ..).mp left
    obtain ⟨_, rfl, hit⟩ := (run ..).mp right
    have inner := (eval s k (cell a x) y t).mpr hit
    obtain ⟨_, rfl, goal⟩ := (work ..).mp inner
    exact goal
  · intro hit
    have inner := (work s (cell a x) y t).mpr ⟨_, rfl, hit⟩
    exact ⟨_, _, (prepend ..).mpr ⟨rfl, rfl⟩, (run ..).mpr ⟨_, rfl, (eval ..).mp inner⟩⟩

end HarnessLisp.SerialCode
