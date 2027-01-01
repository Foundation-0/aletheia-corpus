import HarnessLisp.Relay
import HarnessLisp.UniversalHarness
import HarnessLisp.TreeSeek
import HarnessLisp.FlowCertificate

/-! Recover a universal reading from any effective presentation. Two
    complementary success tests determine the root. Internal projections
    then supply representatives of the children for a tree traversal. -/
namespace HarnessLisp.Relay
open Unmarked DataFlow RichTree RichTree.X TreeOrder

/-- A total test with at least one witness per input admits an effective
    selector. Padding keeps witnesses available beyond every cursor. -/
private theorem select {test : X → X} (t : Total test)
    (w : ∀ x, ∃ y, test (cell x y) = nil) :
    ∃ f, Total f ∧ ∀ x, test (cell x (f x)) = nil := by
  let padded z := test (cell (l z) (l (r z)))
  have many : TreeSeek.Often padded := by
    intro x i
    obtain ⟨y, hit⟩ := w x
    have large (n : Nat) : ∃ z : X, ∀ k, k < n → sizeOf (enum k) < sizeOf z := by
      induction n with
      | zero => exact ⟨nil, by intros; omega⟩
      | succ n ih =>
        obtain ⟨z, hz⟩ := ih
        refine ⟨cell (enum n) z, fun k h => ?_⟩
        rw [X.cell.sizeOf_spec]
        by_cases e : k = n
        · subst k; omega
        · have := hz k (by omega)
          omega
    obtain ⟨z, hz⟩ := large i
    obtain ⟨j, hj⟩ := covers (cell y z)
    refine ⟨j, ?_, by rw [hj]; exact hit⟩
    apply Nat.le_of_not_lt
    intro lt
    have := hz j lt
    rw [hj, X.cell.sizeOf_spec] at this
    omega
  have tp : Total padded := .comp (.pair .fst (.comp .snd .fst)) t
  obtain ⟨f, tf, h⟩ := TreeSeek.seek padded tp many
  refine ⟨_, tf.comp .fst, fun x => ?_⟩
  obtain ⟨_, _, hit, _⟩ := h x
  exact hit

variable {M : System} {d : M.X → X}

private theorem root_test (a : DataModel.Format M) (e : DataInternal.Computed a.run)
    (h : Reads M d) :
    ∃ root, Total root ∧ ∀ x, root x = nil ↔ d (a.obj x) = nil := by
  obtain ⟨p, left⟩ := h.2 (.branch .copy .stop)
  obtain ⟨q, right⟩ := h.2 .fst
  obtain ⟨b, run⟩ := e
  obtain ⟨check, tc, cert⟩ := Flow.certificate b
  let probe (i : X) := if i = nil then p else q
  have valid (x i : X) :
      (i = nil ↔ d (a.obj x) = nil) ↔
        ∃ y t, M.run (a.get nil) (probe i) (a.obj x) y t := by
    cases i with
    | nil =>
      constructor
      · intro hi
        have ok := (left (a.get nil) (a.obj x) nil).mp (by rw [hi.mp rfl]; exact .yes .copy)
        obtain ⟨y, t, hit, _⟩ := ok
        exact ⟨y, t, hit⟩
      · rintro ⟨y, t, hit⟩
        have ok := (left _ _ _).mpr ⟨y, t, hit, rfl⟩
        cases hx : d (a.obj x) with
        | nil => exact Iff.rfl
        | cell =>
          rw [hx] at ok
          cases ok with | no bad => cases bad
    | cell i j =>
      constructor
      · intro hi
        cases hx : d (a.obj x) with
        | nil => cases hi.mpr hx
        | cell u v =>
          obtain ⟨y, t, hit, _⟩ := (right (a.get nil) (a.obj x) u).mp (by rw [hx]; exact .fst)
          exact ⟨y, t, hit⟩
      · rintro ⟨y, t, hit⟩
        have ok := (right _ _ _).mpr ⟨y, t, hit, rfl⟩
        refine ⟨(fun bad => by cases bad), fun bad => ?_⟩
        rw [bad] at ok
        cases ok
  have tag := Total.snd.comp .fst
  have program : Total (fun z => a.val (probe (l (r z)))) := by
    have choose := Total.test tag (.lit nil) (.lit (a.val p)) (.lit (a.val q))
    have eq : (fun z => a.val (probe (l (r z)))) =
        (fun z => if l (r z) = nil then a.val p else a.val q) := by
      funext z
      unfold probe
      split <;> rfl
    rw [eq]
    exact choose
  have body := Total.snd.comp .snd
  have output := body.comp .snd
  have search := (Total.pair (body.comp .fst) (.pair
    (.pair program (.pair (.lit nil) .fst)) (.pair (output.comp .fst) (output.comp .snd)))).comp tc
  obtain ⟨f, tf, find⟩ := select search (by
    intro x
    let i := if d (a.obj x) = nil then nil else cell nil nil
    obtain ⟨y, t, hit⟩ := (valid x i).mp (by simp [i])
    have eval := (run nil (a.val (probe i)) x (a.val y) (a.put t)).mp (by
      simpa only [DataModel.Format.run, a.obj_val, a.get_put] using hit)
    obtain ⟨w, ok⟩ := (cert _ _).mp eval
    exact ⟨cell i (cell w (cell (a.val y) (a.put t))), ok⟩)
  refine ⟨_, tf.comp .fst, fun x => (valid x _).mpr ?_⟩
  have result := (cert _ _).mpr ⟨_, find x⟩
  have hit := (run ..).mpr result
  simp only [DataModel.Format.run, l, r, a.obj_val] at hit
  exact ⟨_, _, hit⟩

/-- Lift a total circuit on readouts to a total operation on representative
    codes by running its realizer from a fixed snapshot. -/
private theorem lift (a : DataModel.Format M) (e : DataInternal.Computed a.run)
    (h : Reads M d) (b : Flow.C) (f : X → X) (law : ∀ x, Flow.Step b b x (f x)) :
    ∃ g, Total g ∧ ∀ x, d (a.obj (g x)) = f (d (a.obj x)) := by
  obtain ⟨p, ok⟩ := h.2 b
  obtain ⟨c, run⟩ := e
  have hit x := (ok (a.get nil) (a.obj x) _).mp (law _)
  let y x := (hit x).choose
  let t x := (hit x).choose_spec.choose
  have total : Total (fun x => cell (a.val (y x)) (a.put (t x))) := by
    refine .circuit c (.pair (.lit (a.val p)) (.pair (.lit nil) .copy)) (fun x => ?_)
    apply (run ..).mp
    simpa only [DataModel.Format.run, a.obj_val, a.get_put, y, t] using
      (hit x).choose_spec.choose_spec.1
  refine ⟨_, total.comp .fst, fun x => ?_⟩
  simp only [l, a.obj_val]
  exact (hit x).choose_spec.choose_spec.2

/-- The pending tasks are either nil (combine two results) or a cell
    with the next representative in its first field. -/
private def merge (acc : X) := cell (cell (l (r acc)) (l acc)) (r (r acc))

private def update (test left right : X → X) (z : X) : X :=
  let todo := l z
  let acc := r z
  let task := l todo
  let rest := r todo
  let x := l task
  let more := cell (cell nil nil)
  if todo = nil then cell nil (l acc)
  else if task = nil then more (cell rest (merge acc))
  else if test x = nil then more (cell rest (cell nil acc))
  else more (cell (cell (cell (left x) nil)
    (cell (cell (right x) nil) (cell nil rest))) acc)

private theorem update_total {test left right : X → X}
    (h : Total test) (hl : Total left) (hr : Total right) : Total (update test left right) := by
  have task := Total.fst.comp .fst
  have rest := Total.fst.comp .snd
  have x := task.comp .fst
  have top := Total.snd.comp .fst
  have tail := Total.snd.comp .snd
  have combined := Total.pair (.pair (tail.comp .fst) top) (tail.comp .snd)
  have flag := Total.lit (cell nil nil)
  have jobs := Total.pair (.pair (x.comp hl) (.lit nil))
    (.pair (.pair (x.comp hr) (.lit nil)) (.pair (.lit nil) rest))
  exact .test .fst (.lit nil) (.pair (.lit nil) top)
    (.test task (.lit nil) (.pair flag (.pair rest combined))
      (.test (x.comp h) (.lit nil) (.pair flag (.pair rest (.pair (.lit nil) .snd)))
        (.pair flag (.pair jobs .snd))))

/-- Specify the answer for an arbitrary pending list. The actual
    transition uses only the root test and the two lifted selectors. -/
private def result (read : X → X) : X → X → X
  | nil, acc => l acc
  | cell nil tasks, acc => result read tasks (merge acc)
  | cell (cell x _) tasks, acc => result read tasks (cell (read x) acc)

private theorem traverse {test left right read : X → X}
    (h : ∀ x, test x = nil ↔ read x = nil)
    (hl : ∀ x, read (left x) = l (read x))
    (hr : ∀ x, read (right x) = r (read x)) :
    ∀ z, Trace (update test left right) z (result read (l z) (r z)) := by
  let tick := update test left right
  have pop (rest acc y : X) (t : Trace tick (cell rest (merge acc)) y) :
      Trace tick (cell (cell nil rest) acc) y :=
    .more (a := nil) (b := nil) rfl t
  have visit (v x a rest acc y : X) (eq : read x = v)
      (cont : Trace tick (cell rest (cell v acc)) y) :
      Trace tick (cell (cell (cell x a) rest) acc) y := by
    induction v generalizing x a rest acc with
    | nil =>
      exact .more (a := nil) (b := nil) (by simp [tick, update, l, r, (h x).mpr eq]) cont
    | cell u v i j =>
      have ne : test x ≠ nil := fun hit => by cases (eq.symm.trans ((h x).mp hit))
      have e₁ : read (left x) = u := by rw [hl, eq]; rfl
      have e₂ : read (right x) = v := by rw [hr, eq]; rfl
      have tail := pop rest (cell v (cell u acc)) y cont
      have rhs := j _ nil _ _ e₂ tail
      have lhs := i _ nil _ _ e₁ rhs
      exact .more (a := nil) (b := nil) (by simp [tick, update, l, r, ne]) lhs
  intro z
  cases z with
  | nil => exact .done rfl
  | cell tasks acc =>
    induction tasks generalizing acc with
    | nil => exact .done rfl
    | cell task rest _ ih =>
      cases task with
      | nil => exact pop _ _ _ (ih _)
      | cell x a => exact visit _ x a _ _ _ rfl (ih _)

/-- Data universality and effective evaluation force any such reading
    to be computable, with no finite bound on its fibres. -/
theorem read_total (a : DataModel.Format M) (e : DataInternal.Computed a.run)
    (h : Reads M d) : Total (fun z => d (a.obj z)) := by
  obtain ⟨test, tt, rt⟩ := root_test a e h
  obtain ⟨left, tl, hl⟩ := lift a e h (.branch .copy .fst) l (by
    intro x
    cases x with
    | nil => exact .yes .copy
    | cell => exact .no .fst)
  obtain ⟨right, tr, hr⟩ := lift a e h (.branch .copy .snd) r (by
    intro x
    cases x with
    | nil => exact .yes .copy
    | cell => exact .no .snd)
  have loop := Total.loop (update_total tt tl tr)
    (traverse (read := fun x => d (a.obj x)) rt hl hr)
  exact (Total.pair (.pair (.pair .copy (.lit nil)) (.lit nil)) (.lit nil)).comp loop

end HarnessLisp.Relay
