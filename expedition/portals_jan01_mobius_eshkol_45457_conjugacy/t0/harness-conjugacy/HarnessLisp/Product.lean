import HarnessLisp.UniversalFeatures

/-! Synchronous execution keeps reflection, an extensible live image
    and serial composition. It also forces success domains to be
    rectangles, a restriction that no renumbering can remove. -/
namespace HarnessLisp.Product
open RichTree RichTree.X Unmarked Recovery UniversalHarness

def D : System where
  X := X × X
  S := X × X
  start := (nil, nil)
  run s p x y t := T.run s.1 p.1 x.1 y.1 t.1 ∧ T.run s.2 p.2 x.2 y.2 t.2
  det := by
    intro s p x y t z u f g
    obtain ⟨l, l'⟩ := T.det f.1 g.1
    obtain ⟨r, r'⟩ := T.det f.2 g.2
    exact ⟨Prod.ext l r, Prod.ext l' r'⟩

/-- Only positions present in both logs are visible. -/
def image : D.Image where
  log s := (RichLive.log s.1).zip (RichLive.log s.2)
  empty := rfl
  inspect i := by
    refine ⟨(RichLive.reader i, RichLive.reader i), ?_⟩
    intro s p hit x
    obtain ⟨l, r⟩ := List.getElem?_zip_eq_some.mp hit
    exact ⟨RichLive.reader_ok l _, RichLive.reader_ok r _⟩
  invoke i := by
    obtain ⟨q, h⟩ := RichLive.image.invoke i
    refine ⟨(q, q), ?_⟩
    intro s p hit x y t
    obtain ⟨l, r⟩ := List.getElem?_zip_eq_some.mp hit
    exact and_congr (h _ _ l _ _ _) (h _ _ r _ _ _)
  grow s p := ⟨(RichLive.push, RichLive.push), p, (cell p.1 s.1, cell p.2 s.2),
    ⟨RichLive.push_ok _ _, RichLive.push_ok _ _⟩, rfl⟩

theorem capable : D.Capable where
  inhabited := ⟨(nil, nil)⟩
  reflect := ⟨(RichLive.diag, RichLive.diag), fun _ _ _ _ =>
    and_congr (RichLive.diag_iff ..) (RichLive.diag_iff ..)⟩
  extend := ⟨image⟩
  closed := by
    intro p q
    refine ⟨(seq p.1 q.1, seq p.2 q.2), ?_⟩
    intro s x z v
    constructor
    · rintro ⟨l, r⟩
      obtain ⟨y, u, a, b⟩ := (RichLive.serial _ _ _ _ _ _).mp l
      obtain ⟨y', u', c, d⟩ := (RichLive.serial _ _ _ _ _ _).mp r
      exact ⟨(y, y'), (u, u'), ⟨a, c⟩, ⟨b, d⟩⟩
    · rintro ⟨y, u, ⟨a, c⟩, ⟨b, d⟩⟩
      exact ⟨Use.seq a b, Use.seq c d⟩

private theorem split (s : D.S) (p x : D.X) : D.Succeeds s p x ↔
    T.Succeeds s.1 p.1 x.1 ∧ T.Succeeds s.2 p.2 x.2 := by
  constructor
  · rintro ⟨_, _, l, r⟩
    exact ⟨⟨_, _, l⟩, ⟨_, _, r⟩⟩
  · rintro ⟨⟨y, t, l⟩, ⟨z, u, r⟩⟩
    exact ⟨(y, z), (t, u), l, r⟩

private theorem point (s x : X) :
    ∃ p, ∀ u y, T.Succeeds u p y ↔ u = s ∧ y = x := by
  -- A malformed (non-pair) output represents failure.
  have test := DataFlow.Total.test .copy (.lit (cell s x)) .copy (.lit nil)
  obtain ⟨p, h⟩ := DataInternal.full UniversalIso.acceptable_T.2 _ (.total test)
  refine ⟨p, fun u y => ⟨?_, ?_⟩⟩
  · rintro ⟨v, t, run⟩
    have e := (h u y v t).mp run
    split at e
    · exact X.cell.inj (by assumption)
    · cases e
  · rintro ⟨rfl, rfl⟩
    exact ⟨u, y, (h u y u y).mpr (if_pos rfl)⟩

/-- Every state–argument pair can be singled out by one success test. -/
theorem isolated (s : D.S) (x : D.X) :
    ∃ p, ∀ u y, D.Succeeds u p y ↔ u = s ∧ y = x := by
  obtain ⟨p, h⟩ := point s.1 x.1
  obtain ⟨q, k⟩ := point s.2 x.2
  refine ⟨(p, q), fun u y => ?_⟩
  rw [split, h, k]
  exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ⟨Prod.ext a c, Prod.ext b d⟩,
    by rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

theorem separated : D.Separated := by
  intro x y agree
  obtain ⟨p, h⟩ := isolated D.start x
  have hit := (agree D.start (fun _ base _ => base) p).mp ((h _ x).mpr ⟨rfl, rfl⟩)
  exact ((h _ _).mp hit).2.symm

/-- A rectangle cannot omit just one pair. -/
theorem rectangle (s : D.S) (p a : D.X)
    (h : ∀ x, x ≠ a → D.Succeeds s p x) : D.Succeeds s p a := by
  have fresh (x : X) : ∃ y : X, y ≠ x := by
    cases x with
    | nil => exact ⟨cell nil nil, by decide⟩
    | cell => exact ⟨nil, by simp⟩
  obtain ⟨b, hb⟩ := fresh a.1
  obtain ⟨c, hc⟩ := fresh a.2
  have l := h (a.1, c) (fun e => hc (congrArg Prod.snd e))
  have r := h (b, a.2) (fun e => hb (congrArg Prod.fst e))
  exact (split ..).mpr ⟨((split ..).mp l).1, ((split ..).mp r).2⟩

/-- Fail exactly on the empty argument, ignoring the parameter. -/
def exceptNil : Flow.C := .choose (.thenDo .snd .snd) .stop .snd

theorem no_cover (a : DataModel.Format D) : ¬ Covers a.run := by
  intro cov
  obtain ⟨p, h⟩ := cov exceptNil nil
  have all := rectangle (a.get nil) (a.obj p) (a.obj nil)
  have hit : D.Succeeds (a.get nil) (a.obj p) (a.obj nil) := by
    apply all
    intro x ne
    have eq := a.obj_val x
    cases e : a.val x with
    | nil => exact (ne (eq.symm.trans (congrArg a.obj e))).elim
    | cell b c =>
      rw [e] at eq
      rw [← eq]
      exact ⟨a.obj nil, a.get (cell b c), (h nil (cell b c) nil _).mpr
        (.chooseCell (.thenDo .snd .snd) .snd)⟩
  obtain ⟨y, t, run⟩ := hit
  have bad := (h nil nil (a.val y) (a.put t)).mp (by
    simpa only [DataModel.Format.run, a.obj_val, a.get_put] using run)
  cases bad with
  | chooseNil _ impossible => cases impossible
  | chooseCell test _ =>
    have e := FlowEqual.det test (.thenDo .snd .snd)
    cases e

theorem incomplete : ¬ Complete D := fun ⟨a, _, c, _⟩ => no_cover a c

theorem different : ¬ Nonempty (Iso D T) :=
  fun ⟨e⟩ => incomplete (UniversalIso.invariant e UniversalIso.reference)

end HarnessLisp.Product
