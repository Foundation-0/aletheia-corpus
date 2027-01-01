import HarnessLisp.DataFlow

/-! A tree bounds the recursive calls of a circuit. A bounded computation
    returns nil when it cannot finish and (y,nil) on success. Only calls
    to the recursive body consume a level of the bound. -/
namespace HarnessLisp.Flow
open RichTree RichTree.X DataFlow

namespace Certificate

/-- Interpret an instruction with a supplied bounded recursive body. -/
private def layer (f : X → X) : C → X → X
  | .copy, x => cell x nil
  | .lit y, _ => cell y nil
  | .fst, x => if x = nil then nil else cell (l x) nil
  | .snd, x => if x = nil then nil else cell (r x) nil
  | .pair p q, x =>
    let a := layer f p x
    let b := layer f q x
    if a = nil then nil else if b = nil then nil else cell (cell (l a) (l b)) nil
  | .thenDo p q, x =>
    let a := layer f p x
    if a = nil then nil else layer f q (l a)
  | .branch p q, x => if x = nil then layer f p x else layer f q x
  | .choose t p q, x =>
    let a := layer f t x
    if a = nil then nil else if l a = nil then layer f p x else layer f q x
  | .stop, _ => nil
  | .recur, x => f x

private def bounded (b : C) : X → X → X
  | nil, _ => nil
  | cell w _, x => layer (fun z => bounded b w z) b x

private theorem sound_layer {f : X → X} {b : C}
    (ok : ∀ x, f x ≠ nil → Step b b x (l (f x))) (c : C) (x : X) :
    layer f c x ≠ nil → Step b c x (l (layer f c x)) := by
  induction c generalizing x with
  | copy => exact fun _ => .copy
  | lit => exact fun _ => .lit
  | fst =>
    cases x with
    | nil => exact fun h => (h rfl).elim
    | cell => exact fun _ => .fst
  | snd =>
    cases x with
    | nil => exact fun h => (h rfl).elim
    | cell => exact fun _ => .snd
  | pair p q i j =>
    rw [layer]
    split
    · exact fun h => (h rfl).elim
    next a =>
      split
      · exact fun h => (h rfl).elim
      next d => exact fun _ => .pair (i x a) (j x d)
  | thenDo p q i j =>
    rw [layer]
    split
    · exact fun h => (h rfl).elim
    next a => exact fun h => .thenDo (i x a) (j _ h)
  | branch p q i j =>
    cases x with
    | nil => exact fun h => .yes (i nil h)
    | cell => exact fun h => .no (j _ h)
  | choose t p q k i j =>
    rw [layer]
    split
    · exact fun h => (h rfl).elim
    next nz =>
      have test := k x nz
      cases e : l (layer f t x) with
      | nil =>
        rw [if_pos rfl]
        rw [e] at test
        exact fun h => .chooseNil test (i x h)
      | cell =>
        rw [if_neg (by intro h; cases h)]
        rw [e] at test
        exact fun h => .chooseCell test (j x h)
  | stop => exact fun h => (h rfl).elim
  | recur => exact fun h => .recur (ok x h)

private theorem sound (b : C) (w x : X) :
    bounded b w x ≠ nil → Step b b x (l (bounded b w x)) := by
  induction w generalizing x with
  | nil => exact fun h => (h rfl).elim
  | cell _ _ i _ => exact sound_layer i b x

private def fuel : Nat → X
  | 0 => nil
  | n + 1 => cell (fuel n) nil

private theorem complete {b c : C} {x y : X} (h : Step b c x y) :
    ∃ n, ∀ m ≥ n, layer (bounded b (fuel m)) c x = cell y nil := by
  induction h with
  | copy | lit | fst | snd => exact ⟨0, fun _ _ => rfl⟩
  | pair _ _ i j | thenDo _ _ i j | chooseNil _ _ i j | chooseCell _ _ i j =>
    obtain ⟨n, a⟩ := i
    obtain ⟨k, d⟩ := j
    refine ⟨max n k, fun m e => ?_⟩
    rw [layer, a m (by omega)]
    simp only [reduceCtorEq, if_false, l, if_true, d m (by omega)]
  | yes _ i | no _ i => exact i
  | recur _ i =>
    obtain ⟨n, a⟩ := i
    refine ⟨n+1, ?_⟩
    rintro (_|m) e
    · omega
    · exact a m (by omega)

/-- Each instruction receives a pair (remaining bound, ordinary input).
    The recursive instruction sends that pair to the outer circuit. -/
private def compile : C → C
  | .copy => .pair .snd (.lit nil)
  | .lit y => .lit (cell y nil)
  | .fst => .choose .snd (.lit nil) (.pair (.thenDo .snd .fst) (.lit nil))
  | .snd => .choose .snd (.lit nil) (.pair (.thenDo .snd .snd) (.lit nil))
  | .pair p q => .choose (compile p) (.lit nil)
      (.choose (compile q) (.lit nil)
        (.pair (.pair (.thenDo (compile p) .fst) (.thenDo (compile q) .fst)) (.lit nil)))
  | .thenDo p q => .choose (compile p) (.lit nil)
      (.thenDo (.pair .fst (.thenDo (compile p) .fst)) (compile q))
  | .branch p q => .choose .snd (compile p) (compile q)
  | .choose t p q => .choose (compile t) (.lit nil)
      (.choose (.thenDo (compile t) .fst) (compile p) (compile q))
  | .stop => .lit nil
  | .recur => .recur

private theorem select {b t p q : C} {x a y z : X} (test : Step b t x a)
    (yes : a = nil → Step b p x y) (no : a ≠ nil → Step b q x z) :
    Step b (.choose t p q) x (if a = nil then y else z) := by
  cases a with
  | nil => exact .chooseNil test (yes rfl)
  | cell => exact .chooseCell test (no (by intro h; cases h))

private theorem extract {b p : C} {x y : X} (e : Step b p x y) (ok : y ≠ nil) :
    Step b (.thenDo p .fst) x (l y) := by
  cases y with
  | nil => exact (ok rfl).elim
  | cell => exact .thenDo e .fst

private theorem compiled {b : C} {w : X} {f : X → X}
    (recStep : ∀ z, Step b .recur (cell w z) (f z)) (c : C) (x : X) :
    Step b (compile c) (cell w x) (layer f c x) := by
  induction c generalizing x with
  | copy => exact .pair .snd .lit
  | lit => exact .lit
  | fst =>
    cases x with
    | nil => exact .chooseNil .snd .lit
    | cell => exact .chooseCell .snd (.pair (.thenDo .snd .fst) .lit)
  | snd =>
    cases x with
    | nil => exact .chooseNil .snd .lit
    | cell => exact .chooseCell .snd (.pair (.thenDo .snd .snd) .lit)
  | pair p q i j =>
    rw [layer, compile]
    exact select (i x) (fun _ => .lit) (fun a =>
      select (j x) (fun _ => .lit) (fun d =>
        .pair (.pair (extract (i x) a) (extract (j x) d)) .lit))
  | thenDo p q i j =>
    rw [layer, compile]
    exact select (i x) (fun _ => .lit) (fun a =>
      .thenDo (.pair .fst (extract (i x) a)) (j _))
  | branch p q i j =>
    rw [layer, compile]
    exact select .snd (fun _ => i x) (fun _ => j x)
  | choose t p q k i j =>
    rw [layer, compile]
    exact select (k x) (fun _ => .lit) (fun a =>
      select (extract (k x) a) (fun _ => i x) (fun _ => j x))
  | stop => exact .lit
  | recur => exact recStep x

private def circuit (b : C) : C :=
  .choose .fst (.lit nil) (.thenDo (.pair (.thenDo .fst .fst) .snd) (compile b))

private theorem circuit_ok (b : C) (w x : X) :
    Step (circuit b) (circuit b) (cell w x) (bounded b w x) := by
  induction w generalizing x with
  | nil => exact .chooseNil .fst .lit
  | cell _ _ ih _ =>
    exact .chooseCell .fst (.thenDo (.pair (.thenDo .fst .fst) .snd)
      (compiled (fun z => .recur (ih z)) b x))

end Certificate

open Certificate

/-- A successful call has a finite, totally checkable depth witness.
    A failed test at one depth makes no assertion about larger bounds. -/
theorem certificate (b : C) :
    ∃ test : X → X, Total test ∧ ∀ x y, Step b b x y ↔ ∃ w, test (cell w (cell x y)) = nil := by
  have eval : Total (fun z => bounded b (l z) (l (r z))) :=
    .circuit (circuit b) (.pair .fst (.comp .snd .fst)) (fun _ => circuit_ok ..)
  have test := Total.test eval (.pair (.comp .snd .snd) (.lit nil))
    (.lit nil) (.lit (cell nil nil))
  refine ⟨_, test, fun x y => ?_⟩
  simp [l, r]
  constructor
  · intro hit
    obtain ⟨n, ok⟩ := complete hit
    exact ⟨fuel (n+1), ok n (Nat.le_refl _)⟩
  · rintro ⟨w, ok⟩
    have done := sound b w x (by rw [ok]; intro eq; cases eq)
    rw [ok] at done
    exact done

end HarnessLisp.Flow
