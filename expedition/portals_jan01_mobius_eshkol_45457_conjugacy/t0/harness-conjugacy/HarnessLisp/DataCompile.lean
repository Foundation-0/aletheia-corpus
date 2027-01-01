import HarnessLisp.DataFlow
import HarnessLisp.FlowCompile
import HarnessLisp.FlowEqual
import HarnessLisp.RichLive

/-! Realization of data transformations on the software machine.
    The entire computation preserves an arbitrary live image. -/
namespace HarnessLisp.DataCompile
open RichTree RichTree.X RichLive DataFlow

private theorem chain {s p q x y z : X}
    (a : T.run s p x y s) (b : T.run s q y z s) : T.run s (seq p q) x z s :=
  Use.seq (p := p) (q := q) a b

private theorem both {s p q x y z : X}
    (a : T.run s p x y s) (b : T.run s q x z s) : T.run s (fork p q) x (cell y z) s :=
  Use.fork (p := p) (q := q) a b

private def gate (test p q : X) := app (seq test (cond (lit p) (lit q))) keep

private theorem yes {s test p q x y : X}
    (a : T.run s test x nil s) (b : T.run s p x y s) : T.run s (gate test p q) x y s :=
  Use.app (p := seq test (cond (lit p) (lit q))) (q := keep) (a := p)
    (Use.seq (p := test) (q := cond (lit p) (lit q)) a
      (Use.yes (p := lit p) (q := lit q) Use.lit)) Use.keep b

private theorem no {s test p q x y v w : X}
    (a : T.run s test x (cell v w) s) (b : T.run s q x y s) : T.run s (gate test p q) x y s :=
  Use.app (p := seq test (cond (lit p) (lit q))) (q := keep) (a := q)
    (Use.seq (p := test) (q := cond (lit p) (lit q)) a
      (Use.no (p := lit p) (q := lit q) Use.lit)) Use.keep b

/-- A recursive call receives the same code and the next datum.
    The flag and the datum are read from the same transition. -/
private def loopBody (c : X) : X :=
  seq (fork left (seq right c))
    (gate (seq right left) (seq right right) (app left (fork left (seq right right))))

private theorem loop_run {c x y : X} {next : X → X}
    (step : ∀ s z : X, T.run s c z (next z) s) (h : Trace next x y) (s : X) :
    T.run s (loopBody c) (cell (loopBody c) x) y s := by
  induction h with
  | @done x v e =>
    have k := step s x
    rw [e] at k
    unfold loopBody
    refine chain (both (y := loopBody c) Use.left (chain Use.right k)) ?_
    exact yes (Use.seq (p := right) (q := left) Use.right Use.left)
      (Use.seq (p := right) (q := right) Use.right Use.right)
  | @more x v w t y e _ ih =>
    have k := step s x
    rw [e] at k
    unfold loopBody
    refine chain (both (y := loopBody c) Use.left (chain Use.right k)) ?_
    refine no (v := v) (w := w) (Use.seq (p := right) (q := left) Use.right Use.left) ?_
    exact Use.app (p := left) (q := fork left (seq right right)) (a := loopBody c)
      (b := cell (loopBody c) t) Use.left
      (Use.fork (p := left) (q := seq right right) Use.left
        (Use.seq (p := right) (q := right) Use.right Use.right)) ih

theorem total {f} (h : Total f) : ∃ c : X, ∀ s x : X, T.run s c x (f x) s := by
  induction h with
  | @circuit f g b _ e ih =>
    obtain ⟨p,k⟩ := ih
    exact ⟨seq p (FlowCompile.compile b),fun s x => chain (k s x)
      ((FlowCompile.exact_run b s (g x) (f x) s).mpr ⟨e x,rfl⟩)⟩
  | copy => exact ⟨keep,fun _ _ => Use.keep⟩
  | lit a => exact ⟨lit a,fun _ _ => Use.lit⟩
  | fst =>
    refine ⟨cond keep left,?_⟩
    intro s x
    cases x with
    | nil => exact Use.yes (p := keep) (q := left) Use.keep
    | cell => exact Use.no (p := keep) (q := left) Use.left
  | snd =>
    refine ⟨cond keep right,?_⟩
    intro s x
    cases x with
    | nil => exact Use.yes (p := keep) (q := right) Use.keep
    | cell => exact Use.no (p := keep) (q := right) Use.right
  | pair _ _ a b =>
    obtain ⟨p,l⟩ := a
    obtain ⟨q,r⟩ := b
    exact ⟨fork p q,fun s x => both (l s x) (r s x)⟩
  | comp _ _ a b =>
    obtain ⟨p,l⟩ := a
    obtain ⟨q,r⟩ := b
    exact ⟨seq p q,fun s x => chain (l s x) (r s _)⟩
  | @test f g h k _ _ _ _ a b c d =>
    obtain ⟨p,p'⟩ := a
    obtain ⟨q,q'⟩ := b
    obtain ⟨v,v'⟩ := c
    obtain ⟨w,w'⟩ := d
    refine ⟨gate (seq (fork p q) (FlowCompile.compile FlowEqual.eqBody)) v w,?_⟩
    intro s x
    have e := (FlowCompile.exact_run FlowEqual.eqBody s (cell (f x) (g x)) _ s).mpr
      ⟨FlowEqual.equal (f x) (g x),rfl⟩
    have l := chain (both (p' s x) (q' s x)) e
    by_cases eq : f x = g x
    · simp only [if_pos eq] at l ⊢
      exact yes l (v' s x)
    · simp only [if_neg eq] at l ⊢
      exact no l (w' s x)
  | loop _ stops ih =>
    obtain ⟨c,k⟩ := ih
    refine ⟨seq (fork (lit (loopBody c)) keep) (loopBody c),?_⟩
    intro s x
    exact chain (Use.fork (p := lit (loopBody c)) (q := keep) Use.lit Use.keep)
      (loop_run k (stops x) s)

/-- The realization is exact on all inputs, including the absence of
    any successful return for an undefined data computation. -/
theorem compile {F} (g : Program F) :
    ∃ c : X, ∀ s x y u : X, T.run s c x y u ↔ F x y ∧ u = s := by
  induction g with
  | base b => exact FlowCompile.realizes b
  | total h =>
    obtain ⟨p,k⟩ := total h
    refine ⟨p,?_⟩
    intro s x y u
    constructor
    · intro w
      exact ⟨(T.det (k s x) w).1,(T.det w (k s x)).2⟩
    · rintro ⟨e,d⟩
      subst y u
      exact k s x
  | comp _ _ a b =>
    obtain ⟨p,l⟩ := a
    obtain ⟨q,r⟩ := b
    refine ⟨seq p q,?_⟩
    intro s x y u
    rw [serial]
    constructor
    · rintro ⟨z,t,i,j⟩
      obtain ⟨f,e⟩ := (l _ _ _ _).mp i
      subst t
      obtain ⟨g,d⟩ := (r _ _ _ _).mp j
      exact ⟨⟨z,f,g⟩,d⟩
    · rintro ⟨⟨z,f,g⟩,e⟩
      exact ⟨z,s,(l _ _ _ _).mpr ⟨f,rfl⟩,(r _ _ _ _).mpr ⟨g,e⟩⟩
  | @branch f F G e _ _ a b =>
    obtain ⟨c,k⟩ := total e
    obtain ⟨p,h⟩ := a
    obtain ⟨q,g⟩ := b
    refine ⟨gate c p q,?_⟩
    intro s x y u
    have d := k s x
    cases w : f x with
    | nil =>
      rw [w] at d
      have j : T.run s (seq c (cond (lit p) (lit q))) x p s :=
        chain d (Use.yes Use.lit)
      simp only [w,↓reduceIte]
      exact (apply_iff (q := keep) j Use.keep y u).trans (h s x y u)
    | cell a b =>
      rw [w] at d
      have j : T.run s (seq c (cond (lit p) (lit q))) x q s :=
        chain d (Use.no Use.lit)
      simp only [w,reduceCtorEq,↓reduceIte]
      exact (apply_iff (q := keep) j Use.keep y u).trans (g s x y u)
  | pair _ _ a b =>
    obtain ⟨p,l⟩ := a
    obtain ⟨q,r⟩ := b
    refine ⟨fork p q,?_⟩
    intro s x y u
    constructor
    · intro w
      change Use s (.fork p q) x y u at w
      cases w with
      | fork i j =>
        obtain ⟨f,e⟩ := (l _ _ _ _).mp i
        obtain ⟨g,d⟩ := (r _ _ _ _).mp j
        exact ⟨⟨_,_,f,g,rfl⟩,d.trans e⟩
    · rintro ⟨⟨v,w,f,g,rfl⟩,e⟩
      subst u
      exact both ((l _ _ _ _).mpr ⟨f,rfl⟩) ((r _ _ _ _).mpr ⟨g,rfl⟩)

end HarnessLisp.DataCompile
