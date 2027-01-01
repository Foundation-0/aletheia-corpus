import HarnessLisp.Flow
import HarnessLisp.RichTree

/-! A first-order recursive circuit evaluates serialized trees by
    inspecting a bounded prefix of the program and recurring on
    serialized calls. Both directions account for all finite runs. -/
namespace HarnessLisp.FlowEval
open Flow RichTree RichTree.X

private abbrev Rel := X → X → Prop
private abbrev K := X → Prop

/-- Interpret one layer, with a relation supplying recursive results. -/
private def go (R : Rel) : C → X → K → Prop
  | .copy, z, k => k z
  | .lit a, _, k => k a
  | .fst, nil, _ | .snd, nil, _ | .stop, _, _ => False
  | .fst, cell a _, k => k a
  | .snd, cell _ b, k => k b
  | .pair p q, z, k => go R p z (fun a => go R q z (fun b => k (cell a b)))
  | .thenDo p q, z, k => go R p z (fun a => go R q a k)
  | .branch l _, nil, k => go R l nil k
  | .branch _ r, cell a b, k => go R r (cell a b) k
  | .choose t l r, z, k => go R t z (fun
      | nil => go R l z k
      | cell _ _ => go R r z k)
  | .recur, z, k => ∃ a, R z a ∧ k a

private theorem sound {R : Rel} {b : C}
    (closed : ∀ x y, go R b x (fun z => z = y) → R x y)
    {c x y} (h : Step b c x y) {k : K} (e : k y) : go R c x k := by
  induction h generalizing k with
  | copy | lit | fst | snd => exact e
  | pair _ _ a b | thenDo _ _ a b =>
    rw [go]
    exact a (b e)
  | yes _ a | no _ a => rw [go]; exact a e
  | chooseNil _ _ a b | chooseCell _ _ a b =>
    rw [go]
    apply a
    exact b e
  | recur _ a => exact ⟨_,closed _ _ (a rfl),e⟩

private theorem realize {b : C} (c : C) {x : X} {k : K}
    (h : go (Step b .recur) c x k) : ∃ y, Step b c x y ∧ k y := by
  induction c generalizing x k with
  | copy => exact ⟨_,.copy,h⟩
  | lit => exact ⟨_,.lit,h⟩
  | fst => cases x with
    | nil => cases h
    | cell => exact ⟨_,.fst,h⟩
  | snd => cases x with
    | nil => cases h
    | cell => exact ⟨_,.snd,h⟩
  | stop => cases h
  | recur => exact h
  | pair _ _ l r =>
    rw [go] at h
    obtain ⟨_,a,m⟩ := l h
    obtain ⟨_,d,e⟩ := r m
    exact ⟨_,.pair a d,e⟩
  | thenDo _ _ l r =>
    rw [go] at h
    obtain ⟨_,a,m⟩ := l h
    obtain ⟨_,d,e⟩ := r m
    exact ⟨_,.thenDo a d,e⟩
  | branch _ _ l r =>
    cases x with
    | nil => obtain ⟨_,d,e⟩ := l (by rw [go] at h; exact h); exact ⟨_,.yes d,e⟩
    | cell => obtain ⟨_,d,e⟩ := r (by rw [go] at h; exact h); exact ⟨_,.no d,e⟩
  | choose _ _ _ t l r =>
    rw [go] at h
    obtain ⟨z,d,e⟩ := t h
    cases z with
    | nil => obtain ⟨_,a,g⟩ := l e; exact ⟨_,.chooseNil d a,g⟩
    | cell => obtain ⟨_,a,g⟩ := r e; exact ⟨_,.chooseCell d a,g⟩

/-- The recursive call receives the head. Its answer is checked to
    be a pair before the continuation sees it alongside the environment. -/
private def stage (b : C) : C :=
  .thenDo (.pair (.thenDo .fst .recur) .snd) (.choose .fst .stop b)

private theorem go_stage (R : Rel) (b : C) (a z : X) (k : K) :
    go R (stage b) (cell a z) k ↔
    ∃ y t, R a (cell y t) ∧ go R b (cell (cell y t) z) k := by
  simp only [stage,go]
  constructor
  · rintro ⟨_|⟨y,t⟩,h,f⟩
    · cases f
    · exact ⟨y,t,h,f⟩
  · rintro ⟨y,t,h,f⟩
    exact ⟨_,h,f⟩

private def lift (p : C) : C := .thenDo .snd p
private def val : C := .thenDo .fst .fst
private def endState : C := .thenDo .fst .snd
private def arg : C := lift .snd
private def snap : C := lift .fst
private def operand : C := .thenDo .fst .snd
private def hd : C := .thenDo operand .fst
private def tl : C := .thenDo operand .snd
private def call (p s x b : C) : C :=
  .thenDo (.pair (.pair p (.pair s x)) .copy) (stage b)
private def secondCall (b : C) : C :=
  call hd snap arg (call (lift tl) endState (lift arg) b)

private def entry : Nat → C
  | 0 => .pair arg arg
  | 1 => .pair snap snap
  | 2 => .pair arg snap
  | 3 => .pair (.thenDo arg .fst) snap
  | 4 => .pair (.thenDo arg .snd) snap
  | 5 => .choose arg (.pair arg snap) .stop
  | 6 => .pair operand snap
  | 7 => call hd snap arg (call (lift tl) endState val .fst)
  | 8 => secondCall (.pair (.pair (lift val) val) endState)
  | 9 => secondCall (call (lift val) endState val .fst)
  | 10 => .choose arg (call hd snap arg .fst) (call tl snap arg .fst)
  | _ => .stop

private def select : Nat → Nat → C → C
  | 0, _, _ => .stop
  | n+1, i, t =>
    .choose t (entry i) (.choose (.thenDo t .fst)
      (select n (i+1) (.thenDo t .snd)) .stop)

def evaluator : C :=
  .choose .snd .stop (.choose .fst (.pair (.pair arg snap) snap) (select 11 0 val))

private theorem go_select (R : Rel) (n i : Nat) (t : C) (z a : X)
    (test : ∀ k, go R t z k ↔ k a) (k : K) (h : n ≤ 11) :
    go R (select n i t) z k ↔
      tag a < n ∧ go R (entry (i + tag a)) z k := by
  induction n generalizing i t a with
  | zero => simp [select,go]
  | succ n ih =>
    rw [select,go,test]
    cases a with
    | nil => simp [tag]
    | cell a b =>
      simp only [go,test]
      cases a with
      | nil =>
        have rest := ih (i+1) (.thenDo t .snd) b
          (fun k => by rw [go,test]; rfl) (by omega)
        simp only [tag,Nat.succ_lt_succ_iff,← Nat.add_assoc]
        simpa only [Nat.add_right_comm i 1] using rest
      | cell a b =>
        have no : ¬ 11 < n + 1 := by omega
        simp [tag,no]

private def ask (R : Rel) (p s x : X) (k : X → X → Prop) : Prop :=
  ∃ y t, R (cell p (cell s x)) (cell y t) ∧ k y t

private def body (R : Rel) (s : X) (k : K) : Op → X → Prop
  | .cons, x => k (cell (cell x s) s)
  | .save, x => k (cell x x)
  | .peek, _ => k (cell s s)
  | .keep, x => k (cell x s)
  | .left, cell a _ => k (cell a s)
  | .right, cell _ b => k (cell b s)
  | .zero, nil => k (cell nil s)
  | .lit v, _ => k (cell v s)
  | .seq p q, x => ask R p s x fun y t => ask R q t y fun z u => k (cell z u)
  | .fork p q, x => ask R p s x fun y t => ask R q t x fun z u => k (cell (cell y z) u)
  | .app p q, x => ask R p s x fun a t => ask R q t x fun b u =>
      ask R a u b fun y v => k (cell y v)
  | .cond p _, nil => ask R p s nil fun y t => k (cell y t)
  | .cond _ q, cell a b => ask R q s (cell a b) fun y t => k (cell y t)
  | _, _ => False

set_option maxHeartbeats 900000 in
private theorem reduce (R : Rel) (p s x : X) (k : K) :
    go R evaluator (cell p (cell s x)) k ↔ body R s k (decode p) x := by
  cases p with
  | nil => rfl
  | cell a b =>
    change go R (select 11 0 val) (cell (cell a b) (cell s x)) k ↔ _
    rw [go_select R _ _ _ _ a (fun _ => Iff.rfl) _ (by decide), Nat.zero_add]
    unfold decode
    dsimp only
    generalize tag a = n
    iterate 11
      cases n
      rotate_left
      rename_i n
    · have no : ¬ n + 11 < 11 := by omega
      constructor
      · exact fun h => (no h.1).elim
      · intro h; cases h
    all_goals
      cases b <;> cases x <;>
        simp only [entry,call,secondCall,go_stage,go,body,ask,lift,snap,arg,operand,hd,tl,
          val,endState,Nat.reduceAdd,Nat.reduceLT,true_and]

private def answer (s : X) (o : Op) (x : X) : X → Prop
  | nil => False
  | cell y t => Use s o x y t

private def spec : Rel
  | cell p (cell s x), z => answer s (decode p) x z
  | _, _ => False

private theorem body_sound {o : Op} {s x z : X}
    (h : body spec s (fun v => v = z) o x) : answer s o x z := by
  cases o with
  | cons | save | peek | keep | lit => rw [body] at h; subst z; constructor
  | left | right | zero =>
    cases x <;> rw [body] at h <;> first | contradiction | (subst z; constructor)
  | fail => cases h
  | seq =>
    obtain ⟨y,t,l,w,u,r,rfl⟩ := h
    exact Use.seq l r
  | fork =>
    obtain ⟨y,t,l,w,u,r,rfl⟩ := h
    exact Use.fork l r
  | app =>
    obtain ⟨a,t,l,b,u,r,y,v,m,rfl⟩ := h
    exact Use.app l r m
  | cond =>
    cases x with
    | nil => obtain ⟨y,t,l,rfl⟩ := h; exact Use.yes l
    | cell => obtain ⟨y,t,l,rfl⟩ := h; exact Use.no l

private theorem closed (x y : X) (h : go spec evaluator x (fun z => z = y)) : spec x y := by
  match x with
  | nil | cell _ nil => cases h
  | cell p (cell s z) => exact body_sound ((reduce spec p s z _).mp h)

private theorem wrap {p s o x y t} (e : decode p = o)
    (h : body (Step evaluator .recur) s (fun z => z = cell y t) o x) :
    Executes evaluator p s x y t := by
  rw [←e,←reduce] at h
  obtain ⟨_,g,rfl⟩ := realize _ h
  exact g

private theorem complete {s o x y t} (h : Use s o x y t) :
    ∀ p, decode p = o → Executes evaluator p s x y t := by
  induction h with
  | cons | save | peek | keep | left | right | zero | lit =>
    exact fun _ e => wrap e rfl
  | seq _ _ l r | fork _ _ l r =>
    exact fun _ e => wrap e ⟨_,_,Step.recur (l _ rfl),_,_,Step.recur (r _ rfl),rfl⟩
  | app _ _ _ l r m =>
    exact fun _ e => wrap e ⟨_,_,Step.recur (l _ rfl),_,_,Step.recur (r _ rfl),
      _,_,Step.recur (m _ rfl),rfl⟩
  | yes _ l | no _ l =>
    exact fun _ e => wrap e ⟨_,_,Step.recur (l _ rfl),rfl⟩

theorem exact_run (p s x y t : X) : Executes evaluator p s x y t ↔ T.run s p x y t :=
  ⟨fun h => closed _ _ (sound closed h rfl), fun h => complete h p rfl⟩

/-- The circuit accepts precisely well-formed input and output records
    of successful calls. In particular no malformed result can occur. -/
theorem exact_step (a b : X) :
    Step evaluator evaluator a b ↔
    ∃ p s x y t, a = cell p (cell s x) ∧ b = cell y t ∧ T.run s p x y t := by
  constructor
  · intro h
    have ok := closed _ _ (sound closed h rfl)
    match a, b with
    | cell p (cell s x), cell y t => exact ⟨p,s,x,y,t,rfl,rfl,ok⟩
    | nil, _ | cell _ nil, _ | cell _ (cell _ _), nil => cases ok
  · rintro ⟨p,s,x,y,t,rfl,rfl,h⟩
    exact (exact_run p s x y t).mpr h

end HarnessLisp.FlowEval
