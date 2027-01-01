import HarnessLisp.Flow
import HarnessLisp.RichRunner
import HarnessLisp.RichLive

/-! A recursive first-order tree computation can run on an arbitrary
    image without modifying it. Each subprogram receives the pair of
    the compiled body and its current argument, including recursive calls. -/
namespace HarnessLisp.FlowCompile
open Flow RichTree RichTree.X RichLive

def select (p q : X) := seq right (cond (lit p) (lit q))

def body : C → X
  | .copy => right
  | .lit a => lit a
  | .fst => seq right left
  | .snd => seq right right
  | .pair p q => fork (body p) (body q)
  | .thenDo p q => seq (fork left (body p)) (body q)
  | .branch p q => app (select (body p) (body q)) keep
  | .choose t l r => app (seq (body t) (cond (lit (body l)) (lit (body r)))) keep
  | .stop => cell (num 11) nil
  | .recur => app left keep

def compile (b : C) := seq (fork (lit (body b)) keep) (body b)

private theorem select_nil (s c p q : X) : T.run s (select p q) (cell c nil) p s :=
  Use.seq (p := right) (q := cond (lit p) (lit q)) Use.right
    (Use.yes (p := lit p) (q := lit q) Use.lit)

private theorem select_cell (s c p q a d : X) :
    T.run s (select p q) (cell c (cell a d)) q s :=
  Use.seq (p := right) (q := cond (lit p) (lit q)) Use.right
    (Use.no (p := lit p) (q := lit q) Use.lit)

theorem sound {b p x y} (h : Step b p x y) (s : X) :
    T.run s (body p) (cell (body b) x) y s := by
  induction h with
  | copy => exact Use.right
  | lit => exact Use.lit
  | fst => exact Use.seq (p := right) (q := left) Use.right Use.left
  | snd => exact Use.seq (p := right) (q := right) Use.right Use.right
  | @pair p q _ _ _ _ _ l r => exact Use.fork (p := body p) (q := body q) l r
  | @thenDo p q _ _ _ _ _ l r =>
    exact Use.seq (p := fork left (body p)) (q := body q)
      (Use.fork (p := left) (q := body p) Use.left l) r
  | @yes p q _ _ ih =>
    exact Use.app (p := select (body p) (body q)) (q := keep) (a := body p)
      (select_nil ..) Use.keep ih
  | @no p q _ _ _ _ ih =>
    exact Use.app (p := select (body p) (body q)) (q := keep) (a := body q)
      (select_cell ..) Use.keep ih
  | @chooseNil t l r _ _ _ _ hyp ih =>
    exact Use.app (p := seq (body t) (cond (lit (body l)) (lit (body r)))) (q := keep)
      (a := body l) (Use.seq (p := body t) (q := cond (lit (body l)) (lit (body r)))
        hyp (Use.yes (p := lit (body l)) (q := lit (body r)) Use.lit)) Use.keep ih
  | @chooseCell t l r _ _ _ _ _ _ hyp ih =>
    exact Use.app (p := seq (body t) (cond (lit (body l)) (lit (body r)))) (q := keep)
      (a := body r) (Use.seq (p := body t) (q := cond (lit (body l)) (lit (body r)))
        hyp (Use.no (p := lit (body l)) (q := lit (body r)) Use.lit)) Use.keep ih
  | recur _ ih => exact Use.app (p := left) (q := keep) (a := body b) Use.left Use.keep ih

private theorem split_seq {n : Nat} {s p q x y u}
    (h : runFuel n s (seq p q) x = some (y,u)) :
    ∃ m, m < n ∧ ∃ z t, runFuel m s p x = some (z,t) ∧ runFuel m t q z = some (y,u) := by
  cases n with
  | zero => cases h
  | succ m =>
    change runOp (m+1) s (.seq p q) x = some (y,u) at h
    simp only [runOp, Option.bind_eq_some_iff] at h
    obtain ⟨⟨z,t⟩,a,b⟩ := h
    exact ⟨m,Nat.lt_succ_self _,z,t,a,b⟩

private theorem split_fork {n : Nat} {s p q x y u}
    (h : runFuel n s (fork p q) x = some (y,u)) :
    ∃ m, m < n ∧ ∃ z t w, runFuel m s p x = some (z,t) ∧
      runFuel m t q x = some (w,u) ∧ y = cell z w := by
  cases n with
  | zero => cases h
  | succ m =>
    change runOp (m+1) s (.fork p q) x = some (y,u) at h
    simp only [runOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨z,t⟩,a,⟨w,v⟩,b,e⟩ := h
    cases e
    exact ⟨m,Nat.lt_succ_self _,z,t,w,a,b,rfl⟩

private theorem split_app {n : Nat} {s p x y u : X}
    (h : runFuel n s (app p keep) x = some (y,u)) :
    ∃ m, m < n ∧ ∃ z t, runFuel m s p x = some (z,t) ∧ runFuel m t z x = some (y,u) := by
  cases n with
  | zero => cases h
  | succ m =>
    change runOp (m+1) s (.app p keep) x = some (y,u) at h
    simp only [runOp, Option.bind_eq_some_iff] at h
    obtain ⟨⟨z,t⟩,l,⟨w,v⟩,r,c⟩ := h
    have kr : Use t .keep x w v := runOp_sound r
    cases kr
    exact ⟨m,Nat.lt_succ_self _,z,t,l,c⟩

theorem reflectFuel {b p : C} {n : Nat} {s x y u : X}
    (h : runFuel n s (body p) (cell (body b) x) = some (y,u)) :
    Step b p x y ∧ u = s := by
  induction n using Nat.strongRecOn generalizing s p x y u with
  | ind n ih =>
    cases p with
    | copy =>
      have k : Use s .right (cell (body b) x) y u := runFuel_sound h
      cases k
      exact ⟨.copy,rfl⟩
    | lit a =>
      have k : Use s (.lit a) (cell (body b) x) y u := runFuel_sound h
      cases k
      exact ⟨.lit,rfl⟩
    | stop =>
      have k : Use s .fail (cell (body b) x) y u := runFuel_sound h
      cases k
    | fst =>
      obtain ⟨_,_,z,t,l,r⟩ := split_seq (p := right) (q := left) h
      have a : Use s .right (cell (body b) x) z t := runFuel_sound l
      cases a
      have k : Use s .left x y u := runFuel_sound r
      cases k
      exact ⟨.fst,rfl⟩
    | snd =>
      obtain ⟨_,_,z,t,l,r⟩ := split_seq (p := right) (q := right) h
      have a : Use s .right (cell (body b) x) z t := runFuel_sound l
      cases a
      have k : Use s .right x y u := runFuel_sound r
      cases k
      exact ⟨.snd,rfl⟩
    | pair p q =>
      obtain ⟨m,lt,z,t,w,l,r,rfl⟩ := split_fork (p := body p) (q := body q) h
      obtain ⟨a,e⟩ := ih m lt l
      subst t
      obtain ⟨c,d⟩ := ih m lt r
      exact ⟨.pair a c,d⟩
    | thenDo p q =>
      obtain ⟨m,lt,z,t,l,r⟩ := split_seq (p := fork left (body p)) (q := body q) h
      obtain ⟨m',lt',v,t',w,l₁,l₂,rfl⟩ := split_fork l
      have k : Use s .left (cell (body b) x) v t' := runFuel_sound l₁
      cases k
      obtain ⟨a,e⟩ := ih m' (Nat.lt_trans lt' lt) l₂
      subst t
      obtain ⟨c,d⟩ := ih m lt r
      exact ⟨.thenDo a c,d⟩
    | branch p q =>
      obtain ⟨m,lt,z,t,l,r⟩ := split_app (p := select (body p) (body q)) h
      cases x with
      | nil =>
        obtain ⟨a,e⟩ := T.det (runFuel_sound l) (select_nil ..)
        subst z t
        obtain ⟨k,d⟩ := ih m lt r
        exact ⟨.yes k,d⟩
      | cell a d =>
        obtain ⟨j,e⟩ := T.det (runFuel_sound l) (select_cell ..)
        subst z t
        obtain ⟨k,w⟩ := ih m lt r
        exact ⟨.no k,w⟩
    | choose test p q =>
      obtain ⟨m,lt,z,t,l,r⟩ := split_app
        (p := seq (body test) (cond (lit (body p)) (lit (body q)))) h
      obtain ⟨m',lt',v,w,l₁,l₂⟩ := split_seq l
      obtain ⟨a,e⟩ := ih m' (Nat.lt_trans lt' lt) l₁
      subst w
      have k : Use s (.cond (lit (body p)) (lit (body q))) v z t := runFuel_sound l₂
      cases k with
      | yes l =>
        have j : Use s (.lit (body p)) nil z t := l
        cases j
        obtain ⟨c,d⟩ := ih m lt r
        exact ⟨.chooseNil a c,d⟩
      | @no _ _ _ i j _ _ l =>
        have k : Use s (.lit (body q)) (cell i j) z t := l
        cases k
        obtain ⟨c,d⟩ := ih m lt r
        exact ⟨.chooseCell a c,d⟩
    | recur =>
      obtain ⟨m,lt,z,t,l,r⟩ := split_app (p := left) h
      have k : Use s .left (cell (body b) x) z t := runFuel_sound l
      cases k
      obtain ⟨a,d⟩ := ih m lt r
      exact ⟨.recur a,d⟩

theorem exact_body (b p : C) (s x y u : X) :
    T.run s (body p) (cell (body b) x) y u ↔ Step b p x y ∧ u = s := by
  constructor
  · intro h
    obtain ⟨n,k⟩ := run_iff_fuel.mp h
    exact reflectFuel k
  · rintro ⟨ev,e⟩
    subst u
    exact sound ev s

theorem exact_run (b : C) (s x y u : X) :
    T.run s (compile b) x y u ↔ Step b b x y ∧ u = s := by
  have init : T.run s (fork (lit (body b)) keep) x (cell (body b) x) s :=
    Use.fork (p := lit (body b)) (q := keep) Use.lit Use.keep
  rw [compile, serial, ← exact_body]
  constructor
  · rintro ⟨z,t,l,r⟩
    obtain ⟨a,d⟩ := T.det l init
    subst z t
    exact r
  · exact fun h => ⟨_,_,init,h⟩

theorem realizes (b : C) :
    ∃ code : X, ∀ s x y u : X, T.run s code x y u ↔ Step b b x y ∧ u = s :=
  ⟨compile b,exact_run b⟩

-- Replace every element of a list by nil using recursion on the tail.
#guard runFuel 18 keep
    (compile (.branch .copy (.pair (.lit nil) (.thenDo .snd .recur))))
    (cell keep (cell save nil)) == some (cell nil (cell nil nil),keep)

end HarnessLisp.FlowCompile
