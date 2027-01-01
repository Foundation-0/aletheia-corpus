import HarnessLisp.RichLive
import HarnessLisp.RichRunner

/-! An untyped call-by-value source language with de Bruijn indices,
    lexical closures and arbitrary environments. Its compiler emits trees
    for the unmodified reference and uses no mutable scratch space. -/
namespace HarnessLisp.RichLambda
open RichTree RichTree.X RichLive

inductive Term where
  | var (i : Nat)
  | lam (body : Term)
  | call (fn arg : Term)

inductive Closure where
  | mk (body : Term) (environment : List Closure)

inductive Eval : List Closure → Term → Closure → Prop where
  | var {e i v} : e[i]? = some v → Eval e (.var i) v
  | lam {e b} : Eval e (.lam b) (.mk b e)
  | call {e f a b d x v} : Eval e f (.mk b d) → Eval e a x →
      Eval (x :: d) b v → Eval e (.call f a) v

/-- Given a pair of a closure and an argument, run the closure's
    code on the captured environment extended by the argument. -/
def invoke := app (seq left left) (fork right (seq left right))

def compile : Term → X
  | .var i => atIndex i
  | .lam b => fork (lit (compile b)) keep
  | .call f a => seq (fork (compile f) (compile a)) invoke

mutual
  def encode : Closure → X
    | .mk b d => cell (compile b) (env d)
  def env : List Closure → X
    | [] => nil
    | v :: d => cell (encode v) (env d)
end

theorem lookup_iff {s : X} {e : List Closure} {i : Nat} {y u : X} :
    T.run s (atIndex i) (env e) y u ↔ ∃ v, e[i]? = some v ∧ y = encode v ∧ u = s := by
  induction i generalizing e with
  | zero =>
    cases e with
    | nil =>
      change Use s .left nil y u ↔ _
      constructor
      · intro h; cases h
      · simp
    | cons a d =>
      change Use s .left (cell (encode a) (env d)) y u ↔ _
      simp only [List.getElem?_cons_zero, Option.some.injEq, exists_eq_left']
      constructor
      · intro h; cases h; exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩; exact .left
  | succ i ih =>
    rw [atIndex,serial]
    cases e with
    | nil =>
      constructor
      · rintro ⟨y,t,r,_⟩
        change Use s .right nil y t at r
        cases r
      · simp
    | cons a d =>
      rw [List.getElem?_cons_succ, ← ih]
      constructor
      · rintro ⟨y,t,r,q⟩
        change Use s .right (cell (encode a) (env d)) y t at r
        cases r
        exact q
      · exact fun q => ⟨env d,s,Use.right,q⟩

theorem invoke_iff {s p x d y u : X} :
    T.run s invoke (cell (cell p d) x) y u ↔ T.run s p (cell x d) y u :=
  apply_iff (s := s) (p := seq left left) (q := fork right (seq left right))
    (x := cell (cell p d) x) (a := p) (b := cell x d) (t := s) (u := s)
    (Use.seq (p := left) (q := left) Use.left Use.left)
    (Use.fork (p := right) (q := seq left right) Use.right
      (Use.seq (p := left) (q := right) Use.left Use.right)) y u

theorem sound {e t v} (h : Eval e t v) (s : X) :
    T.run s (compile t) (env e) (encode v) s := by
  induction h with
  | var hit => exact lookup_iff.mpr ⟨_,hit,rfl,rfl⟩
  | @lam e b => exact Use.fork (p := lit (compile b)) (q := keep) Use.lit Use.keep
  | @call e f a b d x v _ _ _ l r k =>
    rw [compile,serial]
    exact ⟨cell (encode (.mk b d)) (encode x),s,
      Use.fork (p := compile f) (q := compile a) l r,
      (invoke_iff (p := compile b) (d := env d) (x := encode x)).mpr k⟩

/-- Inverting an application uses the depth bound twice, once for
    the sequence and once for its fork or dynamic call. -/
private theorem invert {n : Nat} {e f a} {s y u : X}
    (h : runFuel n s (compile (.call f a)) (env e) = some (y,u)) :
    ∃ m, m < n ∧ ∃ l t r w,
      runFuel m s (compile f) (env e) = some (l,t) ∧
      runFuel m t (compile a) (env e) = some (r,w) ∧
      ∀ p d, l = cell p d → runFuel m w p (cell r d) = some (y,u) := by
  cases n with
  | zero => cases h
  | succ n =>
    change runOp (n+1) s (.seq (fork (compile f) (compile a)) invoke) (env e) = _ at h
    simp only [runOp, Option.bind_eq_some_iff] at h
    obtain ⟨⟨pair,w⟩,i,j⟩ := h
    cases n with
    | zero => cases i
    | succ m =>
      change runOp (m+1) s (.fork (compile f) (compile a)) (env e) = some (pair,w) at i
      simp only [runOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at i
      obtain ⟨⟨l,t⟩,b,⟨r,v⟩,c,z⟩ := i
      cases z
      refine ⟨m,by omega,l,t,r,v,b,c,?_⟩
      rintro p d rfl
      change runOp (m+1) v (.app (seq left left) (fork right (seq left right)))
        (cell (cell p d) r) = some (y,u) at j
      simp only [runOp, Option.bind_eq_some_iff] at j
      obtain ⟨⟨prog,t'⟩,j₁,⟨args,v'⟩,j₂,j₃⟩ := j
      have e₁ : Use v (.seq left left) (cell (cell p d) r) prog t' := runOp_sound j₁
      obtain ⟨rfl,rfl⟩ := deterministic (Use.seq (p := left) (q := left) Use.left Use.left) e₁
      have e₂ : Use v (.fork right (seq left right)) (cell (cell p d) r) args v' :=
        runOp_sound j₂
      obtain ⟨rfl,rfl⟩ := deterministic e₂
        (Use.fork (p := right) (q := seq left right) Use.right
          (Use.seq (p := left) (q := right) Use.left Use.right))
      exact j₃

theorem reflectFuel {n : Nat} {s e t y u}
    (h : runFuel n s (compile t) (env e) = some (y,u)) :
    ∃ v, Eval e t v ∧ y = encode v ∧ u = s := by
  induction n using Nat.strongRecOn generalizing s e t y u with
  | ind n ih =>
    cases t with
    | var i =>
      obtain ⟨v,hit,k⟩ := (lookup_iff (i := i) (e := e)).mp (runFuel_sound h)
      exact ⟨v,.var hit,k⟩
    | lam b =>
      exact ⟨_,.lam,T.det (runFuel_sound h) (sound (Eval.lam (e := e) (b := b)) s)⟩
    | call f a =>
      obtain ⟨m,lt,l,t,r,w,b,c,k⟩ := invert h
      obtain ⟨⟨body,d⟩,fn,rfl,rfl⟩ := ih m lt b
      obtain ⟨x,arg,rfl,rfl⟩ := ih m lt c
      obtain ⟨v,res,eq⟩ := ih m lt (e := x :: d) (t := body) (k (compile body) (env d) rfl)
      exact ⟨v,.call fn arg res,eq⟩

theorem exact_run {s e t y u} :
    T.run s (compile t) (env e) y u ↔ ∃ v, Eval e t v ∧ y = encode v ∧ u = s := by
  constructor
  · intro h
    obtain ⟨_,k⟩ := run_iff_fuel.mp h
    exact reflectFuel k
  · rintro ⟨v,ev,rfl,eq⟩
    subst u
    exact sound ev s

theorem terminates_iff {s : X} {e t} :
    T.Succeeds s (compile t) (env e) ↔ ∃ v, Eval e t v := by
  constructor
  · rintro ⟨_,_,h⟩
    obtain ⟨v,k,_⟩ := exact_run.mp h
    exact ⟨v,k⟩
  · rintro ⟨v,k⟩
    exact ⟨_,_,sound k s⟩

-- (λx.λy.x) I K returns I with its original empty environment.
#guard runFuel 14 save
    (compile (.call (.call (.lam (.lam (.var 1))) (.lam (.var 0))) (.lam (.lam (.var 0)))))
    nil == some (encode (.mk (.var 0) []), save)

end HarnessLisp.RichLambda
