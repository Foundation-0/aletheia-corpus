/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.EC.Kronecker

/-!
# Kron tactic
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Kron.Meta
open Lean Meta

inductive Unary
| neg
| pow (n : Nat)

inductive Binary
| add | sub | mul

inductive Leaf
| atom (i : Nat)
| num (n : Nat)

inductive Instr
| base (k : Leaf)
| unary (k : Unary) (x : Nat)
| binary (k : Binary) (x y : Nat)

structure Tape where
  nodes : Array (Expr × Instr)
  lhs : Nat
  rhs : Nat

/-- Evaluate the same expression graph for cost estimation and proof generation. -/
def Tape.eval {m : Type → Type} [Monad m] {α : Type} [Inhabited α] (t : Tape)
    (base : Expr → Leaf → m α) (unary : Expr → Unary → α → m α)
    (binary : Expr → Binary → α → α → m α) : m (α × α) := do
  let mut s := #[]
  for (e, cmd) in t.nodes do
    let v ← match cmd with
      | .base k => base e k
      | .unary k i => unary e k s[i]!
      | .binary k i j => binary e k s[i]! s[j]!
    s := s.push v
  return (s[t.lhs]!, s[t.rhs]!)

/-! Rendering proofs -/

structure RingData where
  u : Level
  R : Expr
  inst : Expr
deriving Inhabited

def RingData.app (R : RingData) (nm : Name) : Expr := mkApp2 (mkConst nm [R.u]) R.R R.inst

structure Entry where
  x : Expr
  a : Expr
  h : Expr
deriving Inhabited

def pass := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

partial def bin (n : Nat) : Expr :=
  if n ≤ 1 then mkConst ``Bin.one
  else mkApp (mkConst (if n % 2 == 0 then ``Bin.twice else ``Bin.plus)) (bin (n / 2))

def render (R : RingData) (atoms : Array Expr) (t : Tape) : Expr :=
  let n := mkRawNatLit atoms.size
  let pushR := mkApp (mkConst ``push [R.u]) R.R
  let xs := atoms.foldr (mkApp2 pushR) (R.app ``fallback)
  let th (nm : Name) := mkApp2 (R.app nm) n xs
  let num (k : Nat) := mkApp (mkConst ``Form.num) (mkRawNatLit k)
  let proof (nm : Name) (x y : Entry) := mkApp6 (th nm) x.x x.a y.x y.a x.h y.h
  let base (e : Expr) : Leaf → Id Entry
    | .atom i =>
      let l := mkRawNatLit i
      pure ⟨e,mkApp (mkConst ``Form.atom) l, mkApp2 (th ``Rep.atom) l pass⟩
    | .num 0 => pure ⟨e, num 0, th ``Rep.zero⟩
    | .num 1 => pure ⟨e, num 1, th ``Rep.one⟩
    | .num v => pure ⟨e, num v, mkApp (th ``Rep.num) (mkRawNatLit v)⟩
  let unary (e : Expr) (k : Unary) (x : Entry) : Id Entry := pure <| match k with
    | .neg => ⟨e, mkApp (mkConst ``Form.neg) x.a, mkApp3 (th ``Rep.neg) x.x x.a x.h⟩
    | .pow 0 => ⟨e,num 1,mkApp (th ``Rep.powZ) x.x⟩
    | .pow v =>
      let b := bin v
      ⟨e, mkApp2 (mkConst ``Form.pow) x.a b, mkApp4 (th ``Rep.pow) x.x x.a b x.h⟩
  let binary (e : Expr) (k : Binary) (x y : Entry) : Id Entry :=
    let (op,pf) := match k with
      | .add => (``Form.add, ``Rep.add)
      | .sub => (``Form.sub, ``Rep.sub)
      | .mul => (``Form.mul, ``Rep.mul)
    pure ⟨e, mkApp2 (mkConst op) x.a y.a, proof pf x y⟩
  let (x,y) := (t.eval base unary binary).run
  mkApp (proof ``Rep.finish x y) pass

/-! Preflight the equality check. Meter total bit traffic heuristically. -/

namespace Sim

structure Value where
  mass : Nat
  val : Int
deriving Inhabited

abbrev M := StateT Nat (Except String)

def score (m : Nat) (i : Int) : M Value := do
  let s ← get
  let bits := m.log2 + 1
  if bits > s || bits > 2^24 then throw "kronecker check would be too large"
  set (s-bits)
  return ⟨m,i⟩

def times (x y : Value) : M Value := score (x.mass * y.mass) (x.val * y.val)

partial def power (x : Value) (n : Nat) : M Value := do
  if n == 0 then return ⟨1,1⟩
  if n == 1 then return x
  let y ← power x (n / 2)
  let z ← times y y
  if n % 2 == 0 then return z
  times z x

def evaluate (t : Tape) (r : Array Nat) : M (Value × Value) :=
  t.eval (fun _ k =>
    let x := match k with | .atom i => r[i]! | .num v => v
    score x x)
    (fun _ k x => match k with
      | .neg => pure ⟨x.mass,-x.val⟩
      | .pow n => power x n)
    (fun _ k x y => match k with
      | .add => score (x.mass+y.mass) (x.val+y.val)
      | .sub => score (x.mass+y.mass) (x.val-y.val)
      | .mul => times x y)

def preflight (n : Nat) (t : Tape) : M Unit := do
  let mut r := Array.replicate n 1
  for i in [:n] do
    let (x, y) ← evaluate t r
    let v := x.mass + y.mass + 1
    discard <| score v 0
    r := r.set! i v
  let (x,y) ← evaluate t r
  unless x.val == y.val do throw "not an identity"

end Sim

inductive Shape
| num (v : Nat)
| unary (k : Unary) (x : Expr)
| binary (k : Binary) (x y : Expr)
| inv (x : Expr)
| div (x y : Expr)
| atom

-- Assumes ordinary homogeneous operations and numerals.
def shape (e : Expr) : MetaM Shape := do
  if e.getAppNumArgs < 2 then return .atom
  let f := e.getAppFn.constName?.getD .anonymous
  let bop (k : Binary) (_ : Unit) := Shape.binary k e.appFn!.appArg! e.appArg!
  match f with
  | ``Neg.neg => return .unary .neg e.appArg!
  | ``HAdd.hAdd | ``Add.add => return bop .add ()
  | ``HSub.hSub | ``Sub.sub => return bop .sub ()
  | ``HMul.hMul | ``Mul.mul => return bop .mul ()
  | ``Inv.inv => return .inv e.appArg!
  | ``HDiv.hDiv | ``Div.div => return .div e.appFn!.appArg! e.appArg!
  | ``HPow.hPow | ``Pow.pow =>
    if !(e.getArg! 1).isConstOf ``Nat then return .atom
    let some n := e.appArg!.consumeMData.nat? <|> e.appArg!.consumeMData.rawNatLit? | return .atom
    if n > 2^20 then throwError "huge exponent"
    return .unary (.pow n) e.appFn!.appArg!
  | ``OfNat.ofNat =>
    let some v := (e.getArg! 1).rawNatLit? | return .atom
    return .num v
  | ``Zero.zero => return .num 0
  | ``One.one => return .num 1
  | _ => return .atom

def trim (e : Expr) := e.headBeta.consumeMData

structure Gather where
  nodes : Array (Expr × Instr) := #[]
  seen : Std.HashMap Expr Nat := {}
  atoms : Array Expr := #[]

abbrev M := StateT Gather MetaM

def mark (e : Expr) (i : Instr) : M Nat := do
  let a := (← get).nodes.size
  modify fun s => { s with nodes := s.nodes.push (e,i), seen := s.seen.insert e a }
  return a

partial def parse (e : Expr) : M Nat := do
  let e := trim e
  if let some i := (← get).seen[e]? then return i
  match ← shape e with
  | .num v => mark e (.base (.num v))
  | .unary k x => mark e (.unary k (← parse x))
  | .binary k x y => mark e (.binary k (← parse x) (← parse y))
  | _ =>
    let i := (← get).atoms.size
    if i ≥ 20 then throwError "too many atoms"
    modify fun s => {s with atoms := s.atoms.push e}
    mark e (.base (.atom i))

def ringData (R : Expr) : MetaM RingData := do
  let u ← getDecLevel R
  return ⟨u,R, ← synthInstance (mkApp (mkConst ``CommRing [u]) R)⟩

def run (R l r : Expr) : MetaM Expr := do
  let ((x,y),s) ← (do pure (← parse l, ← parse r) : M (Nat × Nat)).run {}
  let t : Tape := ⟨s.nodes,x,y⟩
  if let .error msg := Sim.preflight s.atoms.size t (128 * 1024 * 1024) then
    throwError "{msg}; atoms {s.atoms}"
  return render (← ringData R) s.atoms t

-- Canonicalize atoms within a collection of inputs before parsing.
structure Stamp where
  table : Std.HashMap Expr Expr := {}
  atoms : Array Expr := #[]

abbrev Mark := StateT Stamp MetaM

def stampAtom (e : Expr) : Mark Expr := do
  for x in (← get).atoms do
    if ← withTransparency .instances <| withNewMCtxDepth <| isDefEq x e then return x
  if (← get).atoms.size ≥ 256 then throwError "too many atoms"
  modify fun s => {s with atoms := s.atoms.push e}
  return e

partial def stamp (field : Bool) (e : Expr) : Mark Expr := do
  let e := trim e
  if let some x := (← get).table[e]? then return x
  let x ← match ← shape e with
  | .num _ => pure e
  | .unary .neg a => pure <| mkApp e.appFn! (← stamp field a)
  | .unary (.pow _) a => pure <| mkApp2 e.appFn!.appFn! (← stamp field a) e.appArg!
  | .binary _ a b => pure <| mkApp2 e.appFn!.appFn! (← stamp field a) (← stamp field b)
  | .inv a =>
    if field then pure <| mkApp e.appFn! (← stamp field a)
    else stampAtom e
  | .div a b =>
    if field then pure <| mkApp2 e.appFn!.appFn! (← stamp field a) (← stamp field b)
    else stampAtom e
  | .atom => stampAtom e
  modify fun s => {s with table := s.table.insert e x}
  return x

open Elab.Tactic

def parseArgs (ts : Array (TSyntax `term)) : TacticM (Array Expr) :=
  ts.mapM fun t => do
    let p ← elabTermEnsuringType t none
    instantiateMVars p

/-- Close a polynomial identity (syntactic operations, some defeq on atoms). Intended for few variables,
where an adaptive Kronecker substitution is fast. Assumes standard homogenous
commutative-ring operations and numerals defeq to the usual ones from CommRing.
Unsupported semantically or syntactically unusual instances/operators may produce
kernel errors.
Use `kron_ideal` for additional algebraic relations. -/
elab "kron_eq" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (R,l,r) := (trim t).eq? | throwError "expected equation"
  let proof ← (do run R (← stamp false l) (← stamp false r) : Mark Expr).run' {}
  g.assign (← mkAuxTheorem t proof)
  replaceMainGoal []
