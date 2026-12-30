"""Construct the parabolic coset lists and their reflection transitions."""
from pathlib import Path
import sys, ast
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'lean_project'
text=(p/'Door29/Coxeter.lean').read_text()
def prod(A,B):
    AT=tuple(zip(*A))
    return tuple(tuple(sum(x*y for x,y in zip(r,v)) for r in AT) for v in B)
def step(n,k):
    A=ast.literal_eval(text.split('def cartanE'+str(n)+' : Rows := ')[1].split(']\n')[0]+']')
    I=tuple(tuple(int(i==j) for i in range(n)) for j in range(n))
    S=[tuple(tuple(int(i==j)-(i==b)*A[b][j] for i in range(n)) for j in range(n)) for b in range(k)]
    M=[I]; ids={I:0}; t=[]; u=[]
    for j,w in enumerate(M):
        fixed={prod(w,s):b for b,s in enumerate(S[:-1])}
        for i,s in enumerate(S):
            v=prod(s,w)
            if v in fixed:
                t.append(j); u.append(fixed[v])
            else:
                if v not in ids:
                    ids[v]=len(M); M.append(v)
                t.append(ids[v]); u.append(0)
        assert len(M)<=240
    return M,t,u
def encode(xs,B):
    assert all(0<=v<B for v in xs)
    return sum(a*B**i for i,a in enumerate(xs))
def lookup(xs,idx,lo=0):
    if len(xs)==1:return str(xs[0])
    mid=len(xs)//2
    return f'(if {idx} < {lo+mid} then {lookup(xs[:mid],idx,lo)} else {lookup(xs[mid:],idx,lo+mid)})'
out=['''import Door29.Torus

/-! # Finite certificates for nested parabolic subgroups
Columns of a representative are encoded in radix 16, with offset 8.
Each edge stores the new representative and, for a loop, a generator
of the preceding subgroup. The closed matrix identities, descent to the
identity and all edge involutions are verified by kernel reduction.
-/
namespace Door21.Torus.Chain
open Frame
open Roots (cartanE6 cartanE7 cartanE8)
set_option maxHeartbeats 500000000
set_option maxRecDepth 8192

/-- Iterate finite tests without building a new dependent predicate at each step. -/
def checkAll (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => p k && checkAll p k

theorem checkAll_iff (p : Nat → Bool) (m : Nat) :
    checkAll p m = true ↔ ∀ j < m, p j = true := by
  induction m with
  | zero => simp [checkAll]
  | succ m ih =>
    rw [checkAll,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,b⟩ j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
      · exact b _ h
      · rw [h,a]
    · exact fun h => ⟨h m (by omega),fun j hj => h j (by omega)⟩

local instance (priority := high) fastFin {m : Nat} [NeZero m] (P : Fin m → Prop)
    [DecidablePred P] : Decidable (∀ i, P i) :=
  decidable_of_iff (checkAll (fun k => decide (P (Fin.ofNat m k))) m = true) (by
    rw [checkAll_iff]
    constructor
    · intro h i
      have he : Fin.ofNat m i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      have hh := of_decide_eq_true (h _ i.isLt)
      rwa [he] at hh
    · exact fun h k _ => decide_eq_true (h _))


''']
for n in [6,7,8]:
    size=1
    for k in range(1,n+1):
        M,t,u=step(n,k)
        m=len(M); size*=m
        key=f'{n}_{k}'
        mat=lookup([encode([8+v for c in w for v in c],16) for w in M],'j.val')
        es=lookup([encode([t[i]+256*u[i] for i in range(j*k,(j+1)*k)],2048) for j in range(m)],'j.val')
        print(n,k,m,size,flush=True)
        out.append(f'''
def mat{key} (j : Fin {m}) : Mat {n} :=
  let w : Nat := {mat}
  fun d e => ((w / 16^({n}*d.val + e.val) % 16 : Nat) : Int) - 8
def edge{key} (i : Fin {n}) (j : Fin {m}) : Nat :=
  let w : Nat := {es}
  w / 2048^i.val % 2048

theorem step{key} : ChainStep (rows {n} cartanE{n}) {k-1} mat{key}
    (fun i j => Fin.ofNat {m} (edge{key} i j % 256))
    (fun i j => Fin.ofNat {n} (edge{key} i j / 256)) := by
  decide +kernel
''')
    expr='start _ _'
    for j in range(1,n+1):expr=f'advance step{n}_{j} ({expr})'
    out.append(f'''theorem spread{n} (rho : V {n}) :
    Spread (refl (rows {n} cartanE{n})) rho {n} {size} :=
  {expr}
''')
out.append('end Door21.Torus.Chain\n')
s='\n'.join(out)
target=p/'Door29/Parabolic.lean'
if '--write' in sys.argv:target.write_text(s)
else:
    assert target.read_text()==s
    print('Door29.Parabolic matrices and transition tables identical')
