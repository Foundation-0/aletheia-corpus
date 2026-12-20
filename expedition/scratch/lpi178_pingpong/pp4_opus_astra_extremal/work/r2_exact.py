"""Generate complete Pure Init specializations from the shared seed data."""
import json
from pathlib import Path
from itertools import combinations
from collections import Counter
from math import comb
D=Path(__file__).resolve().parent
A=D.parent.joinpath('scratch_r1')

def require(ok,info):
    if not ok:
        raise ValueError(info)

def unpack(s,k):
    xs=[int(ch,16) for ch in s]
    require(len(xs)==len(set(xs))==k and max(xs)<2*k,(s,k))
    return sum(1<<i for i in xs)

def read(k):
    if k==5:
        return {int(n):[unpack(c,k) for c in cols] for n,cols in json.loads((D.joinpath('k5_seeds.json')).read_text())['seeds'].items()}
    seeds={int(n):[unpack(c,k) for c in rec['cols']] for n,rec in json.loads((A.joinpath('k6_sym.json')).read_text()).items() if int(n)<34}
    n=0
    for line in (A.joinpath('k6_small_free.log')).read_text().splitlines():
        if line.startswith('k='):
            n=int(line.split()[1][2:])
        elif line.strip().startswith('cols:') and n not in seeds:
            seeds[n]=[unpack(c.replace('10','a').replace('11','b'),k) for c in line.split()[1:]]
    seeds[17]=json.loads((D.joinpath('r2_6_17.json')).read_text())
    return seeds

def inspect(k,cols):
    v=2*k
    require(all(0<=c<1<<v and c.bit_count()==k for c in cols),(k,cols))
    x=[sum((c>>i&1)<<j for j,c in enumerate(cols)) for i in range(v)]
    mask=(1<<len(cols))-1
    return Counter(u.bit_count() for a,b in combinations(x,2) for u in [a&b,mask^(a|b)])

def check(k,seeds):
    P=4*k-2
    K=k*(k-1)
    N=k*P
    require(set(seeds)==set(range(2*k,2*k+P)),seeds.keys())
    for n,x in sorted(seeds.items()):
        q,s=divmod(n*K,N)
        y=inspect(k,x)
        require(len(x)==n and sum(y.values())==N and sum(i*j for i,j in y.items())==n*K,(n,y))
        for m in range(n+1):
            excess=sum(max(0,i-m)*j for i,j in y.items())
            lb=max(0,n*K-N*m)
            if n%2:
                lb=max(lb,((n+1)*K-N*m)//2+(k&m&1))
            require(lb==excess,(k,n,y,m,lb,excess))
    require(inspect(k,seeds[P])=={k-1:N},'period')
    print('Verified every hinge',k,min(seeds),max(seeds),flush=True)

def generate(k):
    seeds=read(k)
    check(k,seeds)
    v=2*k
    P=4*k-2
    name={5:'Ten',6:'Twelve'}[k]
    K=k*(k-1)
    N=k*P
    lo=' ∨ '.join('n%'+str(P)+' = '+str(4*j+1) for j in range(1,(k-1)//2+1))
    extra=''.join(f'if n%{P} = {4*j+1} then {k*(k-1-j)+(k&j&1)} else ' for j in range(1,k-1))+'0'
    data=',\n    '.join(str(seeds[n]) for n in sorted(seeds))
    t=f'''import EvenRows
namespace EvenRows.{name}
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def base (n : Nat) := {k-1}*n/{P} - (if {lo} then 1 else 0)
def extra (n : Nat) := {extra}
def score (n t : Nat) := value {k} n (base n) (extra n) t

theorem law (n t : Nat) (x : Grid) (hn : x.length = n) :
    score n t ≤ copies {k} t x ∧
    (profile {k} n (base n) (extra n) x → copies {k} t x = score n t) := by
  apply universal _ _ _ _ _ _ _ _ hn
  · rw [show slots {k} = {N} by decide, show massK {k} = {K} by decide]
    unfold base
    split <;> omega
  · rw [show slots {k} = {N} by decide, show massK {k} = {K} by decide]
    unfold extra bump base
    repeat' first | omega | split

def seed (n : Nat) : Grid :=
  let data : List (List Nat) := [
    {data}]
  data[n-{v}]!.map Nat.testBit

theorem starts : ∀ i : Fin {P}, profile {k} (i.val+{v}) (base (i.val+{v})) (extra (i.val+{v}))
    (seed (i.val+{v})) := by decide +kernel

def build (n : Nat) : Grid :=
  if n < {P+v} then seed n else seed {P} ++ build (n-{P})

theorem good (n : Nat) (h : {v} ≤ n) : profile {k} n (base n) (extra n) (build n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [build]
    split
    · have z := starts ⟨n-{v}, by omega⟩
      simpa [Nat.sub_add_cancel h] using z
    · have z := extend (r := {P}) (d := {k-1}) (y := seed {P})
        (ih (n-{P}) (by omega) (by omega)) (by decide) (by decide +kernel) (by decide)
      have a : base ({P}+(n-{P})) = {k-1} + base (n-{P}) := by
        unfold base
        rw [Nat.add_mod_left]
        split <;> omega
      have b : extra ({P}+(n-{P})) = extra (n-{P}) := by unfold extra; rw [Nat.add_mod_left]
      rwa [← a, ← b, Nat.add_sub_of_le (show {P} ≤ n by omega)] at z

/-- The very same colouring attains the minimum at every target size t+2. -/
theorem exact{name} (n t : Nat) (h : {v} ≤ n) :
    (build n).length = n ∧ copies {k} t (build n) = score n t ∧
    ∀ x : Grid, x.length = n → score n t ≤ copies {k} t x := by
  have p := good n h
  have l := p
  simp only [profile, Bool.and_eq_true, beq_iff_eq] at l
  exact ⟨l.1.1.1, (law n t _ l.1.1.1).2 p, fun x hx => (law n t x hx).1⟩

#print axioms exact{name}
end EvenRows.{name}
'''
    (D.joinpath((name+'Exact.lean'))).write_text(t)
    (D.joinpath(f'r2_seeds{k}.json')).write_text(json.dumps(seeds,sort_keys=True)+'\n')
if __name__=='__main__':
    generate(5)
    generate(6)
