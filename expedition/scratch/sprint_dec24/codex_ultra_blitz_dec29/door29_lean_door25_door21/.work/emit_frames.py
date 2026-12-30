#!/usr/bin/env python3
"""Express the three E frames in the simple-coroot bases of Door 21."""
from pathlib import Path
from hashlib import sha256
import sys,importlib.util,itertools
sys.dont_write_bytecode=True
p=Path(sys.argv[1])/'verify_door21_killing_cartan_collapse.py'
assert sha256(p.read_bytes()).hexdigest()=='77eb25ddab59f34eee07036c179cc8f8adb4b2b29e860014a25813e69bb0f779'
s=importlib.util.spec_from_file_location('checker',p)
v=importlib.util.module_from_spec(s)
s.loader.exec_module(v)
def rows(R):return '[\n    '+',\n    '.join(str(list(x)) for x in R)+']'
text=['import Door29.Lattice','','namespace Door21.Roots','']
for n in (6,7,8):
    R=v.roots(n)
    U=set(R);A=v.cartan('E',n)
    S=[x for x in R if not any(tuple(a-b for a,b in zip(x,y)) in U for y in R)]
    B=[[v.dot(x,y)//4 for y in S] for x in S]
    idx=next(s for s in itertools.permutations(range(n)) if all(B[s[i]][s[j]]==A[i][j] for i in range(n) for j in range(n)))
    S=[S[i] for i in idx]
    Y=v.axes(n)
    F=[tuple(v.dot(x,y)//4 for y in S) for x in Y]
    C=[tuple(v.exact(v.det(A[:i]+(a,)+A[i+1:]),v.det(A)) for i in range(n)) for a in F]
    text.append(f'''def simplesE{n} : Rows := {rows(S)}
def axesE{n} : Rows := {rows(Y)}
def pairingsE{n} : Rows := {rows(F)}
def preimageE{n} : Rows := {rows(C)}

theorem embeddingE{n} :
    Represents {n} cartanE{n} simplesE{n} axesE{n} pairingsE{n} preimageE{n} := by
  decide +kernel
''')
text.insert(3,'''open Frame

/-- Doubled Euclidean vectors, hence the factor four in the Gram matrix.
C gives the rows of the evaluating frame in simple-coroot coordinates. -/
abbrev Represents (n : Nat) (A S Y F C : Rows) : Prop :=
  (∀ M ∈ [A,S,Y,F,C], M.length = n) ∧
  (∀ M ∈ [A,F,C], ∀ v ∈ M, v.length = n) ∧
  (∀ M ∈ [S,Y], ∀ v ∈ M, v.length = 8) ∧
  (∀ i : Fin n, ∀ j : Fin 8,
    combine (fun k : Fin n => fun l : Fin 8 => (S[k.val]?.getD [])[l.val]?.getD 0)
      (rows n C i) j = (Y[i.val]?.getD [])[j.val]?.getD 0) ∧
  (∀ i j : Fin n,
    (List.zipWith Int.mul (S[i.val]?.getD []) (S[j.val]?.getD [])).sum =
      4 * rows n A i j ∧
    (List.zipWith Int.mul (Y[i.val]?.getD []) (S[j.val]?.getD [])).sum =
      4 * rows n F i j ∧
    combine (rows n A) (rows n C i) j = rows n F i j)
''')
text.append('end Door21.Roots\n')
from generated import section
section('Door29','Embeddings','\n'.join(text))
