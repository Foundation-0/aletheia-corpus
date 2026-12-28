from genlean import *
import itertools
def write(path):
 n,m,D,R,A=mk(path)
 print(f'\nnamespace N{n}\n\ndef graph : Nat := {lit(pack(D,264))}')
 print('private def routes : List Nat := [\n  '+',\n  '.join(map(lit,R[::-1]))+']')
 vs=next([i,j,k,l,r] for i in range(n) for j in A[i] for k in A[j] if k!=i for l in A[k] if l!=j for r in A[l] if r!=k and r in A[i] and len({i,j,k,l,r})==5)
 print(f'\nprivate theorem checked : check graph {n} routes {n} = true := by decide +kernel')
 print(f'\nprivate theorem cycle : HasFive graph {n} := by')
 print('  exact ⟨'+', '.join(map(str,vs))+',')
 for _ in range(3):print('    '+ 'by decide, '*4 + 'by decide,')
 es=['⟨'+str(A[i].index(j))+', by decide +kernel, by decide +kernel⟩' for i,j in zip(vs,vs[1:]+vs[:1])]
 print('    '+',\n    '.join(es)+'⟩')
 print(f'\ntheorem bound : Witness graph {n} {m} :=\n  certify checked (by decide +kernel) cycle\n\n#print axioms bound\n\nend N{n}')
print(open('base').read()+open('more').read())
for path in sys.argv[1:]:write(path)
