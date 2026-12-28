from pathlib import Path
import re
p=Path('deliverable')
a=(p/'colouring.txt').read_text().split()
n=len(a)
src=Path('../local15_ramsey_covering_records/deliverable/Quadrilateral.lean').read_text()
src=src.replace('Quadrilateral','SquareClique').replace('size : Nat := 35',f'size : Nat := {n}').replace('Paint 35',f'Paint {n}').replace('at least 36.',f'at least {n+1}.').replace('36 ≤ n',f'{n+1} ≤ n')
b=iter([hex(sum(1<<(n*i+j) for i,row in enumerate(a) for j,c in enumerate(row) if c==k)) for k in '0123'])
src=re.sub(r'0x[0-9a-f]+',lambda _:next(b),src)
src=src.replace('def Forces','/-- Every symmetric four-colouring of the complete graph has a forbidden copy. -/\ndef Forces')
src=src.replace('#print axioms counterexample','#print axioms avoids\n#print axioms counterexample\n#print axioms restriction')
(p/'SquareClique.lean').write_text(src)
