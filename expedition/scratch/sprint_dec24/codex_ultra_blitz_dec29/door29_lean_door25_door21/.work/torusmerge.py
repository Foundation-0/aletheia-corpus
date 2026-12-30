from pathlib import Path
import re
src=Path('.work/new/Door29')
out=Path('lean_project/Door29/Torus.lean')
body=['import Door29.Coxeter\n','/-! # Door 21. A finite torus proof of exceptional prime support -/']
for name in 'Torus Chain DenData Weyl Eval FiniteTypes FiniteRoots FiniteSquares FiniteProperties Frobenius GroupRing Covariant Scalar Transfer'.split():
    s=re.sub(r'^import \S+\n','',(src/(name+'.lean')).read_text(),flags=re.M)
    body.append('\n/-! ## '+name+' -/\n\n'+'\n'.join(l.rstrip() for l in s.strip().splitlines())+'\n')
out.write_text('\n'.join(body))
