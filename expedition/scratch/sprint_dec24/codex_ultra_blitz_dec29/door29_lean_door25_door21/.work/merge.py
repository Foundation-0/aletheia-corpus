from pathlib import Path
import re,sys
src=Path('lean_project/Door29')
dst=Path('.work/stage')
done=set()
def doc(names,mod,imports,desc):
    body=[''.join(f'import {i}\n' for i in imports),f'/-! # {desc} -/']
    for m in names.split():
        if not (src/(m+'.lean')).exists():raise ValueError(m)
        s=(src/(m+'.lean')).read_text()
        for imp in re.findall(r'^import (\S+)',s,re.M):
            assert imp=='Init' or imp.split('.')[-1] in done,(m,imp)
        s=re.sub(r'^import \S+\n','',s,flags=re.M).strip()
        if m in ('E6','E7','E8','Support'):
            s=re.sub(r'^def ', 'noncomputable def ',s,flags=re.M)
        body+=['\n/-! ## '+m+' -/\n\n'+s+'\n\n/- End '+m+' -/']
        done.add(m)
    t='\n'.join(body)+'\n'
    target=dst/(mod.replace('.','/')+'.lean')
    if not target.exists() or target.read_text()!=t:target.write_text(t)
doc('Arithmetic Coxeter Alternant RootCheck Heights Packing Small Frame Lattice','Door29.Coxeter',['Init'],'Door 21. Coxeter numbers, root lists and integer lattices')
doc('Targets Columns Tensors Bilinear Polarization','Door29.Products',['Init'],'Door 25. Multiplication tables and five exact decompositions')
doc('Matrix Dimension Rank Square Clifford Trace Pivots Gram Ortho Flatten Skew Triple Slices Normals Extract Deletion','Door29.Linear',['Init'],'Door 25. Linear algebra for substitution and exterior flattenings')
if len(sys.argv)==2 and sys.argv[1]=="1":sys.exit()
doc('Pencil GramCoefficients CompactRank OrderedRank FieldBounds Dual SplitCoeffs SplitL SplitRank ZornPullback','Door29.Rank',['Door29.Linear','Door29.Products'],'Door 25. Split and compact rank bounds')
if len(sys.argv)>2:sys.exit()
doc('ZornRank Lower Embeddings Orbit E6 E7 E8 Support Bridge','Door29',['Door29.Rank','Door29.Coxeter'],'Door 29. Tensor rank intervals and the all-rank Coxeter cutoff')
assert done=={p.stem for p in src.glob('*.lean')},set(p.stem for p in src.glob('*.lean'))-done
