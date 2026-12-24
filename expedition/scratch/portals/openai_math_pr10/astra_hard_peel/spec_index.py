"""Line anchors for challenge definitions and same-spelling declarations in implementation modules."""
from pathlib import Path
import gzip,json,re,sys
from collections import defaultdict
root=Path(sys.argv[1])
tree='https://github.com/openai/math/blob/'+json.load(open('scan.json'))['pr']+'/'
table=defaultdict(list)
for ln in gzip.open('lean_index.tsv.gz','rt'):
    p,n,k,x=ln.strip().split('\t')
    if p.startswith('lean/OAI/'):
        table[x.split('.')[-1]].append((p,n,k))
with open('DEFINITION_MAP.md','w') as out:
    print('# Formal specification index\n\nThe linked ranges include the bodies of the declarations. Same-name locations are navigation aids only. Namespace resolution, definitional equality and equivalence of models require separate checks.\n',file=out)
    for name in ['BSD','ShaAV','ShaFiniteness','FunctionFieldBSD','TateDivisorsSurface']:
        p='lean/ComparatorChallenges/'+name+'.lean'
        lines=(root/p).read_text().splitlines()
        print('## '+name+'\n\n[Full module]('+tree+p+')\n\n| Challenge declaration | Same name in related code |\n|---|---|',file=out)
        ds=[]
        for i,l in enumerate(lines,1):
            m=re.match(r'^(?:(?:noncomputable|public|private|protected) )*(def|abbrev|class|structure|theorem|lemma) ([^ (:{\[]+)',l)
            if m: ds.append((i,m[1],m[2]))
        for j,(i,k,x) in enumerate(ds):
            end=ds[j+1][0]-1 if j+1<len(ds) else len(lines)
            opts=[(z,n) for z,n,t in table[x.split('.')[-1]] if t==k and any(v in z for v in ({'FunctionFieldBSD':['/ArithmeticGeometry/FunctionField/'],'TateDivisorsSurface':['/ArithmeticGeometry/FunctionField/'],'ShaAV':['/ShaAV/Statement/','/ShaAV/Comparator','/ShaCohomology.lean'],'ShaFiniteness':['/ShaFiniteness/Comparator','/ShaCohomology.lean'],'BSD':['/BSD/WeakBSD']})[name])]
            print('| [`'+k+' '+x+'` L'+str(i)+']('+tree+p+'#L'+str(i)+'-L'+str(end)+') | '+' · '.join('['+z.split('/')[-1]+' L'+n+']('+tree+z+'#L'+n+')' for z,n in opts[:3])+' |',file=out)
        print('',file=out)
