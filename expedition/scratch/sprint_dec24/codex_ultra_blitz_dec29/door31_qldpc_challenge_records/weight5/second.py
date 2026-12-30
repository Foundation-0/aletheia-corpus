from promotions import *
import sys
src=sys.argv[1]
a={'n':76,'k':13,'checks':json.loads(Path(f'promote-76-13-5-{src}.json').read_text()),'distance':{'d':5}}
for side in ['X','Z']:
 for i in range(76):
    x,z=initial(a,side,i)
    k=75-len(basis(x))-len(basis(z))
    if k>14:continue
    for g in [13,12]:
        out=choose(x,z,75,5,k-g)
        if out:
            xx,zz=out
            print('SUCCESS',src,side,i,k,g,xx,zz,flush=True)
            x.extend([j for j in range(75) if w>>j&1] for w in xx)
            z.extend([j for j in range(75) if w>>j&1] for w in zz)
            doc={'X':x,'Z':z} if side=='X' else {'X':z,'Z':x}
            Path(f'second-{src}-{side}{i}-{g}.json').write_text(json.dumps(doc))
            if g==13:quit()
            break
