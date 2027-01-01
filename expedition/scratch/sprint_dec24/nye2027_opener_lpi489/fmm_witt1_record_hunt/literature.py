"""Read the Lille tensors as data only. No Maple code is run."""
import re,bz2,json,hashlib
from fractions import Fraction
from pathlib import Path
from itertools import product

def verify(dims,terms,mod=0):
    m,n,p=dims
    sizes=m*n,n*p,m*p
    data=[0]*(m*n*p)**2
    for t in terms:
        assert tuple(map(len,t))==sizes and all(map(any,t))
        entries=[[(i,x) for i,x in enumerate(v) if x] for v in t]
        for (a,x),(b,y),(c,z) in product(*entries):
            data[(a*n*p+b)*m*p+c]+=x*y*z
    for i,j,k in product(range(m),range(n),range(p)):
        data[((i*n+j)*n*p+j*p+k)*m*p+i*p+k]-=1
    assert all((x%mod if mod else x)==0 for x in data)
    return len(data)

def convert(path):
    dims=m,n,p=list(map(int,path.stem.split('x')))
    raw=bz2.decompress(path.read_bytes()).decode()
    terms=[]
    for t in raw.split("Triad([")[1:]:
        vs=[]
        for rows,cols,body in re.findall(r'Matrix\((\d+), (\d+), (\[.*?\])\)',t):
            flat=[Fraction(x) for x in body.replace('[','').replace(']','').split(',')]
            assert len(flat)==int(rows)*int(cols)
            vs.append([int(x) if x.denominator==1 else x for x in flat])
        assert len(vs)==3
        vs[2]=[vs[2][k*m+i] for i in range(m) for k in range(p)]
        terms.append(vs)
    cells=verify(dims,terms)
    vals=[x for t in terms for v in t for x in v]
    den=max(x.denominator for x in vals)
    field='Z' if den==1 else 'Q'
    cert=dict(origin='published reference',url='https://fmm.univ-lille.fr/'+path.stem+'_tensor.mpl.bz2',archive_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),shape=dims,rank=len(terms),field=field,integer_or_fraction_terms_row_major_ABC=terms,errors=0,cells=cells)
    path.with_suffix('.json').write_text(json.dumps(cert,default=str,separators=(',',':'))+'\n')
    print(path,len(terms),field,'errors',0,'/',cells,'max denominator',den)
    if den==1:
        h=[[sum((x%2)<<i for i,x in enumerate(v)) for v in t] for t in terms]
        assert all(map(all,h))
        path.with_suffix('.in').write_text(f'{len(h)} {m*n} {n*p} {m*p}\n'+''.join('%d %d %d\n'%tuple(t) for t in h))
if __name__=='__main__':
    for path in sorted(Path('literature').glob('*.bz2')):convert(path)
