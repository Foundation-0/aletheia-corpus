#!/usr/bin/env python3
"""Exact integer sparse Brent identity and corpus metrics. No network access."""
import argparse
import ast
import copy
import json
import math
import os
import tempfile
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

HERE=Path(__file__).resolve().parent
os.environ["TMPDIR"] = str(HERE)
tempfile.tempdir = str(HERE)
ROOT=HERE.parent/'w15b_portals'/'matmul-explicit-schemes'

def verify(d):
    m,n,p=d['n']; rank=d['m']
    if any(type(x) is not int or x<=0 for x in (m,n,p,rank)):
        raise RuntimeError('invalid dimensions')
    fs=[]; ds=[]; all_den=[]; maxabs=Fraction(0); nnz=0
    for name,size in [('u_sparse',m*n),('v_sparse',n*p),('w_sparse',m*p)]:
        raw=d[name]
        if set(raw)!={str(i) for i in range(rank)}: raise RuntimeError('invalid rank keys')
        terms=[]; denom=1
        for r in range(rank):
            item=raw[str(r)]; indices=item['i']; coeffs=item['c']
            if len(indices)!=len(coeffs) or len(set(indices))!=len(indices): raise RuntimeError('invalid sparse vector')
            term=[]
            for i,c in zip(indices,coeffs):
                if type(i) is not int or not 0<=i<size or type(c) not in (int,str): raise RuntimeError('invalid coefficient')
                f=Fraction(c)
                if not f: raise RuntimeError('zero sparse coefficient')
                denom=math.lcm(denom,f.denominator); all_den.append(f.denominator); maxabs=max(maxabs,abs(f)); term.append((i,f))
            nnz+=len(term); terms.append(term)
        fs.append(terms); ds.append(denom)
    ints=[[[ (i,c.numerator*(D//c.denominator)) for i,c in t] for t in ts] for ts,D in zip(fs,ds)]
    u,v,w=ints; den=math.prod(ds)
    growth=Fraction(sum(math.prod(sum(abs(c) for _,c in ts[r]) for ts in ints) for r in range(rank)),den)
    byout=[[] for _ in range(m*p)]
    for r,t in enumerate(w):
        for z,c in t: byout[z].append((r,c))
    additions=sum(max(0,len(t)-1) for ts in (u,v) for t in ts)+sum(max(0,len(t)-1) for t in byout)
    for z,terms in enumerate(byout):
        sums=defaultdict(int)
        for r,wc in terms:
            for x,uc in u[r]:
                for y,vc in v[r]: sums[x,y]+=uc*vc*wc
        a,b=z%m,z//m
        for j in range(n): sums[a*n+j,j*p+b]-=den
        if any(sums.values()): return None
    product=m*n*p; school_add=m*p*(n-1)
    cls='pure_int' if ds==[1,1,1] else ('pure_dyadic' if all(q&(q-1)==0 for q in all_den) else 'non_dyadic')
    return dict(shape=[m,n,p],rank=rank,schoolbook_products=product,product_reduction=1-rank/product,omega_eff=3*math.log(rank)/math.log(product) if product>1 else None,rationality=cls,denominators=ds,max_abs_coeff=str(maxabs),max_denom=max(all_den),G=str(growth),G_per_mnp=str(growth/product),additions=additions,schoolbook_additions=school_add,addition_ratio=str(Fraction(additions,school_add)) if school_add else None,nnz=nnz)

def one(path):
    d=json.loads(path.read_text()); result=verify(d)
    if result is None: raise RuntimeError('Brent identity failed: '+str(path))
    result['file']=str(path.relative_to(ROOT))
    return result

def reference(d):
    # Independent rational implementation: no scaled integers or verifier helpers.
    rows,inner,cols=d['n']
    rank=d['m']
    for out in range(rows*cols):
        tensor={}
        for t in range(rank):
            wt=d['w_sparse'][str(t)]
            if out not in wt['i']:
                continue
            coeff=Fraction(wt['c'][wt['i'].index(out)])
            left=d['u_sparse'][str(t)]; right=d['v_sparse'][str(t)]
            for i,a in zip(left['i'],left['c']):
                for j,b in zip(right['i'],right['c']):
                    key=(i,j)
                    tensor[key]=tensor.get(key,Fraction(0))+Fraction(a)*Fraction(b)*coeff
        row=out%rows; col=out//rows
        for k in range(inner):
            key=(row*inner+k,k*cols+col)
            tensor[key]=tensor.get(key,Fraction(0))-1
        if any(tensor.values()):
            return False
    return True

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--workers',type=int,default=4); ap.add_argument('--limit',type=int,default=0); ap.add_argument('--output',type=Path); args=ap.parse_args()
    if any(isinstance(x,ast.Assert) for x in ast.walk(ast.parse(Path(__file__).read_text()))): raise RuntimeError('bare assert')
    paths=sorted(ROOT.glob('r*/*.json'),key=lambda x:(x.stat().st_size,str(x)))
    if len(paths)!=1245: raise RuntimeError('expected 1245 schemes')
    if args.limit: paths=paths[:args.limit]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        results=[]
        for i,r in enumerate(pool.map(one,paths,chunksize=1),1):
            results.append(r)
            if i%10==0: print('verified',i,'/',len(paths),flush=True)
    # Distinct top 25 selected by nondominated sorting proxies across four criteria.
    viable=[r for r in results if r['rationality']!='non_dyadic' and Fraction(r['max_abs_coeff'])<=4]
    rankings=[sorted(results,key=lambda r:r['omega_eff']),sorted(viable,key=lambda r:-r['product_reduction']),sorted(viable,key=lambda r:Fraction(r['G_per_mnp'])),sorted(viable,key=lambda r:Fraction(r['addition_ratio']) if r['addition_ratio'] else Fraction(10**20))]
    chosen=[]
    for idx in range(max(map(len,rankings))):
        for ranking in rankings:
            if idx<len(ranking) and ranking[idx]['file'] not in chosen: chosen.append(ranking[idx]['file'])
            if len(chosen)>=25: break
        if len(chosen)>=25: break
    for name in chosen:
        if not reference(json.loads((ROOT/name).read_text())): raise RuntimeError('independent reference rejected '+name)
    controls=[]
    for path in paths[:60]:
        d=json.loads(path.read_text()); bad=copy.deepcopy(d)
        item=bad['w_sparse']['0']['c']; old=Fraction(item[0]); item[0]=str(old+1 if old!=-1 else old+2)
        if verify(bad) is not None or reference(bad): raise RuntimeError('corruption accepted '+str(path))
        controls.append(str(path.relative_to(ROOT)))
    # Three-objective nondominance: maximize savings, minimize normalized growth and additions.
    frontier=[]
    def dominates(a,b):
        av=(a['product_reduction'],-Fraction(a['G_per_mnp']),-Fraction(a['addition_ratio']) if a['addition_ratio'] else Fraction(-10**20))
        bv=(b['product_reduction'],-Fraction(b['G_per_mnp']),-Fraction(b['addition_ratio']) if b['addition_ratio'] else Fraction(-10**20))
        return all(x>=y for x,y in zip(av,bv)) and any(x>y for x,y in zip(av,bv))
    for r in viable:
        if not any(dominates(s,r) for s in viable): frontier.append(r['file'])
    output={'complete':len(paths)==1245,'counts':{'pass':len(results),'fail':0,'skip':0},'reference_selected':chosen,'corrupted_rejected_by_both':controls,'frontier':frontier,'schemes':results}
    target=args.output or HERE/('all_1245_exact.json' if len(paths)==1245 else 'sample_exact.json')
    target.write_text(json.dumps(output,sort_keys=True,indent=2)+'\n')
    print('wrote',target,flush=True)
if __name__=='__main__': main()
