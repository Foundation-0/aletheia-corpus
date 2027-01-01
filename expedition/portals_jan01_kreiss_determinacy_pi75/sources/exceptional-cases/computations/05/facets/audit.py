"""Audit coverage and terminal positive certificates in a clean proof directory."""
from pathlib import Path
import sys
import numpy as np
import cover
cover.validate()
part='--partial' in sys.argv
prefixes='4-0 4-1 4-2 4small 5-0 5-1 5small 3-0 3-1 3med 3-b1 3-b100 1-easy 2-easy 6-easy 7-easy 7-b2 6-b2 2-b2 7-b3 1-b2 7-c1 1-c1'.split()
counts=[0]*8
todo={}
for ln in open('A7r'):
    if ln[0]=='A':piv=0
    if ln[0]=='R':piv+=1
    if ln[0]=='F':
        n=int(ln[2])+1
        counts[n]+=1
        t=counts[n]
        todo[n,t]=[piv,set(range(1,8))-{n if n in [1,7] and t==1 else 0}]
totals=np.zeros((8,9),dtype=np.int64)
cert=[];left=[];pending=[]
for ix,(k,argv) in enumerate(cover.runs()):
    name=cover.filecode(k,argv)
    meta=Path('queue')/(name+'.log')
    if ix<len(prefixes) and not meta.is_file():meta=Path('runs')/(prefixes[ix]+'.log')
    path=name+'.npy'
    verified=Path(path+'.verified')
    if not meta.is_file() or not Path(path).is_file() or (not verified.is_file() and Path(path).stat().st_size>128):
        pending.append(name)
        continue
    current=meta.read_text().splitlines()
    words=current[-1].split()
    n,m,rem,pl,pu,first,last=map(int,argv[:7])
    assert words[0]=='done' and int(words[-6])==counts[n],(name,words)
    nc,ng,raw,size=map(int,words[-5:-1])
    facets=0
    for ln in current:
        if not ln.startswith('begin '):continue
        f,pp,num=map(int,ln.split()[1:4])
        assert first<=f<last and (f-1)%m==rem and pl<=pp<=pu
        if k>=2:
            a,b=map(int,argv[7:9])
            assert a<=num<b
        cp,jobs=todo[n,f];assert cp==pp
        J=set(map(int,argv[10])) if len(argv)>10 else set(range(1,8))
        if f==1 and n in [1,7]:J.discard(n)
        assert J<=jobs,(name,n,f,jobs)
        jobs.difference_update(J)
        facets+=1
    z=np.load(path,mmap_mode='r') if size else np.load(path)
    assert z.shape==(size,21) and z.dtype==np.uint16
    keep=boundary=split=end=largest=0
    if size:
        ps=Path(path+'.pr').stat().st_size
        assert ps%42==0
        keep=ps//42
        assert 0<=keep<=size
        s=Path(path+'.lg').read_text().splitlines()[-1].split()
        assert s[0]=='final' and int(s[2])==keep,(path,s)
        boundary,split,end=map(int,s[4:9:2])
        assert boundary+split+end==keep
        v=verified.read_text().splitlines()[-1].split()
        assert v[0]=='triples' and int(v[1])==end,(name,v)
        largest=int(v[-1])
        arr=np.fromfile(path+'.ss',dtype=np.uint16).reshape(-1,21)
        assert len(arr)==end
        if end:left.append(arr)
    row=[facets,nc,ng,raw,size,keep,boundary,split,end]
    totals[n]+=row
    cert.append((name,row+[largest]))
print('verified jobs',len(cert),'remaining',len(pending))
for n in range(1,8):
    missing=sum(bool(j) for (a,_),(_,j) in todo.items() if a==n)
    print(n,*totals[n], 'missing',missing)
if not part:
    assert not pending
    assert all(not j for _,j in todo.values())
    print('total',*totals.sum(0))
    with open('counts.tsv','w') as f:
        print('job','rows','cones','generated','selected','unique','passed','boundary','split','left','maximum',sep='\t',file=f)
        for name,r in cert:print(name,*r,sep='\t',file=f)
    np.savetxt('final.rows',np.vstack(left),fmt='%d')
