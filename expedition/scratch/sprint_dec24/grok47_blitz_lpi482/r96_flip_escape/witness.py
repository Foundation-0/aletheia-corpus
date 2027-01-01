from prepare import *
from check import read
from glob import glob
def certify(path):
    H=read(path)
    F=[[set(census.iter_bits(v)) for v in f] for f in H]
    assert all(all(f) for f in F)
    S=[0]*15625;J=[0]*15625
    for h,f in enumerate(F):
        for i,j,k in it.product(*f):S[625*i+25*j+k]+=1
        for t in range(3):
            g=list(f);g[t]=range(25)
            for i,j,k in it.product(*g):J[625*i+25*j+k]|=1<<(1+75*h+25*t+(i,j,k)[t])
    T=[0]*15625
    for i,j,k in it.product(range(5),repeat=3):T[625*(5*i+j)+25*(5*j+k)+5*i+k]=1
    assert all((s&1)==t for s,t in zip(S,T))
    r,x,z=census.gf2_solve_with_cert([j^(s>>1&1) for j,s in zip(J,S)],len(H)*75)
    assert z
    valid,w,b=census.verify_direct_contraction_cert((5,5,5),F,z,True)
    assert valid
    json.dump(list(census.iter_bits(z)),open(path+'.cert.json','w'))
    print(path,len(F),max(S),sum(s>=8 for s in S),r,w,b,flush=True)
for p in sorted(glob('drop*.in')+glob('short95.in')+glob('best*40720.in')+glob('best*39738.in')+glob('best*148413.in')):certify(p)
