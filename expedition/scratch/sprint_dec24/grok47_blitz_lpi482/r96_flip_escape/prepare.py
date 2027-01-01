import sys,json,itertools as it,collections
sys.path.insert(0,'../../unseen_path_ring_lpi481')
import telescope_round4_alphatensor_census as census
def data(n):
    return next(x for x in census.load_all_alphatensor_f2(census.NPZ_PATH) if x[0]==(n,n,5))
def masks(F):return [[sum(1<<i for i in v) for v in f] for f in F]
def generate(n):
    dims,r,F=data(n)
    d=[n*n,n*5,n*5]
    H=masks(F)
    open(f'{r}.in','w').write(f'{r} {d[0]} {d[1]} {d[2]}\n'+''.join('%d %d %d\n'%tuple(h) for h in H))
    S=[0]*(d[0]*d[1]*d[2])
    def idx(a,b,c):return (a*d[1]+b)*d[2]+c
    J=[0]*len(S)
    for h,f in enumerate(F):
        for p in it.product(*f):S[idx(*p)]+=1
        for t in range(3):
            g=list(f);g[t]=range(d[t])
            for p in it.product(*g):J[idx(*p)]^=1<<(1+h*sum(d)+sum(d[:t])+p[t])
    T=[0]*len(S)
    for i,j,k in it.product(range(n),range(n),range(5)):T[idx(i*n+j,j*5+k,i*5+k)]=1
    assert all((s&1)==t for s,t in zip(S,T))
    print(r,'F2 OK',collections.Counter(S),[sum(x[t]==y[t] for x,y in it.combinations(H,2)) for t in range(3)],flush=True)
    rank,x,z=census.gf2_solve_with_cert([j^(s>>1&1) for j,s in zip(J,S)],r*sum(d))
    print(r,rank,census.verify_direct_contraction_cert(dims,F,z,True),flush=True)
    json.dump(list(census.iter_bits(z)),open(f'{r}.cert.json','w'))
if __name__=='__main__':
    generate(5);generate(4)
