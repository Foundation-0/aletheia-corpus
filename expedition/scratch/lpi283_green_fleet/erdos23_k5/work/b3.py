from b2 import *
fi=float(sys.argv[4])
with threadpool_limits(4):
    l=Lift(n,nc,forb(k,nc),lb=1);F=freecols(l,1/fi)
    # cuts: seed
    r=run(l,1/fi,verb=False,free=F,rounds=1)
    lin=np.array([l.cutcol(b,kk,2,1/fi) for b,kk in r['cuts']]).T
    r=solve(lin,l.M,[i[3] for i in l.info],l.H,free=F,verb=True)
    print('t',r['t'],'lam',np.sort(r['lam'])[-8:],'gmax',abs(r['g']).max(),'Qmax',[abs(q).max() for q in r['Q']])
    # check against the true cycle distribution
    c=2*k+1;col=lambda d:2 if d==0 else (d if d<nc else 0)
    cnt=l.cycle_ids(c,col);ps=cnt/cnt.sum();print('support',(cnt>0).sum(),'free cols on p* at 1/c^2:',abs(freecols(l,1/c**2).T@ps).max())
    for b in l.types: 
        o,i=separate(l,b,ps,2,64);print(b,'type',l.typ(b)[0].tolist(),l.typ(b)[1].tolist(),'best cut excess on cycle*c^2',(o[0][0]*c*c-i),'mass',i)
