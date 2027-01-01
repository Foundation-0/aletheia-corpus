"""Arithmetic and pivot cross-check for secant cone generation."""
exec(open('sector1.py').read().split("n=int(sys.argv[1])")[0])
assert [len(W[i]) for i in range(7)]==[3258,360,115,29,50,495,9223]
for i in W:assert min(W[i].flat)>=0 and max(W[i].flat)<10000
for g in ['D6','E6']:
    u=np.loadtxt('R'+g,dtype=np.int64)
    H=np.loadtxt(g,dtype=np.int64)
    assert abs(H).max()<10000 and abs(u).max()<10000
    assert 18*10000**2<2**31
p=np.tile([0,1,0,0,1,0,1],3)
count=np.zeros(7,dtype=int)
cartan=A("E7")
pmax=radmax=xmax=hmax=cases=0
for line in open('A7r'):
    if line[0]=='A':
        a=np.fromstring(line[2:],sep=' ',dtype=np.int64)
        assert len(a)==21 and abs(a).max()<=24
        ps=(a.reshape(3,7)@cartan>0).ravel()
        rays=[]
    elif line[0]=='R':rays.append(np.fromstring(line[2:],sep=' ',dtype=np.int64))
    else:
        assert line[0]=='F'
        i=int(line[2])
        count[i]+=1
        M=np.fromstring(line[4:],sep=' ',dtype=np.int64).reshape(21,21)
        R=np.array(rays)
        assert abs(M).max()<=10**5 and R.min()>=0 and R.max()<100
        pmax=max(pmax,abs(M).max())
        radmax=max(radmax,R.max())
        X=W[i]@M
        assert (X>=0).all() and X.max()<10000
        assert np.array_equal(~X.any(0),ps)
        assert np.array_equal(R[:,ps],np.eye(len(R),dtype=int))
        assert (R@p%2==0).all() and (R@a==0).all() and (X@a==0).all()
        xmax=max(xmax,X.max())
        if count[i]==1 and i in [0,6]:
            assert np.array_equal(R,np.eye(21,dtype=int)[[i,i+7]]+np.eye(21,dtype=int)[i+14])
            assert np.array_equal(a.reshape(3,7)@cartan, np.array([2,2,-2])[:,None]*np.eye(7,dtype=int)[i])
            assert len(X)==np.count_nonzero(X.any(1))
            continue
        if len(X)<=72:continue
        V=X[X.any(1)]
        V=np.unique(V//np.gcd.reduce(V,axis=1)[:,None],axis=0)
        if len(V)<=72:continue
        z=nm.Cone(cone=V.tolist())
        if len(V)>74 and len(z.ExtremeRays())<=72:continue
        h=max(abs(t) for r in z.SupportHyperplanes() for t in r)
        assert h*21*2*10000<2**63
        hmax=max(hmax,h)
        cases+=1
        if cases%100==0: print('bounds',count,pmax,radmax,xmax,cases,hmax,flush=True)
assert list(count)==[642,3446,8553,31852,17764,3742,183]
print('verified bounds',count,pmax,radmax,xmax,cases,hmax)
