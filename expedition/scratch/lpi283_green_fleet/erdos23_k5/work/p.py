s=open('face121.py').read()
s=s.replace("cnt=l.cycle_ids(11,lambda d:2 if d==0 else (d if d<5 else 0))","cnt=cyc2(l)")
s=s.replace("def setup():","""def cyc2(l):
    import itertools
    V=np.array([(0,)+v for v in itertools.product(range(11),repeat=3)],np.int32);d=(V[:,:,None]-V[:,None,:])%11;d=np.minimum(d,11-d);g=np.ascontiguousarray(np.array([2,1,2,3,4,0],np.int32)[d])
    for i in range(4):g[:,i,i]=0
    cnt=np.zeros(l.H,np.int64)
    for s in range(11):
        base=((V-s)%11%2).astype(np.int32)
        for bits in itertools.product((0,1),repeat=4):
            for wt,b in ((1,np.zeros(4,np.int32)),(1,np.array(bits,np.int32))):
                lab=base^((V==s)&(b[None,:]==1)).astype(np.int32);lab=np.ascontiguousarray((lab^lab[:,:1]).astype(np.int32));o=np.zeros(len(V),np.int32);L.idofs(4,ctypes.c_long(len(V)),ip(g),ip(lab),ip(o));assert o.min()>=0;np.add.at(cnt,o,1)
    return cnt
def setup():""",1)
s=s.replace("face121.pkl','wb'","face121b.pkl','wb'").replace("('th_455_119.pkl',","('th_455_121.pkl','th_455_120.5.pkl','th_455_119.pkl',")
s=s.replace("cuts=[];have=set()","cuts=[];have=set()\n    old=pickle.load(open('face121.pkl','rb'))[0]").replace("    print('seed tight cuts'","    for b,k in old:add(b,k)\n    print('seed tight cuts'")
open('face121b.py','w').write(s)
