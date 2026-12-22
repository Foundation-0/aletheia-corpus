from rnd import *
T,lam,Q,keep,R,cnt,supp,w=pickle.load(open('tu_%s.pkl'%sys.argv[1],'rb'));l=Lift(5,3,F3T);al=(int(sys.argv[2]),int(sys.argv[3]))
n122=np.rint(w*30).astype(np.int64)
for D in (10**8,10**10,10**12):
    c=rnd(l,cnt,49,T,lam[:-1],Q,keep,R,D=D,n122=n122,al=al)
    if c:
        c['alpha']=al;c['types']=[l.typ(b).tolist() for b in range(l.nb)];c['flags']=[[int(f) for f in F] for F in l.flags];c['info']=l.info;pickle.dump(c,open('certT_%d_%d.pkl'%al,'wb'));print('SAVED');break
