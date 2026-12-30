import sys;sys.path.insert(0,'search')
from ent4 import *
W=pickle.load(open('search/p_14TL.pkl','rb'));s=Ent2(W['C'],0);s.w=W['w'];b=W['b'];s.L=W['L']
for (p,q),z in zip(W['ov'],W['Z']):
    m=dict(zip(p,q));s.ov.append(s.mk(m));s.Z.append(z)
R,_=s.state(b);tr=sum((S+1)*np.trace(R[S]) for S in s.S);rho={S:R[S]/tr for S in s.S};out=[];seen=set()
have={frozenset(zip(o[3],o[4])) for o in s.ov}
for m in s.cand:
    if frozenset(m.items()) in have:continue
    key=(frozenset(m),frozenset(m.values()))
    if len(m)<7 and key in seen:continue
    seen.add(key);o=s.mk(m);p=s.ptr(o[0],rho,o[1]);q=s.ptr(o[0],rho,o[2]);out.append((sum((r+1)*abs(np.linalg.eigvalsh(p[r]-q[r])).sum() for r in p),len(m),sorted(m.items())[:2]))
out.sort(key=lambda t:-t[0]);print('n',len(out));[print('%.2e'%a,k,x) for a,k,x in out[:14]]
