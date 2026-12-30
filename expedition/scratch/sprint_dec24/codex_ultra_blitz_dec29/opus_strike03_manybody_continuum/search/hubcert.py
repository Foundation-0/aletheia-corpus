import sys; sys.argv=['x']; exec(open('/tmp/claude-strike03/hubq4.py').read().split("if __name__")[0])
import zlib,base64,json
U=8.; l=-42.34146
ip=lambda a,b:(w*a*b).sum()
x=np.zeros((R,D)); r_=I.copy(); p=r_.copy(); rr=ip(r_,r_)
for k in range(200):
    q=ap(p,U,l); al=rr/ip(p,q); x+=al*p; r_-=al*q
    if k%25==24: r_=I-ap(x,U,l)
    r2=ip(r_,r_); p=r_+r2/rr*p; rr=r2
    if rr<1e-16: break
res=np.abs(I-ap(x,U,l)).sum(1).max(); print('it',k,'row residual',res,'max',abs(x).max(),'Rayleigh',ip(x,ap(x,U))/ip(x,x),flush=True)
SC=2**24; W=np.rint(x*SC).astype(np.int64)
# exact symmetrisation: one value per signed pair orbit (group x transpose)
done=np.zeros((R,D),bool); repi={a:i for i,a in enumerate(reps)}
Pp=np.array([p for p,s in P]); Ps=np.array([s for p,s in P])
isrep=np.full(D,-1); isrep[reps]=np.arange(R)
for i,a in enumerate(reps):
    ga=Pp[:,a]; sa=Ps[:,a]; m1=np.where(isrep[ga]>=0)[0]
    for u in range(D):
        if done[i,u]: continue
        gu=Pp[:,u]; s=sa*Ps[:,u]; v=W[i,u]
        # consistency: fixed pair with sign -1 -> zero
        if np.any((ga==a)&(gu==u)&(s<0)) or np.any((ga==u)&(gu==a)&(s<0)): v=0
        ii=isrep[ga[m1]]; W[ii,gu[m1]]=v*s[m1]; done[ii,gu[m1]]=True
        m2=np.where(isrep[gu]>=0)[0]
        if len(m2): ii=isrep[gu[m2]]; W[ii,ga[m2]]=v*s[m2]; done[ii,ga[m2]]=True
print('symm max change',np.abs(W-x*SC).max())
json.dump(dict(model='hubbard_q4',U='8',l='-2117073/50000',scale=SC,reps=[int(st[a]) for a in reps],W=base64.b64encode(zlib.compress(W.astype('<i8').tobytes(),9)).decode()),open('/tmp/claude-strike03/cert_hubbard_q4.json','w'))
