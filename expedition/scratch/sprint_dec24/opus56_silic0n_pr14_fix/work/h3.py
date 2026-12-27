import numpy as np,sys
exec(open('h2.py').read().split("for (n,pos,f,mw)")[0].replace("ok=(bad==0) if full2 else (O==0)","ok=np.ones(len(masks),bool)"))
lam=int(sys.argv[1])
print(lam,'3of14',3*(1+2*lam),bound(13,6,lam,(2,4,5,6,8),True,5),bound(13,3,lam,(2,4,5,6,8),True,5),flush=True)
