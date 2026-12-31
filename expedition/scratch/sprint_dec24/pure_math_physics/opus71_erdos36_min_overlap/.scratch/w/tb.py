from bb import *
S=[2];Om=.3806
for K,H,nf,nM in((36,19,200,800),(36,0,200,800),(28,14,160,800),(24,12,120,800),(24,0,120,600),(48,0,240,1000)):
    fr=sorted(set(list(range(1,K+1))+[m+.5 for m in range(1,H)]))
    P=Prob(fr,S,nf,nM,Om);c=np.array([0,.3905,0]);d=np.array([1e-4]*3)
    t=time.time();r=P.solve(c-d,c+d);C2=P.clean(r[0])
    print(K,H,nf,nM,r[1:],"cert value",Om+C2["V"],round(time.time()-t,2),flush=True)
