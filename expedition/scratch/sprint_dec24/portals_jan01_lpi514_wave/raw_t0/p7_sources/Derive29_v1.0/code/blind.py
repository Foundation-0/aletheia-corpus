"""Blind test of the short forms: are the nine masses over v (at v_R) simple numbers times half-integer powers of one base r?
Price list fixed before the scan:  m/v = sqrt(2^i 3^j) r^(-n/2), bits(rule) = Elias-gamma codes of i, j, n.
(a) every mass pays for its own exponent; (b) the three masses of a family share one exponent (t apart), paid once.
Bits saved = log2(density under the rule * range) - price.  Controls: other bases from 3 to 40; made-up masses (each measured one times a random factor 1/2 to 2)."""
import sys,json; from running import *
L=11.276; k=3.69e-3; T_=[math.log(q/3.1*k*10**L) for q in(2.8,4.3,10.8)]; EX=dict(L3=[math.log(k*10**L)]+T_,Ld=[math.log(1070.)]+T_)
y,C=withcov(L,**EX); x=np.log(y); s=np.sqrt(np.diag(C)+.005**2); RNG=math.log(1e7); RB=9.789
def eg(n): return 2*int(math.log2(n))+1
def sg(k): return eg(1+abs(k))+(1 if k else 0)
CF=[(.5*(i*math.log(2)+j*math.log(3)),sg(i)+sg(j),i,j) for i in range(-12,9) for j in range(-2,3)]; c=np.array([q[0] for q in CF]); b=np.array([q[1] for q in CF]); N=np.arange(0,13); cn=np.array([eg(q+1) for q in N]); G0=np.log2(RNG/(s*math.sqrt(2*math.pi)))
def gain(x,lr):            # [mass, n] best over coefficients, exponent not paid
    z=(x[:,None,None]-c[None,:,None]+N[None,None,:]*lr/2)/s[:,None,None]; return (G0[:,None,None]-z*z/2/math.log(2)-b[None,:,None]).max(1)
FAM=[[0],[1,2],[3,4,5],[6,7,8]]       # t | b tau | c s mu | u d e
def own(x,lr): return np.maximum((gain(x,lr)-cn[None]).max(1),0).sum()
def shared(x,lr): g=gain(x,lr); return sum(max((g[f].sum(0)-cn).max(),0) for f in FAM)
if __name__=='__main__':
    R=np.exp(np.arange(math.log(3),math.log(40),.0006)); rng=np.random.default_rng(5); MK=[x+rng.uniform(-math.log(2),math.log(2),9) for _ in range(1000)]; out={}
    for nm,fn in(('own',own),('shared',shared)):
        t=np.array([fn(x,math.log(r)) for r in R]); w=abs(np.log(R/RB))<.0012; v=t[w].max(); m=np.array([max(fn(q,math.log(r)) for r in(RB*.9988,RB,RB*1.0012)) for q in MK]); i=np.argsort(-t)[:6]
        print('%-7s at 9.789: %.1f bits ; other bases mean %.1f rms %.1f, as good %.3f ; best bases %s ; made-up masses mean %.1f rms %.1f, as good %.3f'%(nm,v,t.mean(),t.std(),(t>=v).mean(),[(round(float(R[q]),2),round(float(t[q]),1)) for q in i],m.mean(),m.std(),(m>=v).mean())); out[nm]=dict(R=R[::6].tolist(),t=t[::6].tolist(),v=float(v),m=m.tolist())
    json.dump(out,open('blind.json','w'))
