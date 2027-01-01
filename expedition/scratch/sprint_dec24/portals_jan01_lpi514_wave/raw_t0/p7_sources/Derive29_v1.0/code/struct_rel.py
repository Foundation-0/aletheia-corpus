"""Which relations follow from the form of the matrices alone, whatever the five numbers of K are?  The five numbers are moved by up to 15 % and the relations watched."""
from fast import *
r=9.7892; E=env(r); x0=simple5(r); rng=np.random.default_rng(3); rows=[]
def rel(x,rr=r):
    E=env(rr); K=K5(x); S=gram5(x); P=out(rr,K,E); p=P['p']; V=P['V']; th=2*math.asin(V[0]); m=P['m']; I=IX; d=1/rr
    return dict(tan2C_over_K13third=math.tan(th)/(K[0,2]/3), s13_over_K13d=math.sqrt(p[1])/(K[0,2]*d), s13_over_3d_tan2C=math.sqrt(p[1])/(3*d*math.tan(th)), s12_over_S13S11=p[0]/(S[0,2]/S[0,0]), s23=p[2], Vcb_short=V[1]*E['fV']/(4*d*d*math.sqrt(1+36*d*d/K[0,2]**2)), Vub_short=V[2]*E['fV']/(4*d**3), gamma=V[3], md_ms_over_tan2=m[I['d']]/m[I['s']]/math.tan(th/2)**2, md_ms_over_sin2=m[I['d']]/m[I['s']]/V[0]**2, VubVcb_over_d=V[2]/V[1]/d, dm=(P['w'][1]/P['w'][2]))
base=rel(x0)
Z=[rel(x0*(1+rng.uniform(-.15,.15,5))) for _ in range(400)]
for k in base: a=np.array([z[k] for z in Z]); print('%-20s at the simple values %.4f ; when the five numbers move by 15 %%: %.4f +- %.4f (%.1f %%)'%(k,base[k],a.mean(),a.std(),100*a.std()/a.mean()))
for rr in(9.5,10.): b=rel(simple5(rr),rr); print('r %.1f'%rr,{k:round(v,4) for k,v in b.items()})
t=math.tan(2*math.asin(.22517)); dt=2*.00068/math.sqrt(1-.22517**2)*(1+t*t); s=math.sqrt(.02237); ds=.00056/2/s; q=s/(3*t); print('delta from theta13 and Cabibbo: %.5f +- %.5f ; corrected by the exact ratio %.5f'%(q,q*math.hypot(dt/t,ds/s),q/base['s13_over_3d_tan2C']))
print('Neon: sin th13 = sin^2 th12 tan 2thC : %.4f +- %.4f measured %.4f +- %.4f'%(.3038*t,.3038*t*math.hypot(.0055/.3038,dt/t),s,ds))
