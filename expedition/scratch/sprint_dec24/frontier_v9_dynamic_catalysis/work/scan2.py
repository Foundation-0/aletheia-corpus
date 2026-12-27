from m2 import *
import m2, json
m0=m2.met
def met2(*a,**k):
    Jp,FE,eta,cap,Jh,P=m0(*a,**k); eta=np.where((eta>1)|(Jp<1e-9)|~np.isfinite(eta),-1,eta); return Jp,FE,eta,cap,Jh,P
m2.met=met2
part=int(sys.argv[1]);t=time.time(); rng=np.random.default_rng(100+part); out=[]
while time.time()-t<50:
    kind='CN'[rng.integers(2)]; o=mk(kind)
    o.lk=np.log(10.0)*np.array([rng.uniform(0,5),rng.uniform(-1,4),rng.uniform(0,5),rng.uniform(-1,4),rng.uniform(-2,3)])
    o.al,o.de,o.ah,o.dh=rng.uniform(.4,2),rng.uniform(-.6,.8),rng.uniform(.3,1.2),rng.uniform(-.3,.5)
    s,xs,d,xd=run(o,'TOF',0,20,2,par=.35,pop=200,it=350)
    if s[2][0]<.34 or s[0][0]<1e-8: continue
    out.append(dict(kind=kind,lk=o.lk.tolist(),al=o.al,de=o.de,ah=o.ah,dh=o.dh,Js=s[0][0],FEs=s[1][0],Jd=d[0][0],FEd=d[1][0],etad=d[2][0],cap=d[3][0],xs=xs.tolist(),xd=xd.tolist()))
json.dump(out,open(f'scan2.{part}.json','w')); print(part,len(out),time.time()-t)
