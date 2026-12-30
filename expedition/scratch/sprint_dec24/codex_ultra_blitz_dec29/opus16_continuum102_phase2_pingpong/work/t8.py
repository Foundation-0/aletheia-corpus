from evo import *
import evo
mode=sys.argv[1]; n=192; I=Interior(n,.6,0.,100.)
kw=dict(amp=.1,bmp=0.)
if 'dense' in mode:
    old=I.lapse
    def L(Yv,iM2,src): I.pre=None; return old(Yv,iM2,src)
    I.lapse=L
if 'nomap' in mode: kw['remap']=False
R=Run(I,1e-8,**kw)
if 'rare' in mode: R.every=30
t=time.time(); out=[]
for p in (.3,.6,.9,.99):
    R.go('p',getattr(R,'t',0),p,wall=9); x=diag(I,p,R.Y); out.append('%.2f:%d,%d ham%.0e'%(p,R.steps,getattr(R,'nmap',0),x['ham']))
print(mode,out,'rhs',I.nrhs,'inv',I.ninv,'%.1fs'%(time.time()-t))
