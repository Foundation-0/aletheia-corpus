"""One number or none: all rows of page 1 for delta = 0.102153 and for delta = 1/sqrt(96) with the factor (4/pi)^2 (Table A1, column "zero"), and how little the mass of the dark doublet matters there."""
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from eon import *; import low, model, feedback as FB
from printed import _F
import data as D, running as RN
from scipy.optimize import brentq
def rows(r,C=1.,**kw):
    P=low.predict(r,**kw); m=low.lowmass(P); f=low.lowforce(P); w=P['w']*1e3; V=P['V']; p=P['p']; o=dict(alpha=f['alpha0'],s2=f['s2Z'],als=f['asZ'],mH=P['mH'],v=vof(r,C),m1=w[0],m2=w[1],m3=w[2],s12=p[0],s13=p[1],s23=p[2],rho=rho4(r,C),dm21=(w[1]**2-w[0]**2)*.1,dm31=(w[2]**2-w[0]**2)*1e-3)
    o.update({'m_'+n:m[n] for n in RN.NM}); o.update(zip(('Vus','Vcb','Vub','gamma'),V)); a=P['z']['inv']; o.update(aY=a[0],a2=a[1],a3=a[2]); return {k:float(x) for k,x in o.items()}
def fmt(k,x): f,s=_F[k]; return f%(x*s)
if __name__=='__main__':
    z=96**.5; A=rows(R0); B=rows(z,(4/PI)**2); print('%-7s %10s %10s %8s'%('','one','zero','change'))
    for k in _F: print('%-7s %10s %10s %+7.2f %%'%(k,fmt(k,A[k]),fmt(k,B[k]),100*(B[k]/A[k]-1)))
    for k,f in(('aY','%.2f'),('a2','%.2f'),('a3','%.2f'),('dm21','%.2f'),('dm31','%.3f')): print('%-7s %10s %10s %+7.2f %%'%(k,f%A[k],f%B[k],100*(B[k]/A[k]-1)))
    print('largest change apart from v: %.2f %%'%max(100*abs(B[k]/A[k]-1) for k in _F if k!='v'))
    print('the dark doublet at 1/delta^2 = 96 (chi2 of the three forces and the Higgs mass are all that it moves):'); MF=low.MEASF if hasattr(low,'MEASF') else model.MEASF
    def X(md,z=z): Z=model.scales(z,md=md)['inv']; return sum(((a-q)/math.hypot(D.TH['inv'],.07 if i==2 else .01))**2 for i,(a,q) in enumerate(zip(Z,MF)))
    x0=X(1070.)
    for n,md in(('v',174.104),('2 pi v',2*PI*174.104),('0.3 TeV',300.),('0.4 TeV',400.),('3 TeV',3e3),('10 TeV',1e4),('30 TeV',3e4),('100 TeV',1e5)): print('   at %-8s %8.0f GeV: chi2 %+.2f'%(n,md,X(md)-x0))
    lo=lambda r:brentq(lambda x:X(math.exp(x),r)-X(1070.,r)-1,math.log(150.),math.log(1070.)); hi=lambda r:brentq(lambda x:X(math.exp(x),r)-X(1070.,r)-1,math.log(2000.),math.log(1e5))
    for n,r in(('one (delta = 0.102153)',R0),('zero (1/delta^2 = 96)',z)): print('   %s: chi2 rises by less than 1 from %.2f to %.1f TeV ; at 10 TeV %+.2f'%(n,math.exp(lo(r))/1e3,math.exp(hi(r))/1e3,X(1e4,r)-X(1070.,r)))
