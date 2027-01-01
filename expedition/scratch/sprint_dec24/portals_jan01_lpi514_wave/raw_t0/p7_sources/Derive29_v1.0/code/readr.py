"""The step read off each measured number alone (all other rules held, v from the muon's decay).  Error: data and steps above (data.TH) together."""
import pickle, math, numpy as np, data as D, running as RN
from scipy.optimize import brentq
G=pickle.load(open('grid.pkl','rb')); R=np.array([g['r'] for g in G]); from scipy.interpolate import CubicSpline as CS
MF=[4*math.pi/.35853877**2,4*math.pi/.64765961**2,4*math.pi/1.16314**2]
def col(f): return CS(R,[f(g) for g in G])
OB=[]   # name, function, measured, error(total), error(data only), group
for i,n in enumerate(('alpha_Y','alpha_2','alpha_3')): OB.append((n,col(lambda g:g['inv'][i]),MF[i],math.hypot(D.TH['inv'],(.01,.01,.07)[i]),(.01,.01,.07)[i],'force'))
OB.append(('m_H',col(lambda g:g['mH']),D.MH[0],D.TH['mH'],D.MH[1],'force'))
for i,n in enumerate(RN.NM):
    if n=='t': continue
    OB.append(('m_'+n,col(lambda g:math.log(g['mv'][i]/g['yv'][i])),0.,math.hypot(G[9]['err'][i],D.TH['mass']),G[9]['err'][i],'mass'))
for i,n in enumerate(('Vus','Vcb','Vub','gamma')): OB.append((n,col(lambda g:g['V'][i]),D.CKM[n][0],D.CKM[n][1],D.CKM[n][1],'mix'))
for i,n in enumerate(('s12','s13','s23')): OB.append((n,col(lambda g:g['p'][i]),D.NU[n][0],D.NU[n][1],D.NU[n][1],'nu'))
OB.append(('dm21/dm31',col(lambda g:math.log((g['w'][1]**2-g['w'][0]**2)/(g['w'][2]**2-g['w'][0]**2))),math.log(D.NU['dm21'][0]/D.NU['dm31'][0]),math.hypot(.0094,.0056)+.01,math.hypot(.0094,.0056),'nu'))
OB.append(('m_nu3',col(lambda g:.5*math.log(g['w'][2]**2-g['w'][0]**2)),.5*math.log(D.NU['dm31'][0]),D.TH['nu'],.0028,'nu'))
OB.append(('rho',col(lambda g:math.log(g['rho'])),math.log(D.RHO[0]),D.RHO[1]/D.RHO[0],D.RHO[1]/D.RHO[0],'Lambda'))
def read(o):
    n,f,c,e,ed,gr=o; s=float(f(9.789,1)); 
    try: x=brentq(lambda q:float(f(q))-c,9.3,10.3)
    except ValueError: x=9.789+(c-float(f(9.789)))/s
    return n,x,abs(e/s),abs(ed/s),s,gr
if __name__=='__main__':
    T=[read(o) for o in OB]; 
    for t in sorted(T,key=lambda t:t[2]): print('%-10s r = %8.4f +- %.4f (data alone %.4f)   delta = %.5f +- %.5f  slope %.3g  %s'%(t[0],t[1],t[2],t[3],1/t[1],t[2]/t[1]**2,t[4],t[5]))
    for lab,sel in (('all',T),('without the dark energy',[t for t in T if t[5]!='Lambda']),('forces',[t for t in T if t[5]=='force']),('masses',[t for t in T if t[5]=='mass']),('mixing of quarks',[t for t in T if t[5]=='mix']),('neutrinos',[t for t in T if t[5]=='nu'])):
        w=np.array([1/t[2]**2 for t in sel]); x=np.array([t[1] for t in sel]); m=(w*x).sum()/w.sum(); print('  %-26s mean %.4f +- %.4f  chi2 %.1f for %d'%(lab,m,w.sum()**-.5,(w*(x-m)**2).sum(),len(sel)-1))
    pickle.dump(T,open('readr.pkl','wb'))
