"""The bill.  Left: how many bits of the 23 measured numbers the rules account for (log2 of density under the rules over density of a prior that knows only the range).
Right: what it costs to write the rules down, symbol by symbol (reverse Polish), at the entropy of the symbols used and at 4 bits each."""
import math, collections, pickle, numpy as np
from fit import *
P=predict(9.7892); X,T=chi2(P); D_={t[0]:t for t in T}; s9=np.sqrt(np.diag(P['C'])+.005**2); S=dict(zip(RN.NM,s9)); ln=math.log
# name: (error used, width of the prior in the same variable); logarithmic for masses over six decades, flat for angles and couplings
err={'1/alpha_Y':(.25,100),'1/alpha_2':(.26,100),'1/alpha_3':(.26,100),'m_H':(2.5,600),'Vus':(.00068,1),'Vcb':(.018,ln(1e4)),'Vub':(.0229,ln(1e4)),'gamma':(1.4,180),'s12':(.0055,1),'s13':(.025,ln(1e4)),'s23':(.02,1),'dm21':(.0094,ln(1e4)),'dm31':(.10,ln(1e6))}
for n in RN.NM: err['m_'+n]=(S[n],ln(1e6))
tot=0; out=[]
for n,(e,w) in err.items():
    b=math.log2(w/(e*math.sqrt(2*math.pi)))-D_[n][3]**2/2/ln(2); out.append((n,b)); tot+=b
rho=math.log2(ln(1e30)/(.009*math.sqrt(2*math.pi)))-((ln(P['z']['rho']/2.24)/.009)**2)/2/ln(2); out.append(('rho',rho)); tot+=rho
print('bits accounted for:',' '.join('%s %.1f'%q for q in out)); print('sum %.0f bits; the step itself (known to 0.0006 in a range 1..100, logarithmic) costs %.1f'%(tot,math.log2(ln(100)/(.0006/9.789*math.sqrt(2*math.pi)))))
R=dict(
 coupling='r 2 ^ 1 + r -2 ^ + 4 /', twist='r -2 ^ 8 sqrt /', heavy='k 3 ^ 4 *', dark='k k inv - exp *', vR='f3 f2 =', partner='1 q 2 ^ 4 / -',
 mu='2 1 0 m 1 2 / -', lengths='k r mu - ^ *', top='g 2 sqrt /', charm='r 5 2 / - ^', up='charm 3 sqrt /',
 Kc='2 3 / 1 2 r /', Ks='0 3 2 / 1', K='1 r + c sq * s sq 2 / + 1 2 / -', quarks='mu 1 r + e3 sq * + mu K comm i * 2 / +', higgs='lam 0 =', parity='Y real', darkten='k vR *')      # darkten: the coloured part of the dark ten sits at k v_R (Neon)
CLOCK='G me mp * 3 ^ * al 4 * / rho ='        # the second formula for the dark energy, which gives v
OLD=dict(quarks='D n K comm i * 2 / + 3 2 / 1 2 / r 1 2 / +',lengths='k r n 1 2 / + - ^ * 1 0 -1',K='K13 2 * K23 = K12 4 * r K23 * = K22 r 3 2 / + = K11 1 2 / + K33 * K13 2 ^ = K eig 1 2 / - = K axis 2 ^ 1 4 / =')   # version 0.1
def size(R):
    tok=[t for v in R.values() for t in v.split()]; c=collections.Counter(tok); N=len(tok); return N,len(c),-sum(x/N*math.log2(x/N) for x in c.values())
N,n,H=size(R); print('%d symbols, %d kinds, entropy %.2f bits: %.0f bits ; all kinds alike (%.2f): %.0f bits ; break-even %.0f symbols at the entropy'%(N,n,H,N*H,math.log2(n),N*math.log2(n),(tot-math.log2(ln(100)/(.0006/9.789*math.sqrt(2*math.pi))))/H))
O={**{k:v for k,v in R.items() if k not in('Kc','Ks','mu')},**OLD}; N2,n2,H2=size(O); print('version 0.1: %d symbols, %d kinds, %.0f bits'%(N2,n2,N2*H2)); print({k:len(v.split()) for k,v in R.items()},'K in all %d (0.1: %d) ; clock %d'%(sum(len(R[k].split()) for k in('Kc','Ks','K')),len(OLD['K'].split()),len(CLOCK.split())))
mass=sum(b for q,b in out if q.startswith('m_') and q!='m_H')+sum(b for q,b in out if q in('Vus','Vcb','Vub','gamma','s12','s13','s23','dm21','dm31')); print('bits of masses and mixings %.0f, of the forces, Higgs, dark energy %.0f'%(mass,tot-mass))
print('rules that read only the step above: coupling, twist, heavy, dark, vR: %d symbols'%sum(len(R[k].split()) for k in('coupling','twist','heavy','dark','vR')))
# by groups: what each costs at the common entropy and what it accounts for
G=dict(structure=(('coupling','higgs','parity','top'),('1/alpha_Y','1/alpha_2','1/alpha_3','m_H','m_t')),families=(('twist','lengths','mu','Kc','Ks','K','quarks'),('m_b','m_tau','m_s','m_mu','m_d','m_e','Vus','Vcb','Vub','gamma','s12','s13','s23')),rest=(('charm','up','heavy','partner','vR','dark','darkten'),('m_c','m_u','dm21','dm31','rho')))
B=dict(out)
for g,(r_,d_) in G.items(): n_=sum(len(R[k].split()) for k in r_); print('group %s: %d symbols, %.0f bits, accounts for %.0f bits'%(g,n_,n_*H,sum(B[k] for k in d_)))
