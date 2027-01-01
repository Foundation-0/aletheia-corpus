"""Figure 2: the quarks, computed with the matrix that leptons and neutrinos have fixed."""
from style import *; import json, numpy as np, data as D
J2=json.load(open('kdata.json')); o=J2['neutrinos']['obs']; Cq=dict(md=.0155,ms=.0133,mb=.0072); fig=plt.figure(figsize=(7.05,1.42))
fig.patches.append(plt.Rectangle((.0,0),1,1,transform=fig.transFigure,fc='#f4f7f9',ec='none',zorder=-5))
for y,t in((.80,'The five numbers of one matrix are fixed by $e$, $\\mu$, $\\tau$'),(.64,'and the neutrinos alone. Then it gives the quarks:'),(.42,'six numbers with $\\chi^2=2.3$. Only $m_d$ fails.'),(.20,'Dots: computed.  Grey: error of the data.')): fig.text(.022,y,t,fontsize=8.2,color='#3c4754',va='center')
B=fig.add_axes([.435,.10,.55,.70]); L=[('Vus',r'$|V_{us}|$'),('Vcb',r'$|V_{cb}|$'),('Vub',r'$|V_{ub}|$'),('gamma',r'$\gamma$'),('mb',r'$m_b$'),('ms',r'$m_s$'),('md',r'$m_d$')]
B.axhline(1,color='#9aa3ad',lw=.8,zorder=0)
for i,(k,n_) in enumerate(L):
    v,l_,h_=o[k]; m,e=(D.CKM[k][0],D.CKM[k][1]/D.CKM[k][0]) if k in D.CKM else (1.,Cq[k]); bad=k=='md'; c=OR if bad else BL
    B.plot([i,i],[1-e,1+e],color='#d3dae0',lw=8,solid_capstyle='butt',zorder=1); B.plot([i,i],[l_/m,h_/m],color=c,lw=1.4,zorder=2); B.plot([i],[v/m],'o',ms=4.4,color=c,zorder=3); B.text(i,1.103,n_,fontsize=9,color='#b2460a' if bad else INK,ha='center',va='center')
B.set_xlim(-.5,6.6); B.set_ylim(.925,1.085); B.set_yticks([.95,1,1.05]); B.set_yticklabels(['0.95','1','1.05'],fontsize=7); B.tick_params(axis='y',length=2,pad=1.5); B.set_xticks([]); B.spines['bottom'].set_visible(False); B.patch.set_alpha(0); B.set_ylabel('computed / measured',fontsize=7,color=GR,style='italic',labelpad=2)
fig.savefig('fig_twice.pdf'); fig.savefig('fig_twice.png',dpi=190)
