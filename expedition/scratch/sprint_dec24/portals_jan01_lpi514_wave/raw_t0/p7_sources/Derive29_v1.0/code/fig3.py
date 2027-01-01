"""Figure 3: search for short patterns in the nine masses at v_R."""
from style import *; import json, numpy as np; from blind import x,s,NM
B=json.load(open('blind.json'))['shared']; mu=np.loadtxt('made_up_best.txt'); rho=11.939
fig,ax=plt.subplots(1,3,figsize=(7.05,2.5),gridspec_kw=dict(width_ratios=[1.18,1.1,.9]))
A=ax[0]; lab={0:r'$\frac{1}{2}$',2:r'$\varrho^{-2}$',3:r'$\varrho^{-3}$',5:r'$\varrho^{-5}$'}
for n,l in lab.items(): yy=-n*np.log10(rho) if n else np.log10(.5); A.axhline(yy,color='#c9ced4',lw=.8,zorder=0); A.text(4.02,yy,l,fontsize=8,color=GR,va='center',ha='left')
P=dict(t=(3,0,'t',''),c=(3,1,'c',r'$\sqrt{8}$'),u=(3,2,'u',r'$\sqrt{2/3}$'),b=(2,0,'b','1'),s=(2,1,'s',r'$\frac{1}{4}$'),d=(2,2,'d',r'$\sqrt{3}$'),tau=(1,0,r'$\tau$',r'$\sqrt{2}$'),mu=(1,1,r'$\mu$','1'),e=(1,2,'e',r'$\frac{2}{3}$'))
for n,v in zip(NM,x): c,_,l,q=P[n]; yy=v/np.log(10); A.plot([c],[yy],'o',ms=4.6,color=BL,zorder=3); A.text(c-.13,yy,l,ha='right',va='center',fontsize=8.5,color=INK); A.text(c+.13,yy,q,ha='left',va='center',fontsize=7.5,color=OR)
A.set_xlim(.45,4.0); A.set_ylim(-6.0,.15); A.set_xticks([1,2,3]); A.set_xticklabels(['leptons','down quarks','up quarks'],fontsize=7); A.set_yticks([0,-2,-4,-6]); A.set_yticklabels(['1',r'$10^{-2}$',r'$10^{-4}$',r'$10^{-6}$']); A.set_title(r'(a) masses over $v$ at $v_R$',fontsize=8.5,loc='left'); A.tick_params(axis='x',length=0)
A=ax[1]; R=np.array(B['R']); t=np.array(B['t']); A.plot(R,t,color=BL,lw=.8); A.set_xscale('log'); A.set_xlim(3,40); A.set_ylim(0,17.5); A.set_xticks([3,5,10,20,40]); A.set_xticklabels(['3','5','10','20','40']); A.minorticks_off(); A.set_xlabel('base of the powers'); A.set_ylabel('bits saved')
A.annotate(r'$\varrho=11.94$',(11.94,15.5),(15.0,15.9),fontsize=8,color='#b2460a',va='center',arrowprops=dict(arrowstyle='-',color=OR,lw=.7)); A.annotate(r'$1/\delta=9.79$',(9.79,5.2),(13.2,1.7),fontsize=8,color=GR,arrowprops=dict(arrowstyle='-',color=GR,lw=.7)); A.plot([9.789],[B['v']],'o',ms=3.5,color=GR); A.set_title('(b) every base tried',fontsize=8.5,loc='left')
A=ax[2]; A.hist(mu,bins=np.arange(0,22.1,1),color='#c9ced4',rwidth=.9,weights=np.full(len(mu),100/len(mu))); A.axvline(15.6,color=OR,lw=1.3); A.text(15.2,13.2,'real\nmasses',fontsize=7.5,color='#b2460a',va='center',ha='right'); A.text(21.9,7.2,'0.2 % as\ngood',fontsize=7.5,color=GR,ha='right',va='center'); A.set_xlim(0,22); A.set_xlabel('bits at the best base'); A.set_ylabel('made-up sets (%)'); A.set_title('(c) 20 000 made-up sets',fontsize=8.5,loc='left')
fig.tight_layout(pad=.4,w_pad=1.0); fig.savefig('fig3.pdf'); fig.savefig('fig3.png',dpi=200)
