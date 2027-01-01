"""Figure 2: the smallest axis read off each measured number alone."""
from style import *; import pickle, numpy as np
T={t[0]:t for t in pickle.load(open('readr.pkl','rb'))}
L=[('forces',[('alpha_Y',r'hypercharge'),('alpha_2','weak force'),('alpha_3','strong force')]),('charged masses',[('m_e',r'$m_e$'),('m_mu',r'$m_\mu$'),('m_tau',r'$m_\tau$'),('m_d',r'$m_d$'),('m_s',r'$m_s$'),('m_b',r'$m_b$'),('m_u',r'$m_u$'),('m_c',r'$m_c$')]),('quark mixing',[('Vcb',r'$|V_{cb}|$'),('Vub',r'$|V_{ub}|$')]),('neutrinos',[('s12',r'$\theta_{12}$'),('s13',r'$\theta_{13}$'),('dm21/dm31',r'$\Delta m^2_{21}/\Delta m^2_{31}$'),('m_nu3',r'$\Delta m^2_{31}$')]),('dark energy',[('rho',r'$\rho_\Lambda$')])]
fig,A=plt.subplots(figsize=(3.45,3.75)); y=0; yt=[]; yl=[]; D0=1/9.7892; f=1e3
_q=[t for k,t in T.items() if k!='rho']; _w=np.array([1/t[2]**2 for t in _q]); _m=float((_w*np.array([t[1] for t in _q])).sum()/_w.sum()); _e=float(_w.sum()**-.5); print('without the dark energy %.4f +- %.4f'%(_m,_e)); A.axvspan(f/(_m+_e),f/(_m-_e),color='#eef1f4',lw=0,zorder=0); A.axvline(f*D0,color='#9aa3ad',lw=.8,zorder=1); A.axvline(f/96**.5,color=GR,lw=.8,ls=(0,(3,2)),zorder=1)
for g,r in L:
    y-=.45
    for k,n in r:
        y-=1; t=T[k]; d=f/t[1]; e=f*t[2]/t[1]**2; ed=f*t[3]/t[1]**2; bad=k=='m_d'; c=OR if bad else BL
        A.plot([d-e,d+e],[y,y],color='#f6cdb4' if bad else '#bcd6f6',lw=3.6,solid_capstyle='butt',zorder=2); A.plot([d-ed,d+ed],[y,y],color=c,lw=1,zorder=3); A.plot([d],[y],'o',ms=3.6,color=c,zorder=4); yt.append(y); yl.append(n)
    A.text(104.62,yt[-len(r)]+.02,g,fontsize=7,color=GR,style='italic',ha='right',va='center')
A.set_yticks(yt); A.set_yticklabels(yl); A.tick_params(axis='y',length=0); A.set_ylim(y-.8,.2); A.set_xlim(99.6,104.7); A.set_xlabel(r'length $10^3\,\delta$'); A.spines['left'].set_visible(False)
fig.tight_layout(pad=.3); fig.savefig('fig2.pdf'); fig.savefig('fig2.png',dpi=220)
