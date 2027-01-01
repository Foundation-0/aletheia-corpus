"""Graphic for posts: 29 numbers from one, and where each comes from."""
from style import *; import json, numpy as np
from matplotlib.patches import Ellipse
src=open('fig1.py').read(); ns={}; exec(src.split("GAP=")[0],ns); T=ns['T']; R=ns['R']; TQ='#2a6f78'
SHORT={'alpha':r'$\frac{1}{4}(\delta^{-2}+1+\delta^{2})$ at $M$','s2':'one strength at $M$','als':'the same strength','mH':r'mirror symmetry','v':'twist = dark energy','m_t':r'$\frac{1}{2}v$','m_c':r'$\frac{1}{2}\delta^{5/2}v$','m_u':r'$\delta^{5}v/2\sqrt{3}$','m_b':r'$\approx(\sqrt{3}/8)\,\delta^{3/2}v$','m_s':r'$\approx\delta^{5/2}v/16\sqrt{2}$','m_d':r'$\approx\frac{2}{3}\delta^{5}v$','m_tau':r'$\approx\sqrt{3/32}\,\delta^{3/2}v$','m_mu':r'$\approx(\delta/2)^{5/2}v$','m_e':r'$\approx\frac{1}{4}\delta^{5}v$',
'Vus':r'$\tan2\theta_C=\frac{4}{9}(1+\delta)$','Vcb':r'$\approx4\delta^{2}(1+20\,\delta^{2})^{1/2}$','Vub':r'$\approx4\delta^{3}$','gamma':r'twist of the quarks','theta':'mirror symmetry','m1':"partner of the up quark",'m2':"partner of charm",'m3':"partner of the top",'s12':r'$\approx3\delta$','s13':r'$\approx\frac{16}{9}\delta^{2}(1+\delta)^{2}$','s23':'same matrices','dCP':'real matrices','M1':'real matrices','rho':r'$k\,e^{-1/k}$, $k=\delta^2/\sqrt{8}$'}
NAME={'alpha':r'light, $1/\alpha$','s2':r'weak mixing, $\sin^2\theta_W$','als':r'strong force, $\alpha_s$','mH':'Higgs mass (GeV)','v':r'weak scale $v$ (GeV)','Vus':r'quark mixing $|V_{us}|$','gamma':r'their CP phase $\gamma$','dCP':r"leptons' CP phase",'m1':r'neutrinos $m_1$ (meV)','rho':r'dark energy$^{1/4}$ (meV)','theta':r'strong CP phase'}
PALE='#bcd6f6'; fig=plt.figure(figsize=(12,6.75),facecolor='white')
fig.text(.030,.943,'29 Standard Model parameters from one (or zero)',fontsize=25,color=INK,weight='bold',va='center')
fig.text(.030,.893,r'The Standard Model with gravity takes 29 numbers from experiment. Here one is put in: a length of the LdGS field, $\delta=0.102153$ Planck lengths.',fontsize=12,color='#445',va='center')
fig.text(.030,.856,r'Or zero, if this one is a count (a hint): without the dark energy the data ask for $1/\delta^2=95.9\pm0.2$, and three families have $3\cdot16\cdot2=96$ states.',fontsize=12,color='#2A6F78',va='center')
A=fig.add_axes([0,0,1,1]); A.set_xlim(0,12); A.set_ylim(0,6.75); A.axis('off')
def mark(x,y,s,r=.058):
    if s=='P': A.plot([x],[y],'D',ms=4.6,mfc='white',mec=GR,mew=1.1,zorder=4); return
    A.add_patch(Ellipse((x,y),2*r,2*r,fc=TQ if s=='S' else 'white',ec=TQ,lw=1.1,zorder=4))
    if s=='M': t=np.linspace(np.pi/2,3*np.pi/2,30); A.fill(x+r*np.cos(t),y+r*np.sin(t),color=TQ,lw=0,zorder=5)
def block(x0,keys,ytop,dy,gaps):
    X0,X1=x0+4.06,x0+4.90; lo,hi=.8,1.2; X=lambda q:X0+(min(max(q,lo),hi)-lo)/(hi-lo)*(X1-X0); y=ytop; y0=y+.20
    for b,x,h in(('rule',x0+1.78,'left'),('computed',x0+3.28,'right'),('measured',x0+3.35,'left'),('ratio',(X0+X1)/2,'center')): A.text(x,y+.30,b,fontsize=8.2,color='#778',ha=h,va='center',style='italic')
    ys=[]
    for k in keys:
        y-=gaps.get(k,0); t=D[k]; r=R[k]; bad=k in('m_d','s23'); col='#b2460a' if bad else INK
        A.text(x0,y,NAME.get(k,t[1]),fontsize=9.6,color=col,va='center'); mark(x0+1.66,y,'R' if k in('s12','s13') else t[5]); A.text(x0+1.78,y,SHORT[k],fontsize=9.0,color='#445',va='center'); A.text(x0+3.28,y,t[3],fontsize=9.6,color=col,va='center',ha='right',weight='bold')
        A.text(x0+3.35,y,t[4].replace('not measured','?'),fontsize=9.0,color='#445',va='center')
        if r['m']:
            q=r['c']/r['m']; c=OR if bad else BL
            if 1:
                if r['et']: A.plot([X(q-r['et']),X(q+r['et'])],[y,y],color='#f6cdb4' if bad else PALE,lw=5,solid_capstyle='butt',zorder=1)
                A.plot([X(q-r['ed']*q),X(q+r['ed']*q)],[y,y],color=c,lw=1.1,zorder=2); A.plot([X(q)],[y],'o',color=c,ms=5.2,zorder=3)
        ys.append(y); y-=dy
    A.plot([X(1)]*2,[ys[-1]-.16,y0-.06],color='#9aa3ad',lw=.9,zorder=0)
    for q in(.9,1.1): A.plot([X(q)]*2,[ys[-1]-.16,y0-.06],color='#e3e6ea',lw=.7,zorder=0)
    for q,s in((.8,'0.8'),(1,'1'),(1.2,'1.2')): A.text(X(q),ys[-1]-.28,s,fontsize=7.5,color='#778',ha='center')
D={t[0]:t for t in T}; K=[t[0] for t in T]
block(.36,K[:14],5.14,.287,{'m_t':.09}); block(6.30,K[14:],5.14,.287,{'m1':.09,'rho':.09})
y=.735; x=.42
for s,t,w in(('S','8 follow from the structure of the field',3.25),('M','11 from matrices that five others have fixed',3.35),('R','10 read off, or used to fix them',2.65)): mark(x,y,s); A.text(x+.14,y,t,fontsize=10.2,color='#445',va='center'); x+=w
A.text(x,y,'?  not measured yet',fontsize=10.2,color='#445',va='center')
fig.text(.030,.070,'Blue agrees within 1.5 errors, orange does not. Pale bars: error of the calculation. Masses are for the measured $v$. One matrix, fixed by leptons and neutrinos alone, gives the mixing of the quarks.',fontsize=10.2,color='#445',va='center')
fig.text(.030,.032,'Many of the rules were read off the data, so this is a hypothesis with tests. Version 1.0, 1 January 2027: doi:10.5281/zenodo.25867382; the field behind it: doi:10.5281/zenodo.25397022',fontsize=10.2,color='#2A6F78',va='center')
fig.savefig('social_29_from_one.png',dpi=150)
