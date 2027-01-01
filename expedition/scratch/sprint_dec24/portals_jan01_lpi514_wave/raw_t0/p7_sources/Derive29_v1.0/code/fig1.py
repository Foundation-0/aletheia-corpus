"""Figure 1: (a) 29 numbers from one, and where each comes from ; (b) the quarks, computed with the matrix that leptons and neutrinos have fixed."""
from style import *; import json, numpy as np
from matplotlib.patches import Circle, Wedge
J=json.load(open('rows.json')); R={r['key']:r for r in J['rows']}; from printed import num
PALE='#bcd6f6'
T=[ # key, name, rule, computed, measured, source: S structure of the field, M matrix fixed by other data, R read off, P put in
('alpha',r'light, $1/\alpha$ at rest',r'$\frac{1}{4}(\delta^{-2}+1+\delta^{2})=24.21$ at $M$, then running','137.03','137.036','S'),
('s2',r'weak mixing, $\sin^2\theta_W(M_Z)$',r'one strength at $M=\frac{1}{2}g_U\delta^2\bar M_{\rm Pl}$','0.2312','0.23122(6)','S'),
('als',r'strong force, $\alpha_s(M_Z)$','the same strength','0.1181','0.1180(9)','S'),
('mH',r'Higgs mass (GeV)',r'mirror symmetry: $\lambda(v_R)=0$, and one loop','125.0','125.20(11)','S'),
('v',r'weak scale $v$ (GeV)','a twist of the vacuum is the dark energy, Eq. (10)','175','174.10','R'),
('m_t','top (GeV)',r'$\frac{1}{2}v$;  the connection alone: $0.511(15)\,v$','172.6','172.6(4)','R'),
('m_c','charm (GeV)',r'$\frac{1}{2}\,\delta^{5/2}v$','1.277','1.273(3)','R'),
('m_u','up (MeV)',r'$\delta^{5}v/2\sqrt{3}$','2.11','2.16(4)','R'),
('m_b','bottom (GeV)',r'matrix $Q$ of Eq. (7), from $K$;  $\approx(\sqrt{3}/8)\,\delta^{3/2}v$','4.21','4.186(4)','M'),
('m_s','strange (MeV)',r'same matrix;  $\approx\delta^{5/2}v/16\sqrt{2}$','93.6','92.9(4)','M'),
('m_d','down (MeV)',r'same matrix;  $\approx\frac{2}{3}\delta^{5}v$','4.96','4.70(4)','M'),
('m_tau','tau (MeV)',r'matrix $K$ of Eq. (6);  $\approx\sqrt{3/32}\;\delta^{3/2}v$','1762','1776.9(1)','R'),
('m_mu','muon (MeV)',r'same matrix;  $\approx(\delta/2)^{5/2}v$','105.3','105.66','R'),
('m_e','electron (MeV)',r'same matrix;  $\approx\frac{1}{4}\delta^{5}v$','0.5104','0.5110','R'),
('Vus',r'quark mixing $|V_{us}|$',r'$\tan2\theta_C=\frac{4}{9}(1+\delta)$','0.2257','0.2252(7)','M'),
('Vcb',r'$|V_{cb}|$',r'same matrices;  $\approx4\delta^{2}(1+20\,\delta^{2})^{1/2}$','0.0429','0.0419(8)','M'),
('Vub',r'$|V_{ub}|$',r'$\approx4\delta^{3}$','0.00380','0.00376(9)','M'),
('gamma',r'CP phase $\gamma$ of the quarks',r'$\tan\gamma\approx(1/6\delta)(1+\frac{3}{2}\delta+8\delta^2)$',r'64.6$^\circ$',r'66.1(1.4)$^\circ$','M'),
('theta',r'strong CP phase $\bar\theta$','mirror symmetry (tree level)','0',r'$<10^{-10}$','S'),
('m1',r'neutrinos: $m_1$ (meV)',"exchange of the up quark's partner",'0.13','not measured','M'),
('m2',r'$m_2$ (meV)',"exchange of charm's partner",'8.4','8.63(4)','M'),
('m3',r'$m_3$ (meV)',"exchange of the top's partner",'48.5','50.06(14)','M'),
('s12',r'$\sin^2\theta_{12}$',r'shares of $e,\mu,\tau$ in the partners;  $\approx3\delta$','0.308','0.304(6)','M'),
('s13',r'$\sin^2\theta_{13}$',r'$\approx\frac{16}{9}\delta^{2}(1+\delta)^2$','0.0220','0.0224(6)','M'),
('s23',r'$\sin^2\theta_{23}$','the same matrices','0.562','0.480(25)','M'),
('dCP',r'CP phase $\delta_{\rm CP}$ of the leptons','real matrices',r'180$^\circ$',r'211(33)$^\circ$','S'),
('M1','two Majorana phases','real matrices, one sign','0, 0','not measured','S'),
('rho',r'dark energy, $\rho_\Lambda^{1/4}$ (meV)',r'$\rho_\Lambda=k\,e^{-1/k}\bar M_{\rm Pl}^4$,  $k=\delta^2/\sqrt{8}$','2.24','2.24(2)','R')]
R['v']=dict(R['v'],c=174.9,m=174.10,et=.125,ed=0.)        # vclock.py
T=[(k,a,b,c if k in('theta','dCP','M1','v') else num(k)+(r'$^\circ$' if k=='gamma' else ''),m,src) for k,a,b,c,m,src in T]
GAP={'mH':.0,'m_t':.35,'Vus':.35,'m1':.35,'rho':.35}
TQ='#2a6f78'
def mark(A,x,y,src,rx,ry):      # full: structure ; half: matrix fixed by other data ; empty: read off ; diamond: put in
    from matplotlib.patches import Ellipse
    if src=='P': A.plot([x],[y],'D',ms=3.3,mfc='white',mec=GR,mew=.9,zorder=4); return
    A.add_patch(Ellipse((x,y),2*rx,2*ry,fc=TQ if src=='S' else 'white',ec=TQ,lw=.8,zorder=4))
    if src=='M': t=np.linspace(np.pi/2,3*np.pi/2,30); A.fill(x+rx*np.cos(t),y+ry*np.sin(t),color=TQ,lw=0,zorder=5)
if __name__=='__main__':
    H=6.16; HA=5.28; fig=plt.figure(figsize=(7.05,H)); A=fig.add_axes([0,1-HA/H,1,HA/H]); A.set_xlim(0,1); A.axis('off')
    y=0; Y={}
    for t in T: y-=GAP.get(t[0],0); y-=1; Y[t[0]]=y
    ymin=y-1.15; A.set_ylim(ymin,1.0); ry=.29; rx=ry*HA/(1-ymin)/7.05
    X0,X1=.795,.988; lo,hi=.80,1.20; X=lambda q:X0+(q-lo)/(hi-lo)*(X1-X0)
    for a,b,c in((.030,'(a)  parameter','left'),(.285,'rule, or short description (masses at $v_R$)','left'),(.668,'computed','right'),(.681,'measured','left'),((X0+X1)/2,'computed / measured','center')): A.text(a,.25,b,ha=c,va='center',fontsize=7.4,color=GR,style='italic')
    for q in(.9,1,1.1): A.plot([X(q)]*2,[ymin+.95,-.35],color='#9aa3ad' if q==1 else '#dfe3e7',lw=.8 if q==1 else .6,zorder=0)
    for q,s in((.8,'0.8'),(.9,'0.9'),(1,'1'),(1.1,'1.1'),(1.2,'1.2')): A.text(X(q),ymin+.45,s,ha='center',va='center',fontsize=6.6,color=GR)
    n=0
    for k,a,b,c,m,src in T:
        y=Y[k]; n+=1; lab=str(n) if k!='M1' else '27\u201328'; lab='29' if k=='rho' else lab
        bad=k in('m_d','s23'); col='#b2460a' if bad else INK
        A.text(.0262,y,lab,ha='right',va='center',fontsize=5.3 if len(lab)<4 else 4.2,color='#9aa3ad'); mark(A,.270,y,src,rx,ry)
        A.text(.030,y,a,va='center',fontsize=7.6,color=col); A.text(.285,y,b,va='center',fontsize=7.3,color='#3c4754'); A.text(.668,y,c,va='center',ha='right',fontsize=7.6,color=col,weight='bold'); A.text(.681,y,m,va='center',fontsize=7.4,color='#3c4754')
        r=R[k]
        if not r['m']: continue
        q=r['c']/r['m']
        c0=OR if bad else BL
        if r['et']>0: A.plot([X(max(q-r['et'],lo)),X(min(q+r['et'],hi))],[y,y],color='#f6cdb4' if bad else PALE,lw=3.8,solid_capstyle='butt',zorder=1)
        e=r['ed']*q; A.plot([X(max(q-e,lo)),X(min(q+e,hi))],[y,y],color=c0,lw=1,zorder=2); A.plot([X(q)],[y],'o',ms=3.6,color=c0,zorder=3)
    for k in('m_t','Vus','m1','rho'): A.plot([.006,.994],[Y[k]+.68]*2,color='#e3e6ea',lw=.6)
    A.plot([.006,.994],[-.35]*2,color='#9aa3ad',lw=.7)
    # (b) one matrix, measured twice
    import data as D
    J2=json.load(open('kdata.json')); o=J2['neutrinos']['obs']; Cq=dict(md=.0155,ms=.0133,mb=.0072); hb=(H-HA)/H
    fig.patches.append(plt.Rectangle((.006,0),.988,hb*.985,transform=fig.transFigure,fc='#f4f7f9',ec='none',zorder=-5))
    fig.text(.030,hb*.80,'(b)  one matrix, measured twice',fontsize=7.9,color=INK,va='center',weight='bold'); fig.text(.030,hb*.545,'Its five numbers are fixed by $e$, $\\mu$, $\\tau$ and the',fontsize=7.3,color='#3c4754',va='center'); fig.text(.030,hb*.355,'neutrinos alone. Then it gives the quarks:',fontsize=7.3,color='#3c4754',va='center'); fig.text(.030,hb*.145,'six numbers $\\chi^2=2.3$, only $m_d$ fails',fontsize=7.3,color='#3c4754',va='center')
    B=fig.add_axes([.385,hb*.07,.60,hb*.70]); L=[('Vus',r'$|V_{us}|$'),('Vcb',r'$|V_{cb}|$'),('Vub',r'$|V_{ub}|$'),('gamma',r'$\gamma$'),('mb',r'$m_b$'),('ms',r'$m_s$'),('md',r'$m_d$')]
    B.axhline(1,color='#9aa3ad',lw=.8,zorder=0)
    for i,(k,n_) in enumerate(L):
        v,l_,h_=o[k]; m,e=(D.CKM[k][0],D.CKM[k][1]/D.CKM[k][0]) if k in D.CKM else (1.,Cq[k]); bad=k=='md'; c=OR if bad else BL
        B.plot([i,i],[1-e,1+e],color='#d3dae0',lw=7,solid_capstyle='butt',zorder=1); B.plot([i,i],[l_/m,h_/m],color=c,lw=1.3,zorder=2); B.plot([i],[v/m],'o',ms=3.9,color=c,zorder=3)
        B.text(i,1.108,n_,fontsize=7.8,color='#b2460a' if bad else INK,ha='center',va='center')
    B.set_xlim(-.5,6.6); B.set_ylim(.925,1.085); B.set_yticks([.95,1,1.05]); B.set_yticklabels(['0.95','1','1.05'],fontsize=6.4); B.tick_params(axis='y',length=2,pad=1.5); B.set_xticks([]); B.spines['bottom'].set_visible(False); B.patch.set_alpha(0); B.set_ylabel('computed /\nmeasured',fontsize=6.3,color=GR,style='italic',labelpad=2)
    fig.savefig('fig1.pdf'); fig.savefig('fig1.png',dpi=190)
    print({s:sum((2 if t[0]=='M1' else 1) for t in T if t[5]==s) for s in 'SMRP'})
