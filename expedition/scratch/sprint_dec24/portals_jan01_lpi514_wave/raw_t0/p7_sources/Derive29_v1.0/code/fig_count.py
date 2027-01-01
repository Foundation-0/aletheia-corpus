"""Figure 6: is the last number a count?"""
from style import *; import numpy as np, math, io, contextlib
with contextlib.redirect_stdout(io.StringIO()): import count; from count import *
fig=plt.figure(figsize=(7.05,2.55)); g=reply.groups
# a : 1/delta^2 from four groups of data, and the counts of particles
A=fig.add_axes([.150,.165,.475,.70]); L=[('forces, Higgs mass',lambda q:q['forces']+q['mH']),('nine masses',lambda q:q['masses']),('neutrinos',lambda q:q['angles']+q['split']),('quark mixing',lambda q:q['ckm']),('all 22',lambda q:sum(q.values()))]
for n,t,ha,dx in((90,'90: no right-\nhanded neutrinos','right',1.2),(96,'96 = 3 $\\cdot$ 16 $\\cdot$ 2','left',-1.6),(120,'120: with\n24 force carriers','right',.9),(128,'128: four\nfamilies','center',0)):
    A.axvline(n,color=OR if n==96 else '#aab3bd',lw=1.5 if n==96 else .9,ls='-' if n==96 else (0,(4,2)),zorder=1); A.text(n+dx,5.42,t,fontsize=6.9,color='#b2460a' if n==96 else GR,ha=ha,va='bottom',linespacing=1.1,weight='bold' if n==96 else 'normal')
yl=[]
for i,(n,f) in enumerate(L):
    a=groupN(lambda r:f(g(r))); y=4.7-i; last=n=='all 22'; A.plot([a[0]-a[1],a[0]+a[1]],[y,y],color=BL if not last else INK,lw=1.5,zorder=3); A.plot([a[0]],[y],'o',ms=4.4,color=BL if not last else INK,zorder=4); A.text(a[0]+max(a[1],.3)+.9,y,('%.1f(%.1f)'%(a[0],a[1]) if a[1]>=1 else '%.1f(%.0f)'%(a[0],10*a[1]) if not last else '%.2f(%.0f)'%(a[0],100*a[1])),fontsize=7.4,color='#3c4754',va='center'); yl.append(y)
A.set_yticks(yl); A.set_yticklabels([n for n,_ in L]); A.tick_params(axis='y',length=0); A.get_yticklabels()[-1].set_fontweight('bold'); A.set_ylim(.1,5.35); A.set_xlim(79,133); A.set_xticks([80,90,100,110,120,130]); A.set_xlabel('$1/\\delta^2$',fontsize=8); A.spines['left'].set_visible(False); fig.text(.012,.945,'(a)',fontsize=8.5,color=INK,va='center')
# b : the factor in front of the dark energy against 1/delta^2
B=fig.add_axes([.705,.165,.275,.70]); q=np.linspace(95.2,96.8,100); f=lambda n,t:(t/rho4(math.sqrt(n)))**4
B.axvspan(95.92-.16,95.92+.16,color='#e4e8ec',lw=0,zorder=0); B.fill_between(q,[f(n,2.22) for n in q],[f(n,2.26) for n in q],color='#bcd6f6',lw=0,zorder=1); B.plot(q,[f(n,2.24) for n in q],color=BL,lw=1.1,zorder=2); B.axvline(96,color=OR,lw=1.5,zorder=1); B.axvline(R60**2,color=GR,lw=.9,ls=(0,(3,2)),zorder=1)
for c in(1.,(4/math.pi)**2): B.plot([rgap(2.24,c)**2],[c],'o',ms=4.6,color=OR,zorder=5)
B.text(95.74,1.03,'smooth\nline: 1',fontsize=7.0,color='#3c4754',ha='right',va='center',linespacing=1.05); B.text(95.90,1.95,'grains:\n$(4/\\pi)^2$',fontsize=7.0,color='#3c4754',ha='right',va='center',linespacing=1.05); B.text(R60**2+.035,.36,'60$^\\circ$',fontsize=7.2,color=GR,va='center')
B.set_yscale('log'); B.set_ylim(.28,4.4); B.set_xlim(95.2,96.8); B.set_xticks([95.5,96,96.5]); B.set_yticks([.5,1,2,4]); B.set_yticklabels(['$\\frac{1}{2}$','1','2','4']); B.minorticks_off(); B.set_xlabel('$1/\\delta^2$',fontsize=8); B.set_ylabel('factor $C_\\Lambda$ that fits',fontsize=7.6); fig.text(.645,.945,'(b)',fontsize=8.5,color=INK,va='center')
fig.savefig('fig_count.pdf'); fig.savefig('fig_count.png',dpi=200)
