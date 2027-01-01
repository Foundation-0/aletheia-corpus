"""Figure 5: the best rate of a global twist, and the length of the eon against the one number."""
from style import *; import numpy as np, math, io, contextlib
with contextlib.redirect_stdout(io.StringIO()): from eon import *
TQ='#2a6f78'; fig=plt.figure(figsize=(7.05,2.25))
# a : action of a twist against its rate, in units of the best rate and of the energy density there
A=fig.add_axes([.085,.19,.345,.64]); x=np.linspace(0,1.62,400)[1:]; A.axhline(0,color='#c9d0d6',lw=.7,zorder=0)
A.plot(x,x*x*(2*np.log(x)-1),color=BL,lw=1.6); A.plot(x,x**4-2*x*x,color=TQ,lw=1.1,ls=(0,(4,2))); A.plot([1],[-1],'o',ms=4.6,color=OR,zorder=5)
A.annotate('',(1,-.97),(1,-.03),arrowprops=dict(arrowstyle='<|-|>',color=GR,lw=.8,mutation_scale=7,shrinkA=0,shrinkB=0)); A.text(.965,-.24,'energy density\n= dark energy',fontsize=6.9,color='#3c4754',va='center',ha='right'); A.text(1.0,-1.19,'best rate, held for the whole eon',fontsize=6.9,color='#b2460a',ha='center',va='center')
A.text(.05,.20,'stiffness falls with the\nlogarithm of the rate',fontsize=6.8,color=BL,va='center'); A.text(.05,-.93,'simplest form',fontsize=6.8,color=TQ,va='center')
A.set_xlim(0,1.62); A.set_ylim(-1.32,.42); A.set_yticks([-1,0]); A.set_xticks([0,.5,1,1.5]); A.set_xlabel('rate of the twist / best rate',fontsize=7.8); A.set_ylabel('action per volume and time',fontsize=7.4); fig.text(.012,.945,'(a) the best rate of a global twist',fontsize=8.5,color=INK,va='center')
# b : length of the eon against 1/delta^2
def eonlength(N,C=1.): return 6.582119569e-16/(math.sqrt((rho4(math.sqrt(N),C)*1e-3)**4/3)/(MPL*1e9))/3.15576e16
B=fig.add_axes([.585,.19,.395,.64]); q=np.linspace(86.5,103.5,80); B.axvspan(95.92-.16,95.92+.16,color='#dfe4e9',lw=0,zorder=0); B.fill_between(q,[eonlength(n,2.) for n in q],[eonlength(n,.8) for n in q],color='#bcd6f6',lw=0,zorder=1); B.plot(q,[eonlength(n) for n in q],color=BL,lw=1.2,zorder=2)
B.plot([86.5,R0**2],[eonlength(R0**2)]*2,color=GR,lw=.8,ls=(0,(4,2)),zorder=1); B.plot([R0**2],[eonlength(R0**2)],'o',ms=4.8,color=OR,zorder=5)
B.text(87,40,'our dark energy: 17.5 billion years',fontsize=6.9,color='#b2460a',va='bottom'); B.text(96.35,2.2e-4,'asked by the\nother 22 numbers',fontsize=6.8,color=GR,va='center',linespacing=1.15)
B.set_yscale('log'); B.set_xlim(86.5,103.5); B.set_ylim(3e-5,1e6); B.set_xticks([88,90,92,94,96,98,100,102]); B.set_yticks([1e-4,1e-2,1,1e2,1e4]); B.set_yticklabels(['$10^{5}$','$10^{7}$','$10^{9}$','$10^{11}$','$10^{13}$']); B.minorticks_off(); B.set_xlabel('$1/\\delta^2$',fontsize=8); B.set_ylabel('$1/H_\\Lambda$ in years',fontsize=7.6); fig.text(.515,.945,'(b) the length of the eon and $\\delta$: one number for the other',fontsize=8.5,color=INK,va='center')
fig.savefig('fig_eon.pdf'); fig.savefig('fig_eon.png',dpi=200)
