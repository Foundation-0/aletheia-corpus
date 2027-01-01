"""Figure 3: the five numbers of the matrix from two sets of data, and the same as values of three waves at two ends.  (What the quarks get from it is Fig. 1b.)"""
from style import *; import json, numpy as np, math
import data as D, running as RN
J=json.load(open('kdata.json')); x0=np.array(J['simple']); TQ='#2a6f78'
fig=plt.figure(figsize=(7.05,2.35))
# a : five numbers
A=fig.add_axes([.115,.165,.40,.69]); nm=[r'$W$',r'$H$',r'$c_1$',r'$c_3$',r'$s_2$']; sm=[r'$1+1/\delta$',r'$\frac{1}{2}$',r'$\frac{2}{3}$',r'$2\delta$',r'$\frac{3}{2}$']
fig.text(.008,.945,r'(a) five numbers of $K$, over their simple values',fontsize=8.5,color=INK,va='center')
A.axvline(1,color='#9aa3ad',lw=.8,zorder=0)
for i in range(5):
    y=-i
    for k,c,d,m in(('neutrinos',TQ,.24,'s'),('quarks',OR,0,'D'),('all',BL,-.24,'o')):
        q=J[k]['x'][i]/x0[i]; e=J[k]['s'][i]/x0[i]; A.plot([q-e,q+e],[y+d]*2,color=c,lw=1.1); A.plot([q],[y+d],m,ms=3.6 if m!='D' else 3.3,color=c)
A.set_yticks([-i for i in range(5)]); A.set_yticklabels([a+' : '+b for a,b in zip(nm,sm)],fontsize=8.3); A.tick_params(axis='y',length=0); A.set_xlim(.84,1.14); A.set_ylim(-4.55,.75); A.spines['left'].set_visible(False); A.set_xlabel('measured / simple value')
for k,(t,c,m) in enumerate((('leptons + neutrinos',TQ,'s'),('leptons + quarks',OR,'D'),('all',BL,'o'))): A.plot([1.062],[-.98-.36*k],m,ms=3.4,color=c,clip_on=False); A.text(1.069,-.98-.36*k,t,fontsize=7.2,color='#3c4754',va='center')
# b : three arrows
C=fig.add_axes([.62,.02,.37,.88]); C.axis('off'); C.set_aspect('equal'); C.set_xlim(-.45,3.75); C.set_ylim(-1.15,2.15); fig.text(.62,.945,r'(b) three waves, values at two ends',fontsize=8.5,color=INK,va='center')
def arr(q): W,H,c1,c3,s2=q; a=math.sqrt(W); h=math.sqrt(H); return np.array([[a*c1,0],[a,h*s2],[a*c3,h]])
Q=arr(J['all']['x']); S=arr(x0); rng=np.random.default_rng(0); Z=np.array([arr(q) for q in rng.multivariate_normal(J['all']['x'],J['all']['C'],4000)])
for i,(c,n,dx,dy) in enumerate(((TQ,'1',.10,-.02),(BL,'2',.10,.05),(OR,'3',-.02,.17))):
    C.annotate('',S[i],(0,0),arrowprops=dict(arrowstyle='-|>',color=c,lw=1.6,mutation_scale=9,shrinkA=0,shrinkB=0)); C.text(S[i,0]+dx,S[i,1]+dy,n,fontsize=9,color=c,weight='bold',va='center',ha='left' if i<2 else 'center')
    if i: z=Z[:,i]-Z[:,i].mean(0); w,v=np.linalg.eigh(np.cov(z.T)); t=np.linspace(0,2*math.pi,60); el=Q[i][:,None]+v@(1.52*np.sqrt(w)[:,None]*np.array([np.cos(t),np.sin(t)])); C.plot(el[0],el[1],color=INK,lw=.8,zorder=5)
    else: s=Z[:,0,0].std(); C.plot([Q[0,0]-1.52*s,Q[0,0]+1.52*s],[0,0],color=INK,lw=2.2,zorder=5)
C.plot([0],[0],'o',ms=2.6,color=INK); 
C.annotate('',(3.55,-.33),(0,-.33),arrowprops=dict(arrowstyle='-|>',color='#9aa3ad',lw=.7,mutation_scale=6,shrinkA=0,shrinkB=0)); C.text(1.75,-.56,r'at one end: $\sqrt{1+1/\delta}\;c$',fontsize=7.4,color='#3c4754',ha='center',va='center'); C.annotate('',(-.30,1.75),(-.30,0),arrowprops=dict(arrowstyle='-|>',color='#9aa3ad',lw=.7,mutation_scale=6,shrinkA=0,shrinkB=0)); C.text(-.16,1.72,r'at the other: $s/\sqrt{2}$',fontsize=7.4,color='#3c4754',ha='left',va='center'); C.text(1.65,-.98,'black: what the data allow (68 %)',fontsize=6.8,color=GR,ha='center',va='center')
fig.savefig('fig_matrix.pdf'); fig.savefig('fig_matrix.png',dpi=200)
