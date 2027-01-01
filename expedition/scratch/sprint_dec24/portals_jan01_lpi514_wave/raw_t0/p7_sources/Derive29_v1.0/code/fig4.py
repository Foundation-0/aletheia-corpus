"""Figure 4: (a) one length and where it enters; (b) three families as three vectors of a plane."""
from style import *; import numpy as np; from gram import W_of; from model import Kof
import math
r=9.7892; W=W_of(Kof(r))
fig=plt.figure(figsize=(7.05,1.95)); A=fig.add_axes([.01,.02,.60,.90]); A.axis('off'); A.set_xlim(0,10); A.set_ylim(0,4.3)
fig.text(.01,.895,r'(a) one length, $\delta=0.10215$, and where it enters',fontsize=8.5,color=INK,va='center')
rows=[(r'$1/\delta$',9.7892,r'mean square of all lengths: strength of the three forces'),(r'$1$',1.,r'unit: Planck length'),(r'$\delta$',.10215,r'its square: twist $k=\delta^2/\sqrt{8}$, heavy masses, dark energy'),(r'$0$',0,r'free end: a wave that hardly touches matter (dark?)')]
L=lambda q:2.05*(math.log10(q)+2)/3.0
for i,(a,q,t) in enumerate(rows):
    y=3.25-.78*i; A.text(.55,y,a,ha='right',va='center',fontsize=9,color=INK)
    if q: A.plot([.75,.75+L(q)],[y,y],color=[OR,GR,BL][i],lw=5,solid_capstyle='butt')
    else: A.plot([.75],[y],'o',ms=3.5,mfc='white',mec=GR)
    A.text(2.98,y,t,fontsize=7.6,va='center',color='#3c4754')
A.text(.75,.35,'length of the bar: logarithmic',fontsize=6.3,color='#9aa3ad',va='center')
B=fig.add_axes([.645,.02,.35,.90]); B.axis('off'); B.set_aspect('equal'); B.set_xlim(-.35,4.35); B.set_ylim(-.45,1.9)
fig.text(.645,.895,r'(b) $K+\frac{1}{2}=W^TW$: three families, three arrows',fontsize=8.5,color=INK,va='center')
for w,c,n,dx,dy,h in zip(W.T,(BL,GR,OR),(r'1',r'2',r'3'),(.08,.08,-.02),(-.02,.05,.13),('left','left','center')):
    B.annotate('',(w[0],w[1]),(0,0),arrowprops=dict(arrowstyle='-|>',color=c,lw=1.7,mutation_scale=9,shrinkA=0,shrinkB=0)); B.text(w[0]+dx,w[1]+dy,n,fontsize=8.5,color=c,va='center',ha=h,weight='bold')
B.plot([0,W[0,2]],[W[1,2]]*2,color='#9aa3ad',lw=.6,ls=(0,(2,2))); B.text(-.05,W[1,2],r'$1/\sqrt{2}$',fontsize=6.8,color=GR,ha='right',va='center'); B.plot([0],[0],'o',ms=2.5,color=INK)
B.text(2.25,-.30,r'products: $1{\cdot}3=b$, $2{\cdot}3=2b$, $1{\cdot}2=\frac{1}{2}b/\delta$',fontsize=7.2,color='#3c4754',ha='center',va='center')
fig.savefig('fig4.pdf'); fig.savefig('fig4.png',dpi=200)
