"""Figure 2: the field in six pictures."""
from style import *; import numpy as np, math
from matplotlib.patches import Ellipse, Circle, FancyArrowPatch, Arc
TQ='#2a6f78'; STK='#50606f'; PALE='#e6ecf2'; WARM='#f6cdb4'
fig=plt.figure(figsize=(7.05,3.95)); W,H=7.05,3.95
def ax(i,j,t):
    w,h=2.28,1.72; x=.05+i*(w+.06); y=H-.22-(j+1)*h-j*.24; A=fig.add_axes([x/W,y/H,w/W,h/H]); A.axis('off'); A.set_xlim(0,w); A.set_ylim(0,h); A.set_aspect('equal'); fig.text(x/W+.006,(y+h+.045)/H,t,fontsize=8.2,color=INK,va='bottom'); return A
def stick(A,x,y,a,l=.085,c=STK,lw=1.5): A.plot([x-l*math.cos(a),x+l*math.cos(a)],[y-l*math.sin(a),y+l*math.sin(a)],color=c,lw=lw,solid_capstyle='round')
# a order
A=ax(0,0,'(a) order: a tensor at every point'); rng=np.random.default_rng(2)
for i in range(6):
    for j in range(5): stick(A,.13+i*.185,.20+j*.30,math.pi/2+.16*math.sin(i*.9+j*.7)+.05*rng.normal(),.095)
E=Ellipse((1.72,.88),.30,1.12,fc='#cfe0f5',ec=BL,lw=1.1); A.add_patch(E); A.plot([1.72]*2,[.32,1.44],color=BL,lw=1); A.plot([1.57,1.87],[.88]*2,color=OR,lw=1.1)
A.text(1.78,1.52,'long axis: 1',fontsize=7,color=BL,ha='center',va='bottom'); A.text(1.91,.88,'short\naxes: '+r'$\varepsilon$',fontsize=7,color='#b2460a',va='center',linespacing=.95); A.text(1.72,.20,r'axis of time: $g$',fontsize=7,color=GR,ha='center',va='center')
# b charge
A=ax(1,0,'(b) charge: the axis covers the sphere'); c=(1.14,.86); A.add_patch(Circle(c,.20,fc=WARM,ec='none'))
for R,n in((.34,10),(.56,16),(.77,22)):
    for q in range(n): a=2*math.pi*(q+.5)/n; stick(A,c[0]+R*math.cos(a),c[1]+R*math.sin(a),a,.078)
A.text(c[0],c[1],'core',fontsize=6.6,color='#8a3a0a',ha='center',va='center'); 
# c line
A=ax(2,0,'(c) line: half a turn around it'); c=(1.14,.86); A.add_patch(Circle(c,.15,fc=WARM,ec='none'))
for x in np.arange(.12,2.2,.20):
    for y in np.arange(.10,1.68,.19):
        d=math.hypot(x-c[0],y-c[1])
        if d>.22: stick(A,x,y,.5*math.atan2(y-c[1],x-c[0]),.075)
# d twist
A=ax(0,1,'(d) twist: the quantum phase, a clock'); n=8
for i in range(n):
    x=.20+i*.265; a=i*math.pi/7; A.add_patch(Ellipse((x,1.02),.10,.25,angle=math.degrees(a)-90,fc='#cfe0f5',ec=BL,lw=.9)); A.plot([x-.125*math.cos(a),x+.125*math.cos(a)],[1.02-.125*math.sin(a),1.02+.125*math.sin(a)],color=OR,lw=1)
A.annotate('',(2.22,.62),(.08,.62),arrowprops=dict(arrowstyle='-|>',color=GR,lw=.8,mutation_scale=7,shrinkA=0,shrinkB=0)); A.text(1.14,.49,'time',fontsize=7,color=GR,ha='center',va='center'); A.text(1.14,.22,r'at rest: $\omega=mc^2/\hbar$',fontsize=7.6,color=INK,ha='center',va='center')
# e ten lines
A=ax(1,1,'(e) ten lines: 45 turns, all forces')
def plane(x,y,col,turn):
    A.add_patch(Circle((x,y),.235,fc='none',ec='#c3ccd6',lw=.8)); t=math.radians(24) if turn else 0
    for b in(0,math.pi/2):
        if turn: A.plot([x-.235*math.cos(b),x+.235*math.cos(b)],[y-.235*math.sin(b),y+.235*math.sin(b)],color='#c3ccd6',lw=.8)
        A.plot([x-.235*math.cos(b+t),x+.235*math.cos(b+t)],[y-.235*math.sin(b+t),y+.235*math.sin(b+t)],color=col,lw=1.5)
    if turn: A.add_patch(Arc((x,y),.34,.34,theta1=0,theta2=24,color=col,lw=.9)); A.text(x+.262,y+.075,r'$x$',fontsize=7,color='#b2460a',va='center')
for x in(.72,1.50): plane(x,1.22,TQ,False)
for x in(.40,1.11,1.82): plane(x,.47,OR,True)
A.text(1.11,1.60,'4 lines: weak forces, left and right',fontsize=7,color=TQ,ha='center',va='center'); A.text(1.11,.10,r'6 lines: colour and $B{-}L$, turned by $x$',fontsize=7,color='#b2460a',ha='center',va='center')
# f families
A=ax(2,1,'(f) three waves, three families'); x0,y0,w,h=.28,.34,1.72,1.18; z=np.linspace(0,1,100); A.add_patch(plt.Rectangle((x0,y0),.1022*w,h,fc=WARM,ec='none'))
for m,col,t,ty in((0,OR,'0 turns: '+r'$\tau,b,t$',1.0),(1,BL,'1 turn: '+r'$\mu,s,c$',.62),(2,TQ,'2 turns: '+r'$e,d,u$',.30)):
    A.plot(x0+z*w*.93,y0+h*z**m*(.97 if m else 1),color=col,lw=1.6)
A.text(x0+.30*w,y0+h*1.0-.10,'0 turns: '+r'$\tau,b,t$',fontsize=7.2,color='#b2460a',va='center'); A.text(x0+.29*w,y0+.50*h,'1 turn: '+r'$\mu,s,c$',fontsize=7.2,color=BL,va='center',ha='center',rotation=36.5,rotation_mode='anchor'); A.text(x0+.60*w,y0+.16*h,'2 turns: '+r'$e,d,u$',fontsize=7.2,color=TQ,va='center')
A.plot([x0,x0],[y0,y0+h],color='#8a8a8a',lw=.7); A.plot([x0,x0+w],[y0,y0],color='#8a8a8a',lw=.7); A.text(x0+.05*w,y0-.10,'core',fontsize=6.6,color='#8a3a0a',ha='center',va='center'); A.text(x0+w,y0-.10,'distance from a line',fontsize=7,color=GR,ha='right',va='center'); A.text(x0-.09,y0+h/2,'wave',fontsize=7,color=GR,ha='center',va='center',rotation=90)
fig.savefig('fig_field.pdf'); fig.savefig('fig_field.png',dpi=190)
