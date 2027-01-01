"""Figure: one level above the tensor (Sec. 8). (a) the sixteen numbers of a frame and the 4 x 4 places of matter, (b) the three lengths as diagonal, edge and shadow of a cube, (c) how many dark tens the data count (numbers from darkcount.py, darkcount96.py)."""
from style import *; import numpy as np, re
from matplotlib.patches import Rectangle
TE='#1c7c72'; PB='#9cc3ee'
fig=plt.figure(figsize=(7.05,2.22))
# a
A=fig.add_axes([.012,.01,.475,.95]); A.set_xlim(0,11.3); A.set_ylim(0,4.92); A.axis('off'); s=.82; x0,y0=.15,1.02
for i in range(4):
    for j in range(4):
        c=TE if i==j else BL if j>i else OR; A.add_patch(Rectangle((x0+j*s,y0+(3-i)*s),s*.90,s*.90,fc=c,ec='none',alpha=1 if i==j else .85 if j>i else .80))
A.text(x0+2*s,y0+4*s+.12,'a frame: 4 $\\times$ 4 numbers',ha='center',va='bottom',fontsize=8,color=INK); D1,D2='#1a5fae','#b2460a'
for y,t,c in((.78,'4 lengths: weak lines',TE),(.49,'6 angles: coloured lines',BL),(.20,'6 hidden turns: families',OR)): A.add_patch(Rectangle((x0,y-.085),.19,.19,fc=c,ec='none')); A.text(x0+.30,y,t,fontsize=7.2,color='#3c4754',va='center')
# matter: a row for each axis that shows (three colours and the lepton), a column for each hidden one (three families and an empty place), eight states in each place
bx=5.62; w=1.22
A.text(bx+2*w+.05,y0+4*s+.12,'matter: 4 $\\times$ 4 places for 8 states',ha='center',va='bottom',fontsize=8,color=INK)
for a in range(4):
    for r in range(4):
        X,Y=bx+a*(w+.08),y0+(3-r)*s; e=a==3; A.add_patch(Rectangle((X,Y),w,s*.90,fc='white' if e else '#dfeaf8' if r<3 else '#eceff3',ec='#b6bfc8' if e else 'none',lw=.6,ls=(0,(3,2)) if e else '-'))
        for u in range(2):
            for q in range(4): A.plot([X+.20+q*(w-.40)/3],[Y+.21+u*.32],'o',ms=2.9,mfc='none' if e else '#2c4a6e',mec='#9aa4ae' if e else '#2c4a6e',mew=.6)
    A.text(bx+a*(w+.08)+w/2,.78,('$1/\\delta$','1','$\\delta$','0')[a],ha='center',va='center',fontsize=8,color=D2 if a<3 else GR)
A.text(bx-.16,y0+2.5*s-.04,'three\ncolours\n(space)',ha='right',va='center',fontsize=7.2,color=D1,linespacing=1.05); A.text(bx-.16,y0+.5*s-.04,'lepton\n(time)',ha='right',va='center',fontsize=7.2,color=D1,linespacing=1.05); A.text(bx-.16,.78,'length',ha='right',va='center',fontsize=7.2,color=D2)
A.text(bx+1.5*w+.08,.33,'families: 3 $\\times$ 32 = 96',ha='center',va='center',fontsize=7.6,color=D2,weight='bold'); A.text(bx+3.5*w+.24,.33,'empty',ha='center',va='center',fontsize=7.2,color=GR)
# b cube
B=fig.add_axes([.500,.01,.245,.95]); B.set_xlim(-.28,2.02); B.set_ylim(-.62,1.88); B.axis('off'); B.set_aspect('equal')
P=lambda v:np.array([v[0]+.46*v[1],v[2]+.30*v[1]]); V=np.array([[i,j,k] for i in(0,1) for j in(0,1) for k in(0,1)],float)
for a in range(8):
    for b in range(a+1,8):
        if abs(V[a]-V[b]).sum()==1: q=np.array([P(V[a]),P(V[b])]); hid=(V[a]==[0,1,0]).all() or (V[b]==[0,1,0]).all(); B.plot(q[:,0],q[:,1],color='#aab3bd',lw=.8,ls=(0,(3,2)) if hid else '-',zorder=1)
d=np.array([P([0,0,0]),P([1,1,1])]); B.plot(d[:,0],d[:,1],color=OR,lw=1.7,zorder=3); e=np.array([P([0,0,0]),P([1,0,0])]); B.plot(e[:,0],e[:,1],color=BL,lw=2.2,zorder=4,solid_capstyle='butt')
f=np.array([1,1,1])/3.; sh=np.array([P([0,0,0]),P(f)]); off=np.array([-.045,.045]); B.plot(sh[:,0],sh[:,1],color=TE,lw=4.2,zorder=2.5,solid_capstyle='butt'); q=np.array([P([1,0,0]),P(f)]); B.plot(q[:,0],q[:,1],color=TE,lw=.9,ls=(0,(1.5,1.5)),zorder=3)
B.text(1.04,1.06,'$\\sqrt{N}$',fontsize=10,color='#b2460a',ha='right',va='bottom'); B.text(.52,-.05,'1',fontsize=9.5,color='#1a5fae',ha='center',va='top'); B.text(.135,.43,'$1/\\sqrt{N}$',fontsize=8.6,color=TE,ha='center',va='bottom')
B.text(.87,1.52,'$N$ phases locked together',ha='center',va='bottom',fontsize=8,color=INK); B.text(.87,-.33,'$N=96$: 9.80, 1, 0.102',ha='center',va='center',fontsize=7.6,color='#3c4754'); B.text(.87,-.53,'(the data: 9.794(8))',ha='center',va='center',fontsize=7.2,color=GR)
# c dark tens
t=open('results/darkcount.txt').read(); u=open('results/darkcount96.txt').read(); a=re.search(r'three forces: n = ([\d.]+)\((\d+)\)',t); b=re.search(r'dark tens ([\d.]+)\((\d+)\)',u); D=[('three forces',float(a.group(1)),int(a.group(2))/100),('masses, if 8\nis a count',float(b.group(1)),int(b.group(2))/100)]
C=fig.add_axes([.805,.215,.185,.66]); C.axvline(1,color=OR,lw=1.5,zorder=1)
for n in(0,2): C.axvline(n,color='#aab3bd',lw=.9,ls=(0,(4,2)),zorder=1)
for i,(n,x,dx) in enumerate(D): y=1.55-i*1.0; C.plot([x-dx,x+dx],[y,y],color=BL,lw=1.6,zorder=3); C.plot([x],[y],'o',ms=4.6,color=BL,zorder=4); C.text(1.08 if i==0 else 1.27,y+.10,'%.2f(%.0f)'%(x,100*dx),fontsize=7.4,color='#3c4754',va='bottom'); C.text(.93,y+.12,n,fontsize=7.2,color='#3c4754',va='bottom',ha='right',linespacing=1.0,bbox=dict(fc='white',ec='none',pad=.8),zorder=2)
C.set_xlim(-.3,2.3); C.set_ylim(0,2.1); C.set_yticks([]); C.spines['left'].set_visible(False); C.set_xticks([0,1,2]); C.set_xlabel('dark tens that the data count',fontsize=7.6)
for x,l in((.006,'(a)'),(.497,'(b)'),(.778,'(c)')): fig.text(x,.965,l,fontsize=8.5,color=INK,va='center')
fig.savefig('fig_level.pdf'); fig.savefig('fig_level.png',dpi=200)
