"""Small field pictures for page 1, as TikZ code. Every picture is centred at (0,0), about 1.5 cm wide and 1.4 cm high; y points down as in poster.py."""
import math
def P(pts): return '--'.join('(%.3f,%.3f)'%p for p in pts)
def gravity(c):      # a net that is pulled towards a mass
    f=lambda x,y:(lambda q:(x*(1-q),y*(1-q)))(.55*math.exp(-(x*x+y*y)/.16)); o=[]
    for i in range(-3,4):
        t=i*.2; o.append(r'\draw[%s,line width=.55pt] %s;'%(c,P([f(-.62+1.24*k/40,t) for k in range(41)]))); o.append(r'\draw[%s,line width=.55pt] %s;'%(c,P([f(t,-.62+1.24*k/40) for k in range(41)])))
    return o+[r'\fill[%s] (0,0) circle (.075);'%c]
PL=[(-.50,-.36),(0,-.36),(.50,-.36),(-.26,.34),(.26,.34)]
def cross(x,y,a,c,w=1.1,r=.185,st=''): return [r'\draw[%s,line width=%.1fpt%s] (%.3f,%.3f)--(%.3f,%.3f);'%(c,w,st,x-r*math.cos(b),y-r*math.sin(b),x+r*math.cos(b),y+r*math.sin(b)) for b in(a,a+math.pi/2)]
def forces(c):       # ten lines as five planes, joined by one connection
    o=[r'\draw[%s!45,line width=.5pt] (%.3f,%.3f)--(%.3f,%.3f);'%(c,*PL[i],*PL[j]) for i in range(5) for j in range(i)]
    for x,y in PL: o.append(r'\fill[white] (%.3f,%.3f) circle (.225);\draw[%s,line width=.5pt] (%.3f,%.3f) circle (.225);'%(x,y,c,x,y)); o+=cross(x,y,.0,c)
    return o
def twist(c):        # three planes turned by one small angle, two not
    o=[]; a=-.30
    for i,(x,y) in enumerate(PL):
        g=c if i<3 else 'gry!70'; o.append(r'\draw[%s,line width=.5pt] (%.3f,%.3f) circle (.225);'%(g,x,y))
        if i<3: o+=cross(x,y,0,'gry!80',.6,.185,',densely dotted'); o+=cross(x,y,a,c,1.2); o.append(r'\draw[dcol,line width=.9pt] %s;'%P([(x+.145*math.cos(a*k/8),y+.145*math.sin(a*k/8)) for k in range(9)]))
        else: o+=cross(x,y,0,g,.9)
    return o
def higgs(c):        # left and right, mirror images
    o=[r'\draw[gry,line width=.7pt,densely dashed] (0,-.66)--(0,.66);']
    for s in(-1,1):
        q=[(s*(.40+(.10+.0011*t)*math.cos(math.radians(t))),(.10+.0011*t)*1.15*math.sin(math.radians(t))) for t in range(-60,265,6)]; o.append(r'\draw[%s,line width=1.3pt,-{Stealth[length=4.2pt,width=4pt]}] %s;'%(c,P(q)))
    return o+[r'\node[font=\sffamily\fontsize{6.4}{7}\selectfont,text=%s] at (-.40,.62) {left};\node[font=\sffamily\fontsize{6.4}{7}\selectfont,text=%s] at (.42,.62) {right};'%(c,c)]
def families(c):     # waves with two, one and no turn around a line
    o=[]
    for x,m in((-.68,2),(0,1),(.68,0)):
        o.append(r'\fill[%s] (%.3f,-.10) circle (.045);'%(c,x))
        for k in range(8):
            f=2*math.pi*k/8; X,Y=x+.235*math.cos(f),-.10+.235*math.sin(f); b=m*f; l=.085
            o.append(r'\draw[%s,line width=.75pt,-{Stealth[length=2.3pt,width=2.3pt]}] (%.3f,%.3f)--(%.3f,%.3f);'%(c,X-l*math.cos(b),Y-l*math.sin(b),X+l*math.cos(b),Y+l*math.sin(b)))
        o.append(r'\node[font=\sffamily\fontsize{7.4}{8}\selectfont,text=%s] at (%.3f,.47) {%d};'%(c,x,m))
    return o
def core(c):         # the more a wave turns, the less of it reaches the core
    X=lambda r:-.58+1.2*r; Y=lambda a:.46-.98*a; o=[r'\fill[dcol!14] (%.3f,%.3f) rectangle (%.3f,%.3f);'%(X(0),Y(1.05),X(.24),Y(0)),r'\draw[gry,line width=.6pt] (%.3f,%.3f)--(%.3f,%.3f)--(%.3f,%.3f);'%(X(0),Y(1.05),X(0),Y(0),X(1.03),Y(0))]
    for m,w in((0,1.3),(1,1.3),(2,1.3)): o.append(r'\draw[%s,line width=%.1fpt] %s;'%(c,w,P([(X(k/30),Y((k/30)**m*.94)) for k in range(31)])))
    for m,x,y in((0,.62,.83),(1,.44,.57),(2,.74,.36)): o.append(r'\node[font=\sffamily\fontsize{6.4}{7}\selectfont,text=%s] at (%.3f,%.3f) {%d};'%(c,X(x),Y(y),m))
    return o+[r'\draw[dcol,line width=.9pt] (%.3f,%.3f)--(%.3f,%.3f);'%(X(.24),Y(1.05),X(.24),Y(0)),r'\node[font=\fontsize{8}{8}\selectfont,text=dcol] at (%.3f,%.3f) {$\delta$};'%(X(.24),Y(-.15))]
def partner(c):      # a line that is stretched and twisted
    o=[]; f=lambda x,s:(x,s*.20*math.cos(2*math.pi*1.25*(x+.50)))
    for k in range(21): x=-.50+k*.05; o.append(r'\draw[%s!45,line width=.6pt] (%.3f,%.3f)--(%.3f,%.3f);'%(c,*f(x,1),*f(x,-1)))
    for s in(1,-1): o.append(r'\draw[%s,line width=1.2pt] %s;'%(c,P([f(-.50+k/80,s) for k in range(81)])))
    for s in(1,-1): o.append(r'\draw[dcol,line width=1.3pt,-{Stealth[length=4.4pt,width=4.2pt]}] (%.3f,0)--(%.3f,0);'%(s*.56,s*.84))
    return o+[r'\draw[%s,line width=1.pt] (%.3f,-.25)--(%.3f,.25);'%(c,s*.50,s*.50) for s in(1,-1)]
def put(x,y,code): return [r'\begin{scope}[shift={(%.3f,%.3f)}]'%(x,y)]+code+[r'\end{scope}']
