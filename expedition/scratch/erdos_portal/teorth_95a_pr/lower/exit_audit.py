from z3 import If
s, l, h1, j, w, z, c, u, v, y1, a1, p1, p2 =Reals('s l h1 j w z c u v y1 a1 p1 p2')
def phi(z):
    return If(Abs(z)-r<H-f-Abs(z),Abs(z)-r,H-f-Abs(z))
def outside(z, L, U):
    return Or(z<=L,z>=U)
D0=And(outside(x,-19,-17-r),outside(x,H-17-2*f,H-17-f))
Dm=Or(x< -H+21-f,x>=-H+17+2*f)
Dp=outside(x,H+21-f,H+17+2*f)
base=[l>=0,l<=j,j<=h1,h1<=2,e>17,e<17+f,phi(x)<e]
cover=[Or(e+h1<=19,D0),Or(e<=21-2*f+l,And(Dm,Dp))]
band=[x>=-H+21-f+l,x<=H+21-f+l]
verify('trial band',base+cover+band,[phi(x-qtr-j)>=G])
verify('upper trial band',base+cover+[x<=H+If(21-f+l>=e+f,21-f+l,e+f)],[x<=H+21-f+l])
verify('lower trial price',base+[s>=5,s<=21-f+l],[phi(s-qtr-j+H-A)>=G+21-f+l+A-s])
verify('trial switch',base+[y>17,e+y<=34+f],[19-e>0,y<=21-2*f+19-e])
verify('trial displacement minus',[Not(Dm)],[phi(x+2)>19])
verify('trial displacement plus',[Not(Dp)],[phi(x-qtr-2)>=G])
for name,aux,condition in [('central',If(s<=30,s-32,s-28),D0),('minus',If(s+30>a,a,s+30),Dm),('plus',If(s-70< -a,-a,s-70),Dp)]:
    verify('auxiliary '+name,[s>=5,s<=qtr-4,Abs(x-s)<=H,Not(condition)],[Abs(aux)>=2,Abs(aux)<=a,phi(x+aux-s)>=Q(4198,100)])
verify('test exclusion',[x>=17,x<=18,Abs(p)<=H,Abs(p-H)>Q(4198,100),Abs(p+H)>Q(4198,100),Abs(p-x)>Q(4198,100)],[Abs(p+x)<=Q(4198,100)])
verify('ordinary test',[j>=0,j<=2,Or(Abs(x)<=17+r,And(x>=H-17-f,x<=H+21-f))],[phi(x-qtr-j)>=G])
verify('small switch',[s>=4,s<=19,j>=0,j<=2],[phi(s-qtr-j+H-A)>=G+17+f+A-s])
verify('long test',[Abs(y)<=2,Or(Abs(x-a)<r,And(x>=-qtr-8,x< -qtr-2+f))],[phi(x+y)>=qtr-12])
verify('cut tracking',[x>=0,x<=2+f],[4+x+qtr-phi(a-H+x)<=8+f])
verify('cut fallback',[l>=4,l<=15-f],[l+A+qtr-phi(a-H+A)<=19])
verify('cut input',[Abs(x)<=H,phi(x+a)<15,phi(x-a)<15,Abs(y)<=2],[phi(x+y)>qtr-17])
verify('junction price',[x>=2,x<=6,y>=qtr-6,y<=a,Abs(x+y-qtr)<=2,xi>-f,xi<=x],[phi(H+xi-x-y)>=qtr-10])
verify('representative low',[d>=H-20,d<=H+18,Or(d>H+12,Abs(z-c+d)>qtr-14),k==Abs(d-H),p<=d-H,p>=-k,p<=k,c>=p,c<=p+W-qtr+8,z<c-d,Abs(z)<=H,Abs(z-c+d)>Q(299,10),z>=-qtr-6],[d>H+12,p>15])
verify('representative low recovery',[d>H+12,d<=H+18,p>15,p<=18,u==H+p,u<=d,c<=p+d-qtr+8,z<c-d,Abs(z)<=H,Abs(z-c+d)>Q(299,10),z>=-qtr-6],[Abs(c-u)<30])
verify('inset',[s>Q(2,3),s<2,j>=0,j<=1],[qtr-4-j-2*s>=qtr-7-j-s/2,qtr-4-j-2*(2-s)>=qtr-7-j-s/2])
verify('negative period',[k>Q(419,10),d==W,Abs(x)<=H,Abs(y)<=H,y-x>=W-1],[y>0,x<0])
verify('level span',[x>=0,y>=0,x+y<=Q(2409,100),x<3],[k+16+Abs(y-8)+x+b-M<W/2])
