"""Discovery only. Far-pole limit and finite positive charges."""
import mpmath as m
m.mp.dps=130
def quart(y,h,z,a):
    d=1+a/2
    R=1+y*y
    W=2*d/R-1
    A2=4/R**2
    e2=d/4
    e3=-d*(d+1)/12
    e4=-e3*(d+2)/4
    L=(2*e2/R+3*e3*A2)*2*y-4*e2*W/h
    return R*(e2/R**2+3*e3*A2/R+e4*A2**2)+W*e2/h**2-L**2/(2*a*(1+W))
def force(y,h,z,a):
    d=1+a/2
    R=1+y*y
    W=2*d/R-1
    return (W*h*((h/(h+y-z))**(2*d-1)-1)+y)/R**d-z/(1+z*z)**d
def solve(y,h,z,a):
    p=(y,h,z,a)
    return (quart(*p), force(*p), m.diff(lambda zz:force(y,h,zz,a),z),
        m.diff(lambda yy:force(yy,h,z,a),y)*m.diff(lambda hh:quart(y,hh,z,a),h)-
        m.diff(lambda hh:force(y,hh,z,a),h)*m.diff(lambda yy:quart(yy,h,z,a),y))
y0,h0,z0,a0=m.findroot(solve,(1.053,5.12,-.279,11.355))
print(y0,h0,z0,a0,sep='\n')
def witness(x,y,b,t,a,zstart):
    s=a+2
    d=s/2
    L=m.tanh(d*m.atanh(2*x/(1+x*x+y*y)))
    W=L/x-1
    u=(y+W*(b+y))/(t+b)
    v=W-u
    R=(1-x)**2+y*y
    q=2*u*((x*x+(t-y)**2)/R)**d/(1+L)
    r=2*v*((x*x+(b+y)**2)/R)**d/(1+L)
    X=Y=0
    for i,j,w in [(1-x,-y,(1+L)/2),(-1-x,-y,(1-L)/2),(-x,t-y,u),(-x,-b-y,v)]:
        X+=w*i*i/(i*i+j*j)
        Y+=w*i*j/(i*i+j*j)
    X=X*s/(1+W)-1
    Y=Y*s/(1+W)
    det=X*(a-X)-Y*Y
    def axis(z):
        return q/(t-z)**(s-1)-r/(b+z)**(s-1)-2*z/(1+z*z)**d
    print('data',a,'det',det,'crest',axis(zstart))
    if det<=0 or axis(zstart)<=0: return
    z=m.findroot(axis,(zstart, zstart-m.sqrt(abs(axis(zstart)))/2))
    print('q,r,z',q,r,z,'axis eig',m.diff(axis,z),sep='\n')
if __name__=='__main__':
    print('derivatives')
    for fn in [force,quart]:
        print([float(m.diff(lambda t:fn(*([y0,h0,z0,a0][:i]+[t]+[y0,h0,z0,a0][i+1:])),u)) for i,u in enumerate([y0,h0,z0,a0])])
    for k in [8,12,16,20,26,30,40]:
        a=m.ceil(a0*2**k)/2**k
        e=a-a0
        h=h0
        y=y0
        witness(m.sqrt(e)/100,y,1e4/e,h+y,a,z0)
    witness(m.mpf("1e-8"), m.mpf("1.053297460706791"), m.mpf(10)**15,
            m.mpf("6.180061949782806"), m.ceil(a0*2**40)/2**40, z0)
