"""Sampled continuation only. The independent interval verifier decides existence."""
import mpmath as mp
mp.mp.dps = 65
R = mp.mpf


def sweep():
    t, b = 7, 9
    q, r = 10**14, 10**19
    x,y,z = map(R, ['.174859114896447','1.153675267284341','-.339229261305754'])
    for i in range(501):
        a = 20 - R(i)/50
        s = a+2
        def f(u,v):
            terms = [(j-u,k-v,w/((j-u)**2+(k-v)**2)**(s/2))
                     for j,k,w in [(1,0,1),(-1,0,1),(0,t,q),(0,-b,r)]]
            return sum(j*w for j,k,w in terms), sum(k*w for j,k,w in terms)
        def pd(u,v):
            H=mp.matrix([[mp.diff(lambda l:f(l,v)[i],u),mp.diff(lambda l:f(u,l)[i],v)] for i in [0,1]])
            return mp.det(H)>0 and H[0,0]>0
        try:
            x,y=mp.findroot(f,(x,y),maxsteps=50)
            z=mp.findroot(lambda v:f(0,v)[1],z,maxsteps=50)
            if x<mp.mpf('1e-17') or not (pd(x,y) and pd(0,z)):
                print('lost stable pair or axis at',a)
                break
        except ValueError:
            print('solver stopped at',a)
            break
        print('fixed',a,*[mp.nstr(p,12) for p in (x,y,z)])
    # Moving kite. Interpolate the originally prescribed well and sites.
    for i in range(101):
        w=R(i)/100
        a=20-8*w
        s=a+2
        x=R('.174859114896447')*(1-w)+R('.03')*w
        y=R('1.153675267284341')*(1-w)+R('1.1')*w
        b=9*(1-w)+40*w
        t=R(7)
        d=1+a/2
        L=mp.tanh(d*mp.atanh(2*x/(1+x*x+y*y)))
        W=L/x-1
        u=(y+W*(b+y))/(b+t)
        v=W-u
        den=(1-x)**2+y*y
        q=2*u*((x*x+(t-y)**2)/den)**d/(1+L)
        r=2*v*((x*x+(b+y)**2)/den)**d/(1+L)
        try:
            z=mp.findroot(lambda v:f(0,v)[1],(-.45,-.31),maxsteps=60)
            print('adjusted',a,mp.nstr(z,14),pd(x,y) and pd(0,z) and min(q,r)>0)
        except ValueError:
            print('solver stopped',a)
if __name__=='__main__':
    sweep()
