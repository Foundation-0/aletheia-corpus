from math import sqrt
def ok(x,F,k,nd=60):
    de=(4*F+4*k*x)/(1+4*k); y0=sqrt(F)
    phi=(y0-x)**2+x/2-2*x*x
    if phi>1e-12: return False
    top=1-2*y0-de
    for l in range(nd+1):
        d=de+(top-de)*l/nd
        if d<de: break
        y=(1-d-de)/2
        if y<=y0: continue
        if (y-y0)*(y+y0-2*d)-(d-x)**2+phi>1e-12: return False
    return True
def kmin(x,F):
    # must hold for all F'>=F too
    def allok(k): return all(ok(x,F+(x/4-F)*j/25,k) for j in range(26))
    if allok(0): return 0
    if not allok(50): return None
    a,b=0,50
    for _ in range(40):
        c=(a+b)/2
        if allok(c): b=c
        else: a=c
    return b
x=2/7;F=1/49;h=.001
while x<.5:
    k=kmin(x,F)
    if round((x-2/7)/h)%8==0 or k is None: print(round(x,4),F,k)
    if k is None or k==0 and x>.45: break
    F-=k*h;x+=h
    if F<0: print('neg',x);break
for x in [i/100 for i in range(25,51)]:
    # smallest F with kappa=0 fine
    a,b=0,x/4
    for _ in range(30):
        c=(a+b)/2
        if all(ok(x,c+(x/4-c)*j/25,0) for j in range(26)): b=c
        else:a=c
    print(x,'F0',b,1/b)
