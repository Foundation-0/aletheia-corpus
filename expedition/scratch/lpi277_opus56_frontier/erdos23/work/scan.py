from math import sqrt
worst=(-9,);bad={}
n=400
for i in range(1,n+1):
    x=.25+.25*i/n
    s=sqrt(2*x*x-x/2); g=(x-s)**2
    k=-2*(x-s)*(1-(4*x-.5)/(2*s))
    for j in range(0,41):
        F=g+(x/4-g)*j/40
        if F<=1e-12: continue
        de=(4*F+4*k*x)/(1+4*k); y0=sqrt(F)
        for l in range(0,101):
            d=de+(1-2*y0-2*de)*l/100
            if d<de-1e-12: continue
            y=(1-d-de)/2
            if y<=y0: continue
            v=(y-y0)*(y+y0-2*d)-(d-x)**2
            if v>worst[0]: worst=(v,x,j,d,de,y,y0)
            if v>1e-12: bad[(round(x,3))]=max(bad.get(round(x,3),0),v)
print(worst); print(len(bad),min(bad) if bad else None,max(bad) if bad else None)
