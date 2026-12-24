import subprocess, math, time

def factorint(n):
    out=subprocess.run(["factor",str(n)],capture_output=True,text=True,timeout=60).stdout.strip()
    # format "n: p q ..."
    rhs=out.split(":",1)[1].split()
    d={}
    for t in rhs:
        p=int(t); d[p]=d.get(p,0)+1
    return d

def pmul(a,b,p):
    # convolution then reduce x^p = x+1
    tmp=[0]*(2*p-1)
    for i,ai in enumerate(a):
        if ai:
            for j,bj in enumerate(b):
                if bj: tmp[i+j]=(tmp[i+j]+ai*bj)%p
    for k in range(2*p-2,p-1,-1):
        c=tmp[k]%p
        if c:
            # x^k = x^(k-p) * x^p = x^(k-p+1)+x^(k-p)
            tmp[k-p+1]=(tmp[k-p+1]+c)%p
            tmp[k-p]=(tmp[k-p]+c)%p
    return [x%p for x in tmp[:p]]

def ppow(a,e,p):
    r=[1]+[0]*(p-1)
    while e:
        if e&1: r=pmul(r,a,p)
        a=pmul(a,a,p); e>>=1
    return r

def xpow(e,p):
    return ppow([0,1]+[0]*(p-2),e,p)

def order_x(p, verbose=True):
    N=(pow(p,p)-1)//(p-1)
    fac=factorint(N)
    if verbose: print("p",p,"N",N,"fac",fac, flush=True)
    order=N
    for q in fac:
        while order%q==0:
            if xpow(order//q,p)==[1]+[0]*(p-1):
                order//=q
            else: break
    return order,fac

for p in [2,3,5,7,11,13,17,19]:
    t=time.time()
    try:
        o,fac=order_x(p)
        print("RESULT p",p,"order",o,"equals N?",o==(pow(p,p)-1)//(p-1),"time",round(time.time()-t,2), flush=True)
    except Exception as e:
        print("ERR",p,e, flush=True)
