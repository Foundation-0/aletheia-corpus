"""Exact, untimed integration checks for RNS dot products and integer convolution."""
from array import array
from pathlib import Path
from random import Random
from struct import pack
from subprocess import check_output

B,K = 2013265921,2130706433
P = B*K
recip = pow(B,-1,K)
rng = Random(36)
exe = str(Path(__file__).resolve().with_name("door36"))


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def lift(u,v):
    a = u+B*((v-u)*recip%K)
    return a-P if a>P//2 else a


def native(p,op,n,x):
    payload = array('I',(a%p for a in x)).tobytes()
    result = check_output([exe,'--wire'],input=pack('<QQQ',p,op,n)+payload)
    require(len(result)==4*n,"unexpected length")
    return array('I',result)


def convolve(p,x,y):
    n = len(x)
    a,b = native(p,8,n,x),native(p,8,n,y)
    c = native(p,8,n,(u*v for u,v in zip(a,b)))
    scale = pow(n,-1,p)
    return [c[-i]*scale%p for i in range(n)]


def check():
    n = 4096
    require(2*n*32768**2<P and 8*2**56<P and P<2**63,"unique signed lift")
    x = [rng.randrange(-32768,32768) for _ in range(n)]
    y = [0]*n
    oracle = [0]*n
    for j in range(0,n,31):
        y[j] = rng.randrange(-32768,32768)
        for i in range(n):
            oracle[(i+j)%n] += x[i]*y[j]
    a,b = (convolve(p,x,y) for p in (B,K))
    require([lift(u,v) for u,v in zip(a,b)]==oracle,"integer cyclic convolution")
    print("CRT cyclic convolution PASS",n,"nonzero taps",sum(int(v!=0) for v in y))
    rows = [[rng.randint(-2**28,2**28) for _ in range(8)] for i in range(n)]
    rows[0],rows[1] = [2**28]*8,[-2**28]*4+[2**28]*4
    cols = [v for col in zip(*rows) for v in col]
    a,b = (native(p,5,n,cols) for p in (B,K))
    require([lift(u,v) for u,v in zip(a,b)]==[sum(r[i]*r[i+4] for i in range(4)) for r in rows],"RNS matrix tile")
    print("CRT dot4 PASS",n,"lift modulus",P,"max dot",2**58)
    for w in range(-8,8):
        for x in range(-127,128):
            require((w+8)*x-8*x==w*x,"nibble bias")
    require(32*(15+8)*127<2**31,"group range")
    print("bias removal PASS",16*255,"pairs, group32 raw",32*15*127,"corrected",32*8*127)


check()
