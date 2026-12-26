import os,multiprocessing
from concurrent.futures import ProcessPoolExecutor
from math import gcd,isqrt
def root(x,e):
    a,b=1,1<<((x.bit_length()+e-1)//e)
    while b>a+1:
        c=(a+b)//2
        if c**e<x:a=c
        else:b=c
    return b
def get(job):
    i,x=job
    es=[r for r in range(3,151,2) if (10**12)**r>=x//2 and (2*10**8)**r<=x//2]
    if not es:es=[3]
    e=max(es,key=lambda r:(sum(t for s,t in [(3,100),(5,35),(7,10),(11,5)] if r%s==0),r))
    a=root((x+1)//2,e)
    b=root(x*27//50,e)
    b=min(a+2000000,b)
    count=0
    sieve=bytearray(b-a)
    for r in primes:
        off=(-a)%r
        if off<len(sieve):
            sieve[off::r]=b'\1'*((len(sieve)-1-off)//r+1)
        if r>2 and gcd(e,r-1)==1:
            off=(pow((r-1)//2,pow(e,-1,r-1),r)-a)%r
            if off<len(sieve):
                sieve[off::r]=b'\1'*((len(sieve)-1-off)//r+1)
    j=0
    while (j:=sieve.find(b'\0',j))>=0:
        q=a+j
        j+=1
        if q>primes[-1]**2 and not all(q%d for d in range(primes[-1]+2,isqrt(q)+1,2)):continue
        if any((2*pow(q,e,r)+1)%r==0 for r in extra[e]): continue
        z=2*q**e+1
        count+=1
        if pow(2,z-1,z)==1 and gcd(pow(2,(z-1)//q,z)-1,z)==1:
            print(i,q,e,count,flush=True)
            return
    print(i,'FAIL',e,count,flush=True)
if __name__=='__main__':
    sieve=bytearray(50000)
    for j in range(2,225):
        if not sieve[j]:sieve[j*j::j]=b'\1'*len(sieve[j*j::j])
    primes=[j for j in range(2,len(sieve)) if not sieve[j]]
    extra={e:[r for r in primes if r!=2 and gcd(e,r-1)>1 and pow((r-1)//2,(r-1)//gcd(e,r-1),r)==1] for e in range(3,151,2)}
    jobs=[]
    x=10**30-1
    while x<10**1026:
        jobs.append((len(jobs),x))
        x=x*5//2
    # Fill upward from the small end and downward from the extension.
    jobs=jobs[:1000]+jobs[1000:][::-1]
    with ProcessPoolExecutor(8,mp_context=multiprocessing.get_context("fork")) as pool:
        list(pool.map(get,jobs))
