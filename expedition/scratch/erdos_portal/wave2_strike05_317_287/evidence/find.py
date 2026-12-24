from math import gcd,isqrt
from concurrent.futures import ProcessPoolExecutor
import os
def get(job):
    i,a,b,e=job
    sieve=bytearray(b-a)
    for r in primes:
        off=(-a)%r
        if a+off==r: off+=r
        if off<len(sieve):
            sieve[off::r]=b'\1'*((len(sieve)-1-off)//r+1)
        if r==2:continue
        if gcd(e,r-1)==1:
            off=(pow((r-1)//2,pow(e,-1,r-1),r)-a)%r
            if off<len(sieve):
                sieve[off::r]=b'\1'*((len(sieve)-1-off)//r+1)
    count=0
    j=0
    while (j:=sieve.find(b'\0',j))>=0:
        q=a+j
        j+=1
        z=2*q**e+1
        count+=1
        if pow(2,z-1,z)==1 and gcd(pow(2,(z-1)//q,z)-1,z)==1 and all(q%d for d in range(3,isqrt(q)+1,2)):
            print(i,q,e,count,flush=True)
            return
    print(i,'FAIL',e,count,flush=True)
if __name__=='__main__':
    sieve=bytearray(90001)
    for j in range(2,301):
        if not sieve[j]: sieve[j*j::j]=b'\1'*len(sieve[j*j::j])
    primes=[j for j in range(2,len(sieve)) if not sieve[j]]
    jobs=[]
    a=116946569
    for i in range(1,181):
        nxt=a*10072//10000
        b=nxt*10006//10000
        if 2*b**127*10>27*2*a**127: raise ValueError()
        jobs.append((i,nxt,b,127))
        a=nxt
    with ProcessPoolExecutor(8,mp_context=__import__("multiprocessing").get_context("fork")) as pool:
        list(pool.map(get,jobs))
