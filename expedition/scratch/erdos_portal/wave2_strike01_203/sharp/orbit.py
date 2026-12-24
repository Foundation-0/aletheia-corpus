from itertools import product
from math import prod,gcd,lcm
from array import array
from functools import cache

@cache
def orbit():
    primes=(5,7,11,13,17,19)
    side=720
    words={}
    for x in range(side):
        values=tuple(pow(2,x,p) for p in primes)
        for y in range(side):
            words.setdefault(values, (x,y))
            values=tuple(3*k%p for k,p in zip(values,primes))
    print(len(words))
    letters=[sorted(set(column)) for column in zip(*words)]
    def pack(c):
        n=0
        for p,t in zip(primes,c):
            n=n*p+t
        return n
    location=array("h",[-1])*prod(primes)
    reps=[]
    for target in product(*letters):
        if location[pack(target)]!=-1:
            continue
        number=len(reps)
        reps.append(target)
        for sig,(x,y) in words.items():
            encoded=0
            for p,s,t in zip(primes,sig,target):
                encoded=encoded*p+s*t%p
            location[encoded]=number*144+x%12+12*(y%12)
    print(len(reps))
    units=[u for u in range(side) if gcd(u,side)==1]
    cnt=0
    cores=0
    for index,target in enumerate(reps):
        stable=[]
        for u in units:
            entry=location[pack([pow(t,u,p) for t,p in zip(target,primes)])]
            j,offset=divmod(entry,144)
            if j<index:break
            if j==index:stable.append((u,offset%12,offset//12))
        else:
            cores+=1
            for i in range(144):
                if all((u*(i%12)-x)%12+12*((u*(i//12)-y)%12)>=i for u,x,y in stable):
                    cnt+=1
    print(cores,cnt)
orbit()
