"""Search extra first digit lifts by a modular recurrence."""
from math import isqrt
def search(limit):
    for p in range(5,limit+1,2):
        if any(p%i==0 for i in range(3,isqrt(p)+1,2)):continue
        inv=[0,1]
        prefix=[0,2]
        w=2
        for j in range(2,p//2+1):
            inv.append((-(p//j)*inv[p%j])%p)
            w=w*(2*j-1)*(j-1)*inv[j]**2*((p+1)//2)%p
            prefix.append((prefix[-1]+w)%p)
        for s in range(3,8):
            if sum(prefix[-1]-prefix[(p*v-1)//s] for v in range(1,s//2+1))%p==0:
                print(s,p,flush=True)
if __name__=='__main__': search(12000)
