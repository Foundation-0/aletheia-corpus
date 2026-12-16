"""Finite rational audit of a cost model and a proposed constrained projection."""
from fractions import Fraction as F
from itertools import product
import json

checks = 0

def check(condition):
    global checks
    if not condition:
        raise ArithmeticError(checks)
    checks += 1

def project(a, wrong):
    # Solve sum min(0,a_i-t) on wrong + sum (a_i-t) elsewhere = 0.
    free = set(range(len(a)))
    while free:
        t = sum(a[i] for i in free) / len(free)
        drop = {i for i in free if wrong[i] and a[i] > t}
        if not drop:
            return [x-t if i in free else F(0) for i,x in enumerate(a)], t
        free -= drop
    raise ArithmeticError("empty support")

def audit():
    flips = groups = clipped_loss = safe = constrained = 0
    # quality 0, 1/2, 1. Synthetic price 1/100, tools in seconds.
    costs = [o+F(n,5)+50*s for o,n,s in [(10,0,0),(10,100,0),(10,0,1)]]
    check(costs == [10,30,60])
    for batch in product(list(product([F(0),F(1,2),F(1)], costs)),repeat=4):
        groups += 1
        r = [q-c/100 for q,c in batch]
        w = [q==0 for q,c in batch]
        a = [x-sum(r)/4 for x in r]
        check(sum(a)==0)
        b = [min(F(0),x) if z else x for z,x in zip(w,a)]
        p,t = project(a,w)
        check(sum(p)==0)
        check(sum(b)<=0)
        clipped_loss += sum(b)<0
        for i,((q,c),z) in enumerate(zip(batch,w)):
            # Positive iff mean cost savings exceed quality deficit.
            check(400*a[i]==400*q-100*sum(x for x,_ in batch)+sum(y for _,y in batch)-4*c)
            mu = a[i]-t-p[i]
            check(mu>=0 and mu*p[i]==0 and (z or mu==0))
            if z:
                flips += a[i]>0
                safe += b[i]>0
                constrained += p[i]>0
                check(p[i]<=0 and b[i]<=0)
        if all(w):
            check(all(x==0 for x in p))
    check(groups==6561 and flips>0 and clipped_loss>0 and safe==constrained==0)
    # STEM binary specialization. A zero wrong reward cannot beat a nonnegative mean.
    for budget in range(1,8):
        for limit in range(budget+1,10):
            def reward(n):
                return max(F(0),min(F(1),F(limit-n,limit-budget)))
            check(reward(budget)==1 and reward(limit)==0)
            for x,y in product(range(limit+1),repeat=2):
                check(-sum([reward(x),reward(y)])/3<=0)
                check(x>y or reward(x)>=reward(y))
    return dict(groups=groups,wrong_positive_coordinates=flips,clip_wrong_positive=safe,
                projected_wrong_positive=constrained,clip_breaks_zero_sum_groups=clipped_loss,
                checks=checks,scope="synthetic 9^4 + binary budget grid",verdict="PASS")

if __name__ == "__main__":
    print(json.dumps(audit(),sort_keys=True,indent=2))
