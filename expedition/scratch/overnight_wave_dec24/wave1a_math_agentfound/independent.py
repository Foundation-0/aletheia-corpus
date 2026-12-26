"""Read the exact receipt and test it using other coordinates and algorithms."""
from itertools import permutations, product
from fractions import Fraction as F
import json
from pathlib import Path


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def projector(n, left, right, z):
    # PZ + ZQ - PZQ with no use of a chosen normal-space basis
    left_z = [sum(left[t]*z[n*t+j] for t in range(n)) for j in range(n)]
    z_right = [sum(z[n*i+t]*right[t] for t in range(n)) for i in range(n)]
    both = sum(x*y for x,y in zip(left_z,right))
    return [x*left_z[j]+y*z_right[i]-x*y*both
            for i,x in enumerate(left) for j,y in enumerate(right)]


def finite_mean(u,v,points,degree,parity=False):
    n = len(u)
    pos = range(n*n)
    b = len(points)//degree
    total = [0]*(2*n*n)
    size = 0
    for order in permutations(range(len(points))):
        if parity and sum(i>j for k,i in enumerate(order) for j in order[k+1:])%2:
            continue
        w = [x*y for x in u for y in v]
        for step in reversed(range(degree)):
            y = [0]*(n*n)
            for label in order[step*b:step*b+b]:
                p = points[label]
                y[p] += F(n*n,b)*w[p]
            t = projector(n,u,v,y)
            w = [w[i]-t[i] for i in pos]
        total = [x+y for x,y in zip(total,w+[y[i]-t[i] for i in pos])]
        size += 1
    return [F(x,size) for x in total]


def batch(receipt):
    for k,row in enumerate(receipt,1):
        u,v = [F(3,5),F(4,5)],[F(5,13),F(12,13)]
        full=finite_mean(u,v,[0,0,1,2,3,0],k)
        require(list(map(str,full[:4]))==row['residual'], "residual")
        require(full[4]*F(65,48)==F(row['normal']), "normal")
    require(len(receipt)==4, "degree coverage")
    u=[F(i,3) for i in [1,2,2]]
    witness=[]
    for last in (3,0):
        for k in range(1,5):
            args=(u,u,[0,1,2,last],k)
            delta=[a-b for a,b in zip(finite_mean(*args,True),finite_mean(*args))]
            if not last or k<=2:
                require(not any(delta), "parity null")
            else:
                witness.append([str(delta[1]),str(delta[10])])
    require(witness==[['-4/81','32/81'],['32/243','-160/243']], "alternating sum")
    return witness


def matching(mask,a,b,reserve=None):
    # Expand masses into unit slots and match by augmenting paths.
    supply=[i for i in range(3) for _ in range(a[i])]
    capacity=[j for j in range(3) for _ in range(b[j])]
    if reserve is not None:
        supply.remove(reserve[0])
        capacity.remove(reserve[1])
    owners={}
    def move(i,used):
        for slot,j in enumerate(capacity):
            if (i,j) not in mask or slot in used:
                continue
            used.add(slot)
            if slot not in owners or move(owners[slot],used):
                owners[slot]=i
                return True
        return False
    return all(move(i,set()) for i in supply)


def spans(edges):
    # Reduction of the unsigned incidence matrix over the two element field.
    pivots={}
    for i,j in edges:
        x=(1<<i)+(8<<j)
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        if x:
            pivots[x.bit_length()]=x
    return len(pivots)==5


def graphs(summary):
    masks=[set(e for e,bit in zip(product(range(3),repeat=2),bits) if bit)
           for bits in product((0,1),repeat=9)]
    status={}
    for name,bins in summary['counts'].items():
        a,b=[list(map(int,t)) for t in name.split('-')]
        tests=[matching(m,a,b) for m in masks]
        status[name]=tests
        tight=strict=fail=0
        for m,ok in zip(masks,tests):
            if not spans(m):
                continue
            if not ok:
                fail+=1
            elif all(matching(m,a,b,e) for e in m):
                strict+=1
            else:
                tight+=1
        require((fail,tight,strict,sum(tests))==(bins['fail'],bins.get('tight',0),
                 bins['strict'],bins['feasible']), "matching vs cuts")
    require(len(status)==4 and sum(i!=j for i,j in zip(status['333-333'],status['144-144']))
            ==summary['feasibility_flips'], "load control")


def games(data):
    # Difference between the two path orders via direct endpoint costs.
    nonzero=0
    for a,b,i,j in product(range(3),range(3),range(4),range(4)):
        def burden(x,y,c):
            return F(x+c*y,4)-F(4-x+c*(4-y),4)
        def gap(p,q):
            return (burden(i,j,p)+burden(j,i+1,q)-burden(j,i,q)-burden(i,j+1,p))/4
        require(gap(a,b)==F(b-a,8) and gap(a+b,a+b)==0, "path order")
        nonzero+=bool(gap(a,b))
    require(nonzero==data['costs']['nonzero'], "curl count")
    # Dynamic counts on capped use multiplicity since the last reset.
    clean,once,bad=1,0,0
    total,wrong=1,0
    for _ in range(6):
        clean,once,bad=2*clean+once,clean+once,3*bad+once
        total+=clean+once+bad
        wrong+=bad
    require((total,wrong)==(data['hidden']['words'],data['hidden']['pooled_errors']), "recurrence")


if __name__=='__main__':
    record=json.loads(Path('verification/probe.json').read_text())
    graphs(record['transport'])
    games(record)
    print(json.dumps(dict(crosscheck='pass',parity=batch(record['certificate'])),sort_keys=True))
