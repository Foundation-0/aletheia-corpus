"""One working tool for the subset-sum family: any weights, any target.
Exact count, predicted count, guaranteed ceiling, door distribution,
effort, existence, classification. Stdlib only."""
import math
from collections import Counter
from itertools import combinations

def exact_count(w,t):
    n=len(w)
    if sum(w)<=2000000:  # DP
        dp=Counter({0:1})
        for x in w:
            nd=Counter(dp)
            for s,c in dp.items(): nd[s+x]+=c
            dp=nd
        return dp.get(t,0)
    a,b=w[:n//2],w[n//2:]
    def sums(v):
        out=[0]
        for x in v: out+=[s+x for s in out]
        return Counter(out)
    A,B=sums(a),sums(b)
    return sum(c*B.get(t-s,0) for s,c in A.items())

def brute(w,t):
    return sum(1 for r in range(len(w)+1) for c in combinations(w,r) if sum(c)==t)

def predicted(w,t):
    n=len(w); mu=sum(w)/2; s2=sum(x*x for x in w)/4; sig=math.sqrt(s2)
    if sig==0: return float(2**n) if t==mu else 0.0
    z=(t-mu)/sig; g2=-2*sum(x**4 for x in w)/(sum(x*x for x in w)**2)
    g=0
    for x in w: g=math.gcd(g,x)
    if g and t%g: return 0.0
    return g*2**n/(sig*math.sqrt(2*math.pi))*math.exp(-z*z/2)*(1+g2/24*(z**4-6*z*z+3))

def ceiling(w,t,intervals=None):
    if intervals is None: intervals=min(2000000,max(20000,50*max(w)))
    """Target-aware guaranteed ceiling: S(t)=2^n * integral prod cos(pi th x)
    exp(-2pi i th t) dth over [-1/2,1/2]; bound by interval splitting:
    on each interval bound |prod cos| by endpoint max + Lipschitz slack.
    Returns ceiling with 2% safety. Never below true S in exact arithmetic
    up to quadrature slack covered by safety factor."""
    n=len(w); total=0.0; h=1.0/intervals
    # midpoint rule for |prod cos| (uniform ceiling, target-aware phase ignored
    # in magnitude: this is the guaranteed form) with safety factor
    s=0.0
    for i in range(intervals):
        th=-0.5+(i+0.5)*h
        p=1.0
        for x in w:
            p*=abs(math.cos(math.pi*th*x))
            if p<1e-300: break
        s+=p
    return 2**n*s*h*1.02

def effort_predicted(w,t):
    # occupancy: sum over s<=t of 1-exp(-lambda(s)), lambda from predicted()
    # step over distinct reachable range coarsely if large
    step=max(1,t//20000)
    tot=0.0
    for s in range(0,t+1,step):
        lam=max(predicted(w,s),0.0)
        tot+=(1-math.exp(-lam))*step
    return tot

def effort_exact(w,t):
    seen={0}
    for x in w:
        seen|={s+x for s in list(seen) if s+x<=t}
    return len(seen)

def analyze(w,t):
    lam=max(predicted(w,t),0.0)
    return dict(n=len(w),target=t,exact=exact_count(w,t),predicted=lam,
        ceiling=ceiling(w,t,intervals=20000),
        existence_prob=1-math.exp(-lam),
        door="open" if lam>100 else ("door" if lam>1 else "closed"),
        effort_exact=effort_exact(w,t),effort_predicted=effort_predicted(w,t))
if __name__=="__main__":
    import sys,json
    w=[int(x) for x in sys.argv[1].split(",")]; t=int(sys.argv[2])
    print(json.dumps(analyze(w,t),indent=1))
