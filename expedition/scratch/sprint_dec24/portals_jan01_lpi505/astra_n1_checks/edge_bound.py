"""Two-region star test. Invoke with the pinned hadwiger-nelson/code directory.
Requires python-flint and Python assertions. Prints an exact JSON certificate.
"""
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Re-enable Python assertions")
src = Path(sys.argv[1]).resolve()
for name, digest in {
    "cap22_finite_edge.py": "beda4789cf9c4b849c4b25d2b9088b8a63d36035fac5ce955c4dcd868a7b4fb7",
    "cap22_finite_edge_profile.json": "1030f47da823fec0b4e2857749f711b9f485de1d40c603b00743b42fd6843e8e",
    "cap22_finite_star.py": "5ed6f123a6170050dbb94f1cf4e53d3de03eb85fa41f2a8226b3cb3e109f50d8",
}.items():
    assert hashlib.sha256((src / name).read_bytes()).hexdigest() == digest
sys.path.insert(0, str(src))
import cap22_finite_star as c

K = 160
X = c.p["x"]
T = 10**8
BETA = 11720  # units of 10^-12
assert (X, c.QUANT, c.N) == (923677693607, 10**10, 131072)
baseline = c.check(c.p)
assert F(baseline["edge_probability_upper"]) == F(2038573446989, 5*10**17)
native = c.saturated_boxes()  # run before replacing the envelope
old_runs = c.runs
def lower(*args):
    return [(q, (v-e, 0), s, t) for q, (v, e), s, t in old_runs(*args)]

c.runs = lower
c.FREQUENCIES = K
rows = c.source_data()
assert len(rows) == 14464 and sum(row[3] for row in rows) == 14148
assert all(0 <= h <= c.QUANT for a,m,H,out in rows for h in H)

def make_caps(region, needs):
    """For each budget b and k, certify |s_k| <= t/T if region credit <= b*10^-12.
    Any subset of boxes gives a lower bound after dropping positive parts.
    Sorting only chooses useful subsets. Every selected prefix is valid.
    """
    answers = {b: [] for b in needs}
    for k in range(K):
        terms = [((-mu*10**23)//H[k], mu, H[k], area)
                 for area,mu,H,_ in region if H[k]]
        terms.sort()
        A = D = i = 0
        for b in sorted(needs):
            while i < len(terms):
                _, mu, h, area = terms[i]
                if i and (b*X-A)*h < -mu*D:
                    break
                A += 200*area*mu
                D += 200*area*h
                i += 1
            t = T if D == 0 else min(T, max(0, -(-((b*X-A)*T)//D)))
            assert t == T or (D > 0 and A*T+D*t >= b*X*T)
            answers[b].append(t)
    return answers

def certify(regions, tasks):
    L = make_caps(regions[0], range(0, max(b for d,b in tasks)+1))
    R = make_caps(regions[1], range(0, max(b for d,b in tasks)+1))
    reports=[]
    for d,b in tasks:
        # Cover every split by adaptive integer intervals. A failed coarse
        # test only causes subdivision. Leaves have no omitted endpoints.
        leaves=[]
        def visit(l,r):
            t = [min(x,y) for x,y in zip(L[r],R[b-l])]
            margin = (K+1)**2*T*T - d*((K+1)*T*T + 2*sum((K-k)*x*x for k,x in enumerate(t)))
            if margin > 0:
                leaves.append([l,r,margin])
            else:
                assert r-l>1, (d,b,l,r,margin)
                mid=(l+r)//2
                visit(l,mid)
                visit(mid,r)
        visit(0,b)
        assert sum(r-l for l,r,m in leaves)==b
        reports.append(dict(degree=d,budget=b,leaves=leaves,min_slack=min(m for l,r,m in leaves)))
        print(d,b,len(leaves),reports[-1]['min_slack'],file=sys.stderr,flush=True)
    return reports

high = {d: c.large_degree(native,d) for d in range(24,30)}
assert high[29] > F(BETA,10**12)
tasks = [(24, BETA-333), (28, BETA-1714)]
for d,b in tasks:
    assert high[24 if d==24 else 25] >= F(BETA-b,10**12)
left,right=rows[:4464],rows[4464:]
reports = certify((left,right), [(23,BETA)])
reports += certify(([r for r in left if r[3]],right),tasks)
assert all(r[3] for r in right)
eff=F(baseline["edge_probability_upper"])-F(BETA,2*10**12)
m=(eff.denominator-1)//eff.numerator
assert m*eff<1<=(m+1)*eff
print(json.dumps(dict(edge=baseline["edge_probability_upper"],target=BETA,
        K=K,T=T,native={d:str(v) for d,v in high.items()},
        certificates=reports,effective=str(eff),six_colorable_through=m), indent=2))
