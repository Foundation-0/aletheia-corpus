"""Exact finite operators and a separate floating statistical readout. Python stdlib."""
from fractions import Fraction as F
from bisect import bisect_left
from pathlib import Path
from random import Random
from math import exp, log, sqrt, fsum, lcm
from itertools import accumulate
import json

ROOT = Path(__file__).resolve().parent
checks = 0


def check(condition, detail):
    global checks
    checks += 1
    if not condition:
        raise ArithmeticError(detail)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def exp_interval(x):
    # Taylor through degree 24, positive tail bounded by a geometric series.
    term = total = F(1)
    for i in range(1, 25):
        term *= abs(x)/i
        total += term
    check(abs(x) < 26, "tail ratio")
    upper = total + term*abs(x)/25/(1-abs(x)/26)
    return (total, upper) if x >= 0 else (1/upper, 1/total)


def partition(p, x):
    check(sum(p) == 1 and min(p) > 0, "support")
    mu = dot(p, x)
    y = [v-mu for v in x]
    r = max(x)-min(x)
    var = dot(p, [v*v for v in y])
    check(4*var <= r*r, "Popoviciu")
    if not r:
        return ["0", "0"]
    lo, hi = [dot(p, z) for z in zip(*(exp_interval(v) for v in y))]
    # Invert exp by dyadic bisection with certified comparisons.
    a, b = F(0), r
    for _ in range(64):
        mid = (a+b)/2
        u, v = exp_interval(mid)
        if v < lo:
            a = mid
        elif u > hi:
            b = mid
        else:
            break
    check(0 < a <= b <= r*r/8 and b-a < F(1, 10**16), "Hoeffding")
    check(var/2-r**3/6 <= a and b <= var/2+r**3/6, "third derivative")
    check(dot(p, [v-b for v in y]) == -b and dot(p, [v-a for v in y]) == -a, "KL")
    return [str(a), str(b)]


NV = tuple(map(F, (0, '1/2', 1, '3/2', 2, 3, 4, 6)))
MX = tuple(F(i, 512) if i < 8 else F(8+i%8)*F(2)**(i//8-10)
           for i in range(127))


def nearest(x, table):
    i = bisect_left(table, abs(x))
    if i == len(table):
        i -= 1
    elif i:
        diff = 2*abs(x)-table[i]-table[i-1]
        if diff < 0 or (diff == 0 and i%2):
            i -= 1
    return -table[i] if x < 0 else table[i]


def exponent(x):
    e = x.numerator.bit_length()-x.denominator.bit_length()
    return e - (F(2)**e > x)


def fp32(x):
    unit = F(2)**max(-149, exponent(x)-23)
    z = round(x/unit)*unit
    check(0 < z < 2**128, "global scale outside finite positive FP32")
    return z


def quant(x, mx=False):
    size, table = (32, MX) if mx else (16, NV)
    check(len(x)%size == 0, "block shape")
    peak = max(map(abs, x))
    g = fp32(F(peak, 2688)) if peak and not mx else F(1)
    out = []
    for start in range(0, len(x), size):
        block = x[start:start+size]
        m = max(map(abs, block))
        if not m:
            out.extend([F(0)]*size)
            continue
        if mx:
            t = F(m, 448)
            e = exponent(t)
            scale = F(2)**min(127, max(-127, e+(F(2)**e < t)))
        else:
            scale = g*nearest(F(m, 6)/g, MX)
        result = [scale*nearest(F(v)/scale, table) if scale else F(0) for v in block]
        err = [a-b for a, b in zip(result, block)]
        # Exact covering radius on [0,m] bounded by half-gap or overflow.
        bound = max((16 if mx else 1)*scale, m-table[-1]*scale)
        check(max(map(abs, err)) <= bound, "cover")
        check(dot(err, err) <= size*bound**2, "crest")
        out.extend(result)
    return out


def walsh(x, width):
    y = list(x)
    stride = 1
    while stride < width:
        for i in range(0, len(x), 2*stride):
            for j in range(i, i+stride):
                a, b = y[j], y[j+stride]
                y[j], y[j+stride] = a+b, a-b
        stride *= 2
    return y


def rotate(x, width):
    return [F(v, {16:4, 64:8}[width]) for v in walsh(x, width)]


def crest2(x):
    return F(len(x)*max(map(abs, x))**2, dot(x, x))


def exact():
    p = [F(1,4), F(1,2), F(1,4)]
    brackets = [partition(p, [F(-1,n), F(0), F(1,n)]) for n in (1, 8, 128)]
    brackets += [partition(p, list(map(F, row))) for row in ((1,1,1), (0,1,1))]
    check(MX[8] == F(1,64) and MX[-1] == 448, "E4M3")
    for table in (NV, MX):
        for i, v in enumerate(table):
            for s in (-1, 1):
                check(nearest(s*v, table) == s*v, "roundtrip")
                if i:
                    check(nearest(s*(v+table[i-1])/2, table) == s*table[i-i%2], "tie")
    check(quant([0]*16) == [0]*16, "zero")
    dual = {}
    rng = Random(811)
    for d in (16,32,64):
        h = [[(-1)**((i & j).bit_count()) for j in range(d)] for i in range(d)]
        for i, row in enumerate(h):
            check(walsh(row, d) == [d*int(i == j) for j in range(d)], "HH")
        if d == 32:
            continue
        x = h[3]
        bent = [(-1)**((i & (i >> 1) & 21).bit_count()) for i in range(d)]
        check(crest2(x) == 1 and crest2(rotate(x,d)) == d, "row")
        check(crest2(bent) == crest2(rotate(bent,d)) == 1, "bent")
        count = 0
        for _ in range(256):
            signs = [rng.choice((-1,1)) for i in x]
            def signed(v):
                return [a*b for a,b in zip(v, signs)]
            for op in (lambda v: signed(rotate(v,d)), lambda v: rotate(signed(v),d)):
                check(dot(op(x),op(signs)) == dot(x,signs), "sign invariance")
            check(crest2(signed(rotate(x,d))) == d, "post")
            count += crest2(rotate(signed(x),d)) < d
        dual[d] = count
    for a in (4,8,16,32,64):
        q,k = [a]+[0]*15, [1,32]+[0]*14
        check(dot(q,k)-dot(quant(q),quant(k)) == a, "linear witness")
    # Two equally likely actions with unnormalized tilt (1,2), fixed routes.
    ratios = [F(2,3), F(4,3)]
    check(sum(ratios)/2 == 1 and ratios[0]**64 < F(1,10**10), "trajectory")
    check((sum(v*v for v in ratios)/2)**64 == F(10,9)**64, "second moment")
    # Compare relative errors, including FP32 scale rounding.
    x = [1]*15+[2]
    def mse(v):
        e = [a-b for a,b in zip(quant(v),v)]
        return F(dot(e,e), dot(v,v))
    check(mse([1]*16) == mse(rotate([1]*16,16)), "row error unchanged")
    harm = [mse(x), mse(rotate(x,16))]
    check(harm[1] > harm[0], "near row")
    rows = []
    for d in (16,32,64):
        for a in (4,8,16,32,64):
            q, k = [a]+[1]*(d-1), [0]+[1]*(d-1)
            row = [d,a]
            for w in ([0] if d == 32 else sorted({0,16,d})):
                u,v = (rotate(q,w), rotate(k,w)) if w else (q,k)
                check(dot(u,v) == d-1, "exact dot")
                z = dot(quant(u,d==32), quant(v,d==32))
                if not w and d==16 and a>=32:
                    check(z == 0, "erasure")
                row.append([str(crest2(u)), str(z), str(abs(z-d+1)/(d-1))])
            rows.append(row)
    return dict(trajectory_second_moment=str(F(10,9)**64), jensen=brackets, pre_sign_rescues=dual, near_row_mse=list(map(str,harm)), outliers=rows)

T, L, D, N = 64, 8, 64, 256
MODES = ('NV', 'H16', 'H64', 'MX', 'post', 'pre', 'perm', 'diag')


def pack(v):
    den = lcm(*(a.denominator for a in v))
    return [int(a*den) for a in v], den


def scores(q,k):
    # Common denominator per vector. Exact integer accumulation until readout.
    keys = list(map(pack,k))
    return [[dot(x,y)/(a*b*8) for y,b in keys[:i+1]]
            for i,(x,a) in enumerate(map(pack,q))]


def softmax(s):
    peak = max(s)
    u = [v-peak for v in s]
    z = log(fsum(map(exp,u)))
    return [v-z for v in u]


def compare(s,t):
    p,r = softmax(s), softmax(t)
    ds = [b-a for a,b in zip(s,t)]
    dp = [b-a for a,b in zip(p,r)]
    prob = list(map(exp,p))
    kl = -fsum(a*b for a,b in zip(prob,dp))
    check(-1e-12 <= kl <= (max(ds)-min(ds))**2/8+1e-11, "numeric KL")
    return kl, max(map(abs,dp)), dp, prob


def study(kind):
    rng = Random(202609)
    def vector():
        if kind == 't3':
            x = [rng.gauss(0,1)/sqrt(sum(rng.gauss(0,1)**2 for _ in range(3)))
                 for _ in range(D)]
        else:
            x = [rng.gauss(0,1) for _ in range(D)]
            x[rng.randrange(D)] += rng.choice((-12,12))
        return [F(round(a*256),256) for a in x]
    layers = [[[vector() for _ in range(T)] for _ in range(3)] for _ in range(L)]
    base = [scores(q,k) for q,k,v in layers]
    def policy(stack):
        return [[fsum(col)/L for col in zip(*rows)] for rows in zip(*stack)]
    ref = policy(base)
    sample = Random(171)
    paths = []
    for s in ref:
        cdf = list(accumulate(map(exp,softmax(s))))
        cdf[-1] = 1.
        paths.append([bisect_left(cdf,sample.random()) for _ in range(N)])
    result = {}
    for mode in MODES:
        rotations = Random(91)
        stack, crests, errors, kls, value_errors = [], [], [], [], []
        maximum = total = residual = 0
        for l,(q,k,v) in enumerate(layers):
            signs = [rotations.choice((-1,1)) for _ in range(D)]
            indices = rotations.sample(range(D), D)
            def transform(x):
                def signed(y):
                    return [a*b for a,b in zip(y,signs)]
                if mode == 'perm':
                    return [x[i] for i in indices]
                if mode == 'diag':
                    return [a*(2 if b>0 else F(1,2)) for a,b in zip(x,signs)]
                if mode == 'pre':
                    return rotate(signed(x),D)
                if mode == 'post':
                    return signed(rotate(x,D))
                if mode.startswith('H'):
                    return rotate(x,int(mode[1:]))
                return x
            u,w = [list(map(transform, mat)) for mat in (q,k)]
            for a,b,c,e in zip(q,k,u,w):
                if mode != 'diag':
                    check(dot(a,b) == dot(c,e), "synthetic invariant")
                crests.extend((sqrt(crest2(c)),sqrt(crest2(e))))
            def encode(mat):
                return [quant(row,mode=='MX') for row in mat]
            z = scores(encode(u),encode(w))
            stack.append(z)
            vf = [list(map(float,row)) for row in v]
            for i,(s,t) in enumerate(zip(base[l],z)):
                kl,m,dp,p = compare(s,t)
                kls.append(kl)
                maximum = max(maximum,m)
                for a,b in zip(s,t):
                    total += abs(a)
                    residual += abs(a-b)
                    if a:
                        errors.append(abs((a-b)/a))
                dif = [a-b for a,b in zip(map(exp,softmax(t)),p)]
                value_errors.append(sum(dot(dif,col)**2 for col in zip(*vf[:i+1]))/D)
        logs = [0.]*N
        expected = 0.
        for s,t,actions in zip(ref,policy(stack),paths):
            kl,_,dp,_ = compare(s,t)
            expected -= kl
            logs = [a+dp[j] for a,j in zip(logs,actions)]
        peak = max(logs)
        weights = [exp(a-peak) for a in logs]
        ess = fsum(weights)**2/dot(weights,weights)
        check(1-1e-10 <= ess <= N+1e-10, "ESS")
        result[mode] = dict(crest=fsum(crests)/len(crests), rel=residual/total,
                            median=sorted(errors)[len(errors)//2], kl=fsum(kls)/len(kls),
                            maxlog=maximum, v_rmse=sqrt(fsum(value_errors)/len(value_errors)),
                            expected=expected, abslog=fsum(map(abs,logs))/N, ess=ess)
    check(result['post'] == result['H64'], "post signs ineffective")
    return result


if __name__ == '__main__':
    cert = dict(exact=exact(), synthetic={kind:study(kind) for kind in ('t3','spike')},
                checks=checks, failures=0)
    blob = json.dumps(cert,sort_keys=True,indent=2,allow_nan=False)+'\n'
    (ROOT/'NVFP4_ATTN_DRIFT_CERT.json').write_text(blob)
    print(blob,end='')
