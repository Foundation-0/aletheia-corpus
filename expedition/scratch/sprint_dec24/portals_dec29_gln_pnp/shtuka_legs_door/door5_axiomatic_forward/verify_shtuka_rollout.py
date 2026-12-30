"""Door 5C. CPU-only exact rollout and dual readback. Counts are scalar ring ops."""
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exact import Q, check, condition, congr, dot, eye, inv, kron, ldl, maxabs, mul, mv, sub, tr
from verify_axiomatic_shtuka_algo import examples, change, normalize, optimize, shear
from verify_shtukacondition_moduli import jet, position, windows

LENGTHS = (16, 64, 256, 1024)
I = eye(3)
X = (2,-1,3)
DEPTHS = ((0,0,0),(1,0,0),(2,1,0),(1,1,0),(0,0,0))
TYPES = ((0,0,1),(0,1,1),(-1,0,0),(-1,-1,0))


def adjoint(h,f):
    return mul(inv(h),mul(tr(f),h))


def block():
    fs = change(examples()["S4"][0],shear(3,1))
    raw,dim = optimize(fs)
    h = normalize(raw,1)
    check(dim==1 and condition(h)==315, "metric")
    d,u = ldl(h)
    check(d==(1,1,1), "frame")
    flags = tuple(jet(depth,u) for depth in DEPTHS)
    check(tuple(position(a,b) for a,b in zip(flags,flags[1:]))==TYPES, "typed leg")
    check(sum(map(sum,TYPES))==0 and max(abs(x) for v in TYPES for x in v)==1, "budget")
    cuts = tuple(range(1,max(LENGTHS)+1,4))
    all_flags = flags[:1]+flags[1:]*(len(cuts)//4)
    probes = windows(cuts,all_flags,TYPES*(len(cuts)//4),1+Q(1,max(LENGTHS)))
    print("full schedule",len(cuts),"legs",probes,"window probes")
    # Trace self-duality on End(V), row-major vectorization.
    gram = kron(h,inv(h))
    pairing = tuple(tuple(int((i%3)*3+i//3==j) for j in range(9)) for i in range(9))
    check(congr(inv(gram),pairing)==gram, "trace polar")
    for a in fs:
        check(adjoint(h,a)==inv(a), "inverse")
        for b in fs:
            check(adjoint(h,mul(a,b))==mul(adjoint(h,b),adjoint(h,a)), "anti-involution")
            check(congr(h,mul(a,b))==h, "product")
    # Four distinct types index a finite dictionary of reversible payload gates.
    return h, flags, dict(zip(TYPES,(fs[0],fs[1],fs[2],fs[0]),strict=True))


def signed_permutation(seed):
    rng = Random(seed)
    rows = list(I)
    rng.shuffle(rows)
    return tuple(tuple(rng.choice((-1,1))*x if x else 0 for x in row) for row in rows)


def rollout(case,h,flags,gates,sparse):
    """State machine plus a separate full operator audit of each prefix."""
    fwd = tied = true = I
    active = operations = k = 0
    state = (flags[0],X)
    gram_peak = tied_peak = energy_peak = true_peak = 0
    e0 = dot(X,mv(h,X))
    backward = {f:adjoint(h,f) for f in gates.values()}
    exact = {f:inv(f) for f in gates.values()}
    rows = []
    for step in range(1,max(LENGTHS)+1):
        old = state
        if not sparse or (step-1)%4 == 0:
            f = gates[TYPES[k]]
            # Deployed arithmetic kernel. Three dot products of length three.
            y = []
            for row in f:
                acc = row[0]*state[1][0]
                operations += 1
                for i in (1,2):
                    acc += row[i]*state[1][i]
                    operations += 2
                y.append(acc)
            state = (flags[k+1],tuple(y))
            active += 1
            k = (k+1)%4
            # Instrumentation only, excluded from deployment counts.
            fwd = mul(f,fwd)
            tied = mul(tied,backward[f])
            true = mul(true,exact[f])
            check(mv(fwd,X)==state[1], "payload")
            gram_peak = max(gram_peak,maxabs(sub(congr(h,fwd),h)))
            tied_peak = max(tied_peak,maxabs(sub(mul(tied,fwd),I)))
            true_peak = max(true_peak,maxabs(sub(mul(true,fwd),I)))
            energy_peak = max(energy_peak,abs(dot(state[1],mv(h,state[1]))-e0))
        else:
            check(state is old, "nonidentity on silent interval")
        if step in LENGTHS:
            check(state[0]==flags[0] and k==0 and not true_peak, "open cycle or inverse")
            check(operations==15*active and active==(step//4 if sparse else step), "cost")
            if case == "A":
                check(gram_peak==tied_peak==energy_peak==0, "non-isometric rollout")
            else:
                check(min(gram_peak,tied_peak,energy_peak)>0, "null failed to drift")
            final = maxabs(sub(congr(h,fwd),h))
            inv_end = maxabs(sub(mul(tied,fwd),I))
            row = (case,step,active,operations,gram_peak,final,energy_peak,tied_peak,inv_end,true_peak)
            print(*row)
            rows.append(row)
    return rows


def main():
    h,flags,gates = block()
    p = signed_permutation(425)
    null = {t:congr(f,p) for t,f in gates.items()}
    null_h = congr(h,p)
    check(null_h!=h and condition(null_h)==condition(h)
          and all(congr(null_h,f)==null_h for f in null.values()), "matched change of frame")
    residual = ((1,1,0),(0,1,0),(0,0,1))
    dense = dict.fromkeys(TYPES,residual)
    print("h", *[tuple(map(int,r)) for r in h], "null P",*p)
    print("case L active ops gram_peak gram_end energy_peak tied_peak tied_end true_peak")
    rollout("A",h,flags,gates,True)
    rollout("B",h,flags,dense,False)
    rows = rollout("C",h,flags,null,True)
    rollout("B_sparse",h,flags,dense,True)
    check(len({row[4] for row in rows[1:]})==1, "finite-group drift control")
    print("PASS exact active arithmetic and prefix audits")


if __name__ == "__main__":
    main()
