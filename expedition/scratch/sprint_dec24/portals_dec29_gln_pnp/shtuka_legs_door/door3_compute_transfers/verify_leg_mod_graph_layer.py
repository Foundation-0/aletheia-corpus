"""Typed S3 path updates, paired perturbations, residual attention and controls."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import permutations, product
from random import Random


def check(ok, name):
    if not ok:
        raise ArithmeticError(name)


G = tuple(permutations(range(3)))
MUL = tuple(tuple(G.index(tuple(a[b[i]] for i in range(3))) for b in G) for a in G)
UNIT = tuple(tuple(int(i==j) for j in range(6)) for i in range(6))
DEPTH = 8


def pratt(seq):
    """Simultaneous bounded-order pass, with explicit bottom/top sentinels."""
    n = len(seq)
    t = (n-1).bit_length()
    gaps = sorted({2**a*3**b for a,b in product(range(t),repeat=2) if 2**a*3**b<n},
                  reverse=True)
    y = list(seq)
    for h in gaps:
        check(all(y[i]<=y[i+s] for s in (2*h,3*h) for i in range(n-s)), "ordered inputs")
        z = [min(y)]*h+y+[max(y)]*h
        y = [max(z[i],min(z[i+h],z[i+2*h])) for i in range(n)]
    return y


@dataclass(frozen=True, order=True)
class Site:
    lane: int
    step: int


@dataclass(frozen=True)
class Leg:
    src: Site
    dst: Site
    label: int


@dataclass(frozen=True)
class Slot:
    payload: tuple
    slack: int


def advance(bank, leg):
    """Pure update of one path bank, with occupancy and resource checks."""
    a,b,g = leg.src,leg.dst,leg.label
    if (a not in bank or b in bank or a.lane not in (0,1) or
            b != Site(a.lane,a.step+1) or type(g) is not int or g not in range(6)):
        raise ValueError("invalid leg")
    x = bank[a]
    if (x.slack<=0 or a.step<0 or x.slack+a.step!=DEPTH or len(x.payload)!=6
            or min(x.payload)<0 or sum(x.payload)!=1):
        raise ValueError("invalid slot")
    out = [0]*6
    for i,v in enumerate(x.payload):
        out[MUL[g][i]] = v
    result = {s:v for s,v in bank.items() if s!=a}
    result[b] = Slot(tuple(out),x.slack-1)
    check(result[b].slack>=0 and result[b].slack+b.step==DEPTH and sum(out)==1,
          "slack and mass")
    return result


def filtered_algebra():
    # Support filtration in Q[S3]. Cancellation can only reduce support,
    # so the set-product check covers all rational coefficients.
    lengths = {0:0}
    for d in (1,2,3):
        for g in (1,2):
            for h in list(lengths):
                if lengths[h]<d:
                    lengths.setdefault(MUL[g][h],d)
    check(sorted(lengths.values())==[0,1,1,2,2,3],"word lengths")
    sets = [tuple(i for i in range(6) if mask>>i&1) for mask in range(64)]
    def degree(S):
        return max((lengths[x] for x in S),default=0)
    for S,T in product(sets,repeat=2):
        combined = {MUL[x][y] for x in S for y in T}
        check(degree(combined)<=degree(S)+degree(T), "filtered composition")
    print("filtered algebra identity_degree=0 support_products=4096/4096")


def tensor_checks():
    for n in range(1,9):
        for seq in product((0,1),repeat=n):
            check(pratt(seq)==sorted(seq), "Pratt network")
    check(MUL[1][2]!=MUL[2][1], "noncommutativity")
    # States supported on a named site are fixed by pointwise stabilizers.
    for T in ((0,), (1,), (0,1)):
        state = {s:s+1 for s in T}
        for p in permutations(range(4)):
            if all(p[s]==s for s in T):
                check({p[s]:v for s,v in state.items()}==state,"support")
    a,b = Site(0,0),Site(1,0)
    joint = set()
    for u,v in product(range(6),repeat=2):
        joint.add(tuple(i*j for i in UNIT[u] for j in UNIT[v]))
        bank = {a:Slot(UNIT[u],DEPTH), b:Slot(UNIT[v],DEPTH)}
        for g,h in product(range(6),repeat=2):
            e,f = Leg(a,Site(0,1),g),Leg(b,Site(1,1),h)
            left = advance(advance(bank,e),f)
            right = advance(advance(bank,f),e)
            check(left==right==advance({a:bank[a]},e)|advance({b:bank[b]},f),"interchange")
    check(len(joint)==6*6 and all(sum(y)==1 for y in joint), "tensor basis rank")
    rejected = 0
    for leg in [Leg(a,b,0),Leg(a,Site(0,2),1),Leg(a,Site(0,1),6),
                Leg(Site(0,DEPTH),Site(0,DEPTH+1),0)]:
        try:
            advance({leg.src:Slot(UNIT[0],DEPTH-leg.src.step)},leg)
        except ValueError:
            rejected += 1
    check(rejected==4,"negative tests")
    print("3D Pratt binary=510/510 tensor_rank=36 interchange=1296/1296 invalid=4/4")


def blend(a,b):
    return tuple((3*x+y)/Q(4) for x,y in zip(a,b))


def mix(mode, a, b):
    # One uniform two-token attention head, Q=K=0 and V=identity.
    # Common positive scaling keeps each slot a probability vector.
    if mode in ("local","scrambled"):
        return a,b
    if mode=="masked":
        return tuple((x+x)/Q(2) for x in a),tuple((x+x)/Q(2) for x in b)
    if mode=="one_way":
        return a,blend(b,a)
    if mode=="mean":
        mean = tuple((x+y)/Q(2) for x,y in zip(a,b))
        return mean,mean
    check(mode in ("residual","inverse"),"mixer")
    x,y = blend(a,b),blend(b,a)
    if mode=="inverse":
        # Exact inverse on the two token axis.
        def undo(p,q):
            return tuple((3*u-v)/Q(2) for u,v in zip(p,q))
        return undo(x,y),undo(y,x)
    return x,y


def evaluate(mode, words):
    bank = {Site(i,0):Slot(UNIT[0],DEPTH) for i in (0,1)}
    states = []
    # Same labels, positions, depth and two moves per round. The scrambled
    # negative exchanges lane routing on odd steps without changing degree.
    for t, pair in enumerate(words):
        for i in (0,1):
            idx = 1-i if mode=="scrambled" and t%2 else i
            leg = Leg(Site(i,t),Site(i,t+1),pair[idx])
            bank = advance(bank,leg)
        sites = Site(0,t+1),Site(1,t+1)
        values = mix(mode,*(bank[s].payload for s in sites))
        for s,v in zip(sites,values):
            check(min(v)>=0 and sum(v)==1, "mixed mass")
            bank[s] = Slot(v,bank[s].slack)
        states.append(values)
    check(all(x.slack==0 for x in bank.values()), "fuel consumed")
    return states


def reference(words):
    # Independent image tracking, without the multiplication table.
    ans = []
    for i in range(2):
        out = []
        for source in range(3):
            for pair in words:
                source = G[pair[i]][source]
            out.append(source)
        ans.append(G.index(tuple(out)))
    return ans


def unique_correct(vec, idx):
    return all(vec[idx]>v for j,v in enumerate(vec) if j!=idx)


def benchmark():
    modes = ("local","masked","scrambled","one_way","residual","inverse","mean")
    trials = 256
    counters = {mode:[0]*5 for mode in modes}
    # No tuning or training. Use the same generated streams for every arm.
    for seed in range(29031,29031+trials):
        rng = Random(seed)
        words = [(rng.randrange(6),rng.randrange(6)) for _ in range(DEPTH)]
        # Random label order per lane, no resampling of labels.
        keys = [(rng.getrandbits(32),j) for j in range(DEPTH)]
        check(pratt(keys)==sorted(keys),"Pratt event order")
        words = [words[j] for _,j in pratt(keys)]
        changed = [(a,(b+1)%6) for a,b in words]
        truth = [reference(words[:t+1]) for t in range(DEPTH)]
        baseline = evaluate("local",words)
        for mode in modes:
            run = evaluate(mode,words) if mode!="local" else baseline
            twin = evaluate(mode,changed)
            if mode in ("masked","inverse"):
                check(run==baseline,"exact dense rescue")
            if mode=="one_way":
                check(all(x[0]==y[0] for x,y in zip(run,baseline)), "old lane protected")
            c = counters[mode]
            c[0] += all(v[i]==UNIT[t[i]] for v,t in zip(run,truth) for i in range(2))
            c[1] += sum(run[-1][i]==UNIT[truth[-1][i]] for i in range(2))
            c[2] += sum(unique_correct(run[-1][i],truth[-1][i]) for i in range(2))
            c[3] += sum(v[0]!=w[0] for v,w in zip(run,twin))
            c[4] += sum(not unique_correct(v[i],t[i]) for v,t in zip(run,truth) for i in range(2))
            if mode=="local":
                check(all(v[i]==UNIT[t[i]] for v,t in zip(run,truth) for i in range(2)),"oracle")
    print("heldout seeds=29031..29286 depth=8 paths/256 final_exact/512 unique_top1/512 "
          "old_changed/2048 all_step_top1_errors/4096")
    for mode,c in counters.items():
        print(mode,*c)
    check(counters["local"]==[256,512,512,0,0] and counters["one_way"][3]==0,
          "zero interference")
    check(counters["residual"][3]>0 and counters["scrambled"][2]<512, "control sensitivity")
    # Persistent different symbols followed by identities attain the sharp
    # one-way retention threshold. The old lane never changes.
    words = [(0,1)]+[(0,0)]*(DEPTH-1)
    run = evaluate("one_way",words)
    for t,(old,new) in enumerate(run,1):
        keep = Q(3,4)**t
        check(old==UNIT[0] and new[1]==keep and new[0]==1-keep and
              unique_correct(new,1)==(2*keep>1), "sharp retention")
    # A zero off-block is insufficient when a second path normalizes jointly.
    def joint_norm(old,new):
        return Q(old,abs(old)+abs(new))
    check(joint_norm(1,1)==Q(1,2) and joint_norm(1,2)==Q(1,3), "shared side path")
    print("identity mixer + joint L1 old readout=1/2 vs 1/3")
    print("PASS 3D one_way worst new retention t=2:9/16 t=3:27/64 t=8:6561/65536")


if __name__ == "__main__":
    filtered_algebra()
    tensor_checks()
    benchmark()
