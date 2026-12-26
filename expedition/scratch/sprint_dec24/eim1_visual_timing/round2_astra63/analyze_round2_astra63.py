"""Round 2. Read only ../artifacts, write tables beside this file. CPU, no network."""
import os
os.environ.update(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", OMP_NUM_THREADS="1",
                  OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
import ast
import csv
import json
import math
import re
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import accumulate, combinations, product
from math import comb, cos, factorial, gcd, isqrt, pi, sin, sqrt
from pathlib import Path

import numpy as np
import subprocess
from scipy.ndimage import map_coordinates
from scipy.signal import fftconvolve, find_peaks

HERE = Path(__file__).resolve().parent
ART = HERE.parent / "artifacts"
ROOTS = ("A", "AB", "ABCD", "story.AB", "story.ABCD")
PRODUCTS = []


def check(ok, *msg):
    if not ok:
        raise ValueError(msg)


def eq(a, b, *msg):
    check(a == b, *msg, a, "expected", b)


def write(name, rows):
    with (HERE / name).open("w", newline="", encoding="utf8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    PRODUCTS.append(name)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inventory():
    check(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(Path(__file__).read_text()))))
    manifest = ART / "MANIFEST.json"
    eq(digest(manifest), "e0f769c1b0b14a6d26d2ba1348770303493b2f660427681c42c0dd7a214a8cad")
    files = json.loads(manifest.read_text())["files"]
    eq({p.relative_to(ART).as_posix() for p in ART.rglob("*") if p.is_file()},
       {f["relpath"] for f in files} | {"MANIFEST.json"})
    for f in files:
        eq(digest(ART / f["relpath"]), f["sha256"])
    print("inputs", len(files), "verified, manifest", digest(manifest))


def area(v):
    # Normalized extension with a 1/(2N) turn per beat, r going from 6 to 1.
    n = sum(v)
    r = [6*n - 5*k for k in accumulate(v, initial=0)]
    return F(sum(a*a + a*b + b*b for a, b in zip(r, r[1:])), 3*n**3)


def program(root):
    B = len(root.split(".")[-1])
    g = B if "." in root else 1
    return B, [(i, b) for k in range(0, 4, g) for b in (0, 1) for i in range(k, k+g)]


def rhythms(buf):
    # Every mask specifies one factorization, independent of the page data.
    for mask in range(128):
        cuts = [0] + [j+1 for j in range(7) if mask >> j & 1] + [8]
        if all(len(set(buf[a:b])) == b-a for a, b in zip(cuts, cuts[1:])):
            yield tuple(b-a for a, b in zip(cuts, cuts[1:]))


def compact(seq):
    return "".join(map(str, seq))


def times(word):
    now, t = 0, []
    for c in word:
        if c == "a":
            t.append(now)
        else:
            now += 1
    return now, t


def measure(root, v, pages, blocked):
    B, ops = program(root)
    w = "".join("a"*x+"w" for x in v)
    T, starts = times(w)
    d = dict(zip(ops, starts))
    ins, outs = ([d[i, b] for i in range(4)] for b in (0, 1))
    holds = [o-i-1 for i, o in zip(ins, outs)]
    H = sum(holds)
    cuts = [sum(i <= t < o for i, o in zip(ins, outs)) for t in range(T)]
    reserved = [sum(i <= t <= o for i, o in zip(ins, outs)) for t in range(T)]
    q = list(accumulate(1-2*b for _, b in ops))
    eq(cuts, [q[k-1] for k in accumulate(v)])
    eq(sum(cuts), H+4)
    eq(sum(reserved), H+8)
    # Longest path with one ordered event per operation and a latched boundary bit.
    prev, lane, graph = 0, {}, []
    for j, (i,b) in enumerate(ops):
        boundary = int(j in set(accumulate(v)))
        prev = max(prev+boundary,lane.get(i%B,0))
        graph.append(prev)
        lane[i%B] = prev+1
    eq(graph, starts)
    # Incomplete work R=8-k, integrated exactly under linear progress.
    backlog = [8-x for x in accumulate(v,initial=0)]
    first = sum(F(a+b,2) for a,b in zip(backlog,backlog[1:]))
    second = sum(F(a*a+a*b+b*b,3) for a,b in zip(backlog,backlog[1:]))
    eq(8*area(v), T+F(5,4)*first+F(25,64)*second)
    eq([r-x for r, x in zip(reserved, v)], [sum(i < t < o for i, o in zip(ins, outs)) for t in range(T)])
    check(min(holds) >= 0 and max(reserved) <= B)
    key = root+w+"r"
    eq(pages[key]["caption"].split(".")[0], ", ".join(map(str, v)))
    counts = Counter(blocked[root+w[:k]] for k in range(len(w)))
    eq(counts["wait"], T)
    eq(counts["end"], 1)
    check(counts["reuse"]+1<=T)
    eq(counts["end"]+counts["reuse"]+counts["both"], 8)
    return dict(program=root, rhythm=compact(v), T=T, B=B, H=H, peak_live=max(cuts),
                peak_reserved=max(reserved), area_pi=area(v), ask_blocked=1+counts["reuse"],
                wait_blocked=T, ask_reuse=counts["reuse"], optional_waits=T-1-counts["reuse"],
                inputs=compact(ins), outputs=compact(outs), holds=compact(holds),
                live_after=compact(cuts), reserved_during=compact(reserved),
                unused_lane_beats=B*T-8, issue_pairs=sum(comb(x, 2) for x in v),
                page=key, drawing=pages[key]["plot"]["drawing"])


def pareto(rows, extra=()):
    def score(r):
        return tuple(r[x] for x in ("T", "B", "H", "area_pi", *extra))
    def dominates(a, b):
        return a != b and all(i <= j for i, j in zip(a, b))
    return [r for r in rows if not any(dominates(score(q), score(r)) for q in rows)]


def moment_proof(vs, rows):
    by_area = defaultdict(list)
    by_T = defaultdict(list)
    polygon = defaultdict(list)
    for v in sorted(vs):
        T = len(v)
        z = [4-x for x in accumulate(v, initial=0)]
        U = sum(z)
        V = sum(a*a+a*b+b*b for a, b in zip(z, z[1:]))
        D = sum(x*x for x in v)
        eq(1536*area(v), 2352*T + 840*U + 25*V)
        eq(2*V, 96+6*sum(x*x for x in z[1:-1])-D)
        eq(area(v)-area(v[::-1]), F(35, 32)*U)
        check(0 <= V <= 132)
        by_area[area(v)].append(compact(v))
        # Radius in 1/128 units, at each 1/16 beat substep.
        radii = [768-5*(16*k+x*j) for k,x in zip(accumulate(v,initial=0),v) for j in range(16)]+[128]
        Q = F(sum(a*b for a,b in zip(radii,radii[1:])),128**2)
        eq(Q,128*area(v)-F(25*D,64*48))
        polygon[Q].append(compact(v))
        by_T[T].append((D, area(v)))
    for t, group in sorted(by_T.items()):
        ds, a = zip(*group)
        check(max(ds)-min(ds) < 12)
        print("T", t, "counts", len(group), "D", min(ds), max(ds), "area", min(a), max(a))
    check(max(x[1] for x in by_T[2]) < min(x[1] for x in by_T[7]))
    check(max(x[1] for x in by_T[3]) < min(x[1] for x in by_T[8]))
    triples = defaultdict(list)
    for z in combinations(range(-3, 4), 3):
        triples[sum(z), sum(x*x for x in z)].append(z)
    eq([l for l in triples.values() if len(l) > 1], [[(-3, 1, 2), (-2, -1, 3)]])
    collisions = {x: sorted(y) for x, y in by_area.items() if len(y) > 1}
    eq(collisions, {F(11383, 1536): ["1412", "2141"], F(6905, 768): ["13112", "21131"]})
    eq((len(vs), len(by_area)), (108, 106))
    eq(sorted(l for l in polygon.values() if len(l)>1),sorted(collisions.values()))
    print("area collisions", collisions)
    for key in ("H", "peak_live", "peak_reserved", "ask_blocked", "T", "issue_pairs"):
        counts = defaultdict(set)
        conditional = defaultdict(set)
        for r in rows:
            counts[r["area_pi"]].add(r[key])
            conditional[r["program"], r["area_pi"]].add(r[key])
        eq(sum(len(x)>1 for x in counts.values()),
           dict(H=34,peak_live=34,peak_reserved=34,ask_blocked=33,T=0,issue_pairs=0)[key])
        check(all(len(x)==1 for x in conditional.values()))
        print("ambiguous areas", key, sum(len(x)>1 for x in counts.values()),
              "with program", sum(len(x)>1 for x in conditional.values()))
    eq(sum(sum((2*j+1-len(v))*x for j,x in enumerate(v))==0 for v in vs), 18)


def vectors(nodes, rows):
    verified = set()
    def test(h, pts):
        eq(nodes[h]["stroke"], pts, h)
        verified.add(h)
    def polar(b, r):
        return [.5+2*r*sin(b*pi/4), .5-r*cos(b*pi/4)]
    test(0, [[.5, .5]])
    for h, r in enumerate([.275, .925, 1, 6, 6.075, 7.65, 7.7], 1):
        test(h, [polar(j/20, r) for j in range(161)])
    for j in range(128):
        length = .13 if j%4 else (.25 if j%16 else .35)
        test(8+j, [polar(j/16, r) for r in (6.075, 6.075+length)])
    base, used, dots = {}, set(), set()
    h = 136
    for b, k in product(range(8), range(9)):
        for d in range(1, min(4, 8-k)+1):
            test(h, [polar(b+m/16, 6-5*(k+d*m/16)/8) for m in range(17)])
            base[b,k,d] = h
            h += 1
        test(h, [polar(b, 6-5*k/8)])
        h += 1
    for row in rows:
        v = list(map(int, row["rhythm"]))
        parts = nodes[row["drawing"]]["parts"]
        eq((parts[0], len(parts)), (426, 2*len(v)+2))
        for b,k in enumerate(accumulate(v, initial=0)):
            dots.add((b%8,k))
            test(parts[1+len(v)+b], [polar(b, 6-5*k/8)])
            if b < len(v):
                e = b,k,v[b]
                used.add(e)
                test(parts[1+b], nodes[base[e]]["stroke"])
    eq(used, {e for e in base if e[0] <= e[1] <= 4*e[0]})
    eq((len(base),len(used),len(dots)), (208,72,33))
    h = 438
    for j in range(65):
        x = .5+j/2
        if j%8 == 0:
            test(h, [[x,-2],[x,11.5]])
            h += 1
        length = .15 if j%4 else (.25 if j%8 else .5)
        test(h, [[x,-1.5],[x,-1.5-length]])
        h += 1
    for h, y in ((512,-1.5),(513,11.5),(518,0)):
        test(h, [[.5,y],[32.5,y]])
    for b in (0,1):
        p = [[2.5-2*cos(i*pi/24),(2*b-1)*sin(i*pi/24)] for i in range(25)]
        test((521,528)[b], p)
        test(522, [p[0]])
        test((523,529)[b], [p[-1]])
        for h, x in zip([556, *range(584,608)] if b else range(556,581), p):
            test(h, [x])
    test(668, [[.5,-1.8],[.5,11]])
    test(669, [[.5,-2],[.5,11.5]])
    for h in [*range(689,709),710,711]:
        test(h, [[.5,0]])
    test(709, [[-.16,0],[1.16,0]])
    eq(verified, {i for i, o in enumerate(nodes) if "stroke" in o})
    eq((len(verified), sum(len(nodes[h]["stroke"]) for h in verified)), (677,6533))
    print("vertices 6533 residual 0.0, used arcs/dots", len(used), len(dots))


def clocks(pages, nodes, states, blocked, rows):
    named = dict(first=("A","aw"*8), imagine=("AB",""), count=("ABCD","aw"+"aaw"*3+"aw"),
                 story=("story.AB",""), last=("story.ABCD","aaaaw"*2))
    records, clocks_used = set(), set()
    traces, visible = [], {}
    stats = defaultdict(Counter)
    for key, (root,w) in {**named, **states}.items():
        now, t = times(w)
        B, ops = program(root)
        lanes = {1:[5], 2:[4,7], 4:[1,4,7,10]}[B]
        n = len(t)
        t += list(range(now+int(w.endswith("a")), now+int(w.endswith("a"))+8-n))
        ptr = nodes[pages[key]["plot"]["drawing"]]["parts"][-1]
        clocks_used.add(ptr)
        g = nodes[ptr]
        eq((g["at"],g["name"],g["ink"]), ([4*now,0],"'clock'",nodes[426]["ink"]))
        parts = g["parts"]
        status = blocked.get(key, "named" if key in named else "finished")
        eq(parts[:-12], [672] if key in blocked else [])
        for j, ((i,b), h) in enumerate(zip(ops, parts[-12:-4])):
            obj = nodes[h]
            ink = None if j<n else ("one" if j==n and key in blocked else "quiet")
            if key == "count":
                ink = "one" if b==0 or i==3 else "quiet"
            eq((obj["name"],obj["at"],obj["ink"],obj["parts"][0]),
               (str((i+1,b)),[4*(t[j]-now),lanes[i%B]],ink,((525,531) if j<n else (582,609))[b]))
        kinds = []
        for i, h in enumerate(parts[-4:]):
            records.add(h)
            o = nodes[h]
            a,c = (ops.index((i,b)) for b in range(2))
            if a>=n:
                phase = "-"
            elif t[a]==now:
                phase = "I"
            elif c>=n:
                phase = "H"
            elif t[c]==now:
                phase = "O"
            else:
                phase = "."
            kinds.append(phase)
            eq((o["name"],o["at"]["time"],o["parts"]),
               (str(i+1),now,[713] if phase in "IHO" else [546]))
            q = []
            for b,j in enumerate((a,c)):
                for m in range(25):
                    u = pi*m/24
                    s = round(t[j]+(1-cos(u))/2,3)
                    q.append([s,round(4*(s-now),3),round(lanes[i%B]+(2*b-1)*sin(u),3)])
            eq(o["at"]["steps"], q, key, h)
        lit = {i for i,c in enumerate(kinds) if c in "IHO"}
        visible[key] = lit
        eq(pages[key]["plot"]["text"].count("✶"), len(lit))
        stats[status].update(kinds)
        stats[status]["pages"] += 1
        traces.append(dict(page=key,beat=now,asks=n,status=status,tile_phases=compact(kinds),
                           visible=len(lit),records=" ".join(map(str,parts[-4:]))))
    eq(len(traces), 766)
    eq(len(clocks_used), 764)
    eq(records, {h for h,n in enumerate(nodes) if isinstance(n["at"],dict)})
    gaps = Counter()
    for h in records:
        o = nodes[h]
        st = o["at"]["steps"]
        gaps[int(st[25][0]-st[24][0]), o["parts"]==[713]] += 1
    eq([gaps[j,True]+gaps[j,False] for j in range(4)], [221,132,59,87])
    eq((len(records),sum(gaps[j,True] for j in range(4))), (499,206))
    eq(Counter(len(x) for k,x in visible.items() if k in blocked), {0:27,1:265,2:177,3:68,4:65})
    print("gap/visible", sorted(gaps.items()))
    for k,v in sorted(stats.items()):
        print("clock", k, v["pages"], "I H O", v["I"],v["H"],v["O"])
    changes = Counter()
    for key in blocked:
        root,w = states[key]
        ops = program(root)[1]
        m = w.count("a")
        for a in "aw":
            if key+a not in states:
                continue
            old, new = visible[key],visible[key+a]
            if a=="a":
                i,b = ops[m]
                eq(new, old | ({i} if b==0 else set()))
                check((i in old)==bool(b))
            else:
                start = m-len(w.split("w")[-1])
                eq(new, old-{i for i,b in ops[start:m] if b})
            changes[a,len(new)-len(old)] += 1
    eq(changes,{("a",0):305,("a",1):73,("w",0):56,("w",-1):214,("w",-2):73,("w",-3):27,("w",-4):8})
    print("edge delta lights", sorted(changes.items()))
    eq(sum(changes.values()),756)
    # A terminal path sampled just before each Wait reconstructs all reservations.
    lookup = {r["page"]:r["tile_phases"] for r in traces}
    for r in rows:
        w = r["page"][len(r["program"]):-1]
        frames = [lookup[r["program"]+w[:i]] for i,c in enumerate(w) if c=="w"]
        eq(sum(x.count("H") for x in frames),r["H"])
        eq(compact(sum(c in "IHO" for c in x) for x in frames),r["reserved_during"])
    write("wavefronts.csv",traces)


def dial():
    raw = json.loads((ART/"bronze_dial_full.json").read_text())
    p, nodes = raw["pages"],raw["plots"]
    eq((len(p),len(nodes),len({q["plot"]["drawing"] for q in p.values()})), (926,3158,873))
    eq(sum("writing" in g for g in nodes),31)
    eq(sum("parts" in g for g in nodes),2450)
    states,blocked,rows,vs = {},{},[],set()
    expected = dict(opening=["first"],first=["imagine"],imagine=list(ROOTS[:3]),
                    count=["story"],story=list(ROOTS[3:]),last=[])
    for root, total, unary in zip(ROOTS,(1,8,8,34,108),(8,23,23,54,116)):
        B,ops = program(root)
        buf = [i%B for i,b in ops]
        schedules = list(rhythms(buf))
        vs.update(schedules)
        eq(len(schedules), total)
        words = ["".join("a"*d+"w" for d in v) for v in schedules]
        pref = sorted({w[:i] for w in words for i in range(len(w)+1)})
        counts = Counter()
        for w in pref:
            k = root+w
            states[k] = (root,w)
            if w in words:
                expected[k] = [k+"r"]
                expected[k+"r"] = ["last","story"] if "." in root else ["count","imagine"]
                continue
            eq([c["label"] for c in p[k]["choices"]], ["Ask","Wait"])
            n = w.count("a")
            m = len(w.split("w")[-1])
            cause = "wait" if not m else "end" if n==8 else "reuse" if buf[n] in buf[n-m:n] else "both"
            blocked[k] = cause
            counts[cause] += 1
            expected[k] = [k+"a" if cause in ("wait","both") else None, k+"w" if m else None]
        eq((counts["wait"],counts["end"],counts["reuse"],counts["both"]), (unary,total,unary-total,total-1))
        sub = [measure(root,v,p,blocked) for v in schedules]
        local = pareto(sub)
        eq(len(local),1)
        print(root, "states", sorted(counts.items()), "front", local[0]["rhythm"],local[0]["area_pi"],
              "sums H/blocked A/W", *[sum(r[j] for r in sub) for j in ("H","ask_blocked","wait_blocked")])
        for r in sub:
            r["local_front"] = int(r in local)
        rows.extend(sub)
    eq({k:[c["to"] for c in o["choices"]] for k,o in p.items()},expected)
    eq(sum(bool(k) for s in expected.values() for k in s),1241)
    eq((len(blocked),len(rows)), (602,159))
    eq([sum(r[k] for r in rows) for k in ("ask_blocked","wait_blocked","H")],[308,833,586])
    eq([sum(r["T"]==t for r in rows) for t in range(2,9)],[1,12,32,47,42,20,5])
    seen, stack = set(), ["opening"]
    while stack:
        k = stack.pop()
        if k not in seen:
            seen.add(k)
            stack.extend(x for x in expected[k] if x)
    eq(seen,set(p))
    front = pareto(rows)
    eq([r["rhythm"] for r in front],["11111111","2222","44"])
    eq([(r["H"],r["peak_live"]) for r in rows if r["rhythm"]=="2222"],[(0,2),(4,4)])
    for r in rows:
        r["global_front"] = int(r in front)
    extended = pareto(rows,("peak_live",))
    eq({(r["program"],r["rhythm"]) for r in extended if r not in front},
       {("AB","12221"),("story.AB","12221"),("story.ABCD","242"),("story.ABCD","341")})
    eq(pareto(rows,("peak_reserved",)),front)
    for r in rows:
        r["front_with_live"] = int(r in extended)
    eq([r["program"] for r in rows if r["inputs"]=="0123" and r["outputs"]=="1234"],
       ["AB","ABCD","story.AB"])
    eq([sum(v==v[::-1] for v in rhythms(list(s))) for s in ("ABABABAB","ABCDABCD")],[8,14])
    write("schedules.csv",rows)
    moment_proof(vs,rows)
    vectors(nodes,rows)
    clocks(p,nodes,states,blocked,rows)
    return rows


def fifo_words(N, B, i=0, o=0, prefix=()):
    if o==N:
        yield prefix
    if i<N and i-o<B:
        yield from fifo_words(N,B,i+1,o,prefix+((i,0),))
    if o<i:
        yield from fifo_words(N,B,i,o+1,prefix+((o,1),))


def asap(order,B,L,P):
    # Earliest nondecreasing starts under this order. P independent ports each way.
    free = [0]*B
    last = 0
    t = [[],[]]
    for i,b in order:
        eq(i,len(t[b]))
        check((len(t[0])-len(t[1])>0) if b else (len(t[0])-len(t[1])<B))
        last = max(last,free[i%B],t[b][-P]+1 if i>=P else 0)
        t[b].append(last)
        free[i%B] = last+(1 if b else L)
    return t


def packed_times(N,B,L,P):
    return [max(j*(L+1)+(i-j*B)//P for j in range(i//B+1)) for i in range(N)]


def decision_tree(order,B,L,P):
    # Each state has a unique history. Count forced empty clock ticks separately.
    counts = Counter()
    def visit(k,t,used,ports,ready):
        if k<len(order):
            i,b = order[k]
            lane = i%B
            enabled = t>=ready[lane] and ports[b]<P
        else:
            enabled = False
        if not enabled and not used:
            if k == len(order):
                counts["leaf"] += 1
                return
            counts["idle"] += 1
            visit(k,t+1,0,(0,0),ready)
            return
        counts["both" if used and enabled else "wait" if enabled else "ask"] += 1
        if enabled:
            fresh, cap = list(ready),list(ports)
            fresh[lane] = t+(1 if b else L)
            cap[b] += 1
            visit(k+1,t,used+1,tuple(cap),tuple(fresh))
        if used:
            visit(k,t+1,0,(0,0),ready)
    visit(0,0,0,(0,0),(0,)*B)
    eq(counts["ask"], counts["wait"])
    eq(counts["both"], counts["leaf"]-1)
    return counts


def dma(rows):
    # Independent check over all admissible in/out FIFO interleavings.
    tested = words = trees = 0
    for N in range(1,8):
        for B in range(1,6):
            orders = list(fifo_words(N,B))
            for L, P in product((1,2,3,5), (1,2,3,5)):
                comp = packed_times(N,B,L,P)
                best = min(asap(seq,B,L,P)[1][-1]+1 for seq in orders)
                eq(best,comp[-1]+L+1)
                tested += 1
                words += len(orders)
                if N<=4:
                    for seq in orders:
                        decision_tree(seq,B,L,P)
                        trees += 1
    print("DMA exhaustive",tested,"parameter sets",words,"orders",trees,"trees")
    print("N1 L3 forced ticks",sorted(decision_tree(((0,0),(0,1)),1,3,1).items()))
    for N,B,L,P in product(range(1,33),range(1,10),range(1,10),range(1,8)):
        last = packed_times(N,B,L,P)[-1]
        m = N-1
        strict = N>1 and B>1 and (L>1 or (P>1 and (B>2 or m%2==1)))
        eq(last < m*L,strict,(N,B,L,P))
        if B>=P*(L+1):
            eq(last,m//P)
        # Continuous full-port demand repeats indefinitely iff every residue fits.
        eq(all((i+B)//P>=i//P+L+1 for i in range(P)),B>=P*(L+1))
        if P>=B:
            eq(last, (m//B)*(L+1))
        if P==1:
            eq(last, m + (m//B)*max(0,L+1-B))
    table = []
    for N,B,L,P in product((4,7,16,32), (1,2,3,4,8), (1,2,4,8), (1,2,4,8)):
        first = list(product(range(N),range(2)))
        batch = [(i,b) for a in range(0,N,B) for b in (0,1) for i in range(a,min(a+B,N))]
        x = packed_times(N,B,L,P)
        reorder = sorted(first,key=lambda ib:(x[ib[0]]+L*ib[1], -ib[1], ib[0]))
        for policy,cap,seq in (("first",B,first),("double",2*B,first),("batch",B,batch),
                               ("retime",B,reorder)):
            ins, outs = asap(seq,cap,L,P)
            T = outs[-1]+1
            H = sum(o-i-1 for i,o in zip(ins,outs))
            v = [0]*T
            q = [0]*T
            for i,o in zip(ins,outs):
                check(o-i>=L)
                v[i] += 1
                v[o] += 1
                for t in range(i,o+1):
                    q[t] += 1
            check(max(q)<=cap)
            eq(sum(q), H+2*N)
            eq(sum(v), 2*N)
            if policy in ("first","double"):
                eq(T, N*L+(N if cap==1 else 1))
            if policy=="retime":
                eq((ins,outs,H),(x,[a+L for a in x],N*(L-1)))
            if N==4 and L==1 and P>=cap and cap in (1,2,4) and policy!="retime":
                root = ("story." if policy=="batch" and cap>1 else "")+"ABCD"[:cap]
                rec = next(r for r in rows if r["program"]==root and r["local_front"])
                eq((T,H,area(v)), (rec["T"],rec["H"],rec["area_pi"]))
            table.append(dict(N=N,base_B=B,L=L,P=P,policy=policy,B=cap,T=T,H=H,excess=H-N*(L-1),
                              peak_reserved=max(q),idle=v.count(0),area_pi=area(v),loads=" ".join(map(str,v))))
    write("dma.csv",table)
    for key in [(4,2,1,4),(4,2,1,1),(4,2,4,1),(7,2,1,2),(16,4,4,1),(4,4,1,2)]:
        print("DMA",key,[(r["policy"],r["T"],r["H"],str(r["area_pi"])) for r in table
                         if (r["N"],r["base_B"],r["L"],r["P"])==key])


def theater():
    txt = next((ART/"flight_payloads").glob("chunk_163*")).read_text()
    for cue in ["one beat at A", "one beat at B", "+2 Look", "+4 The last tile", "A2 has to follow"]:
        check(cue in txt)
    def play(b2,b3,c0,c1,c2,c3,shift):
        a,b,c = 0,2+shift,c0
        result = []
        for u,v,w in zip((1,3,3+b2),(1,b2,b3),(c1,c2,c3)):
            a += u
            b = max(a,b)+v
            c = max(b,c)+w
            result.append((a,b,c))
        return result
    # Infer A and B costs independently from the three stipulated B ties.
    matches = []
    for a2,a3,b2,t0 in product(range(1,7),range(1,7),range(1,7),range(6)):
        def bell(tile,s):
            finishes = (1,1+a2,1+a2+a3)
            prev = t0+s
            for i in range(tile):
                prev = max(finishes[i],prev)+(1,b2)[i]
            return prev-finishes[tile]
        if all(bell(i,t-1)<0 and bell(i,t)==0 and bell(i,t+1)>0
               for i,t in enumerate((-1,1,4))):
            matches.append((a2,a3,b2,t0))
    eq(matches,[(3,3+k,k,2) for k in range(1,4)])
    # Strict change of tight predecessor at C2 requires C0=4+b2+1-c1.
    sols = []
    for b2,b3,c0,c1,c2 in product(range(1,4),range(1,7),range(12),range(1,7),range(1,7)):
        runs = {s:play(b2,b3,c0,c1,c2,1,s) for s in range(-2,7)}
        def gap(s):
            return runs[s][1][1]-runs[s][0][2]
        end = [runs[s][2][2] for s in range(6)]
        ok = gap(1)<0==gap(2) and gap(3)>0 and len(set(end[:5]))==1 and end[5]>end[4]
        eq(ok, c0==5+b2-c1 and c0>=6 and c2<=b3)
        if ok:
            sols.append((b2,b3,c0,c1,c2))
            for s, run in runs.items():
                eq(run[2][2],7+b2+max(0,s-4)+b3+1)
                if s>=0:
                    shifts = [(x,y) for x,y in product(range(9),repeat=2)
                              if x>=s-1 and s>=x-1 and y>=s+3-c0 and y>=x-1 and x>=y-2-b3+c2]
                    eq(tuple(map(min,zip(*shifts))), (max(0,s-1),max(0,s-2)))
    eq(len(sols),63)
    check((1,2,5,1,1) not in sols)
    for s in range(-2,7):
        r = play(1,2,5,1,1,1,s)
        eq([t[1:] for t in r],[(max(2,s+3),max(6,s+4)),(max(5,s+4),max(7,s+5)),
                                (max(10,s+6),max(11,s+7))])
        if s>=0:
            # Rigid baseline components A/B/C with B displaced by s.
            xy = [(x,y) for x,y in product(range(9),repeat=2)
                  if x>=s-1 and y>=s-2 and y>=x-1 and x>=y-3 and s>=x-1]
            eq(tuple(map(min,zip(*xy))), (max(0,s-1),max(0,s-2)))
    print("Marionettes strict solutions C3=1",len(sols),"free C3<=6",6*len(sols))


def gfloor(n, beta=F(0)):
    # floor(n*g + beta), g=(3-sqrt(5))/2. Avoid floating boundary errors.
    p,q = beta.numerator,beta.denominator
    a,b = 3*q*n+2*p, -n*q
    root = isqrt(5*b*b)
    return (a+(root if b>=0 else -root-1))//(2*q)


def golden(i,M,phase=F(0)):
    return gfloor(M*i,M*phase)%M


def burst_stats(bins,M):
    h = [0]*M
    for b in bins:
        h[b] += 1
    def window(w):
        return max(sum(h[(i+j)%M] for j in range(w)) for i in range(M))
    return (max(h), sum(x*(x-1)//2 for x in h), len(bins)-sum(x>0 for x in h),
            window(2), window(4))


def sample_iid(rng, n, M, samples):
    ids = rng.integers(M, size=(samples,n))
    h = np.bincount((ids+M*np.arange(samples)[:,None]).ravel(),minlength=samples*M).reshape(samples,M)
    a = h+np.roll(h,1,axis=1)
    b = a+np.roll(a,2,axis=1)
    return tuple(F(int(x),samples) for x in (h.max(1).sum(),(h*(h-1)//2).sum(),
                                             (h==0).sum()+(n-M)*samples,a.max(1).sum(),b.max(1).sum()))


def queue(stream,M,frames):
    # M independent single-server channels. Arrivals precede service. Drain included.
    q = [0]*M
    peak = pending = cost = 0
    for t in range(frames):
        for j in range(M):
            q[stream(t,j)] += 1
        q = [max(x-1,0) for x in q]
        peak = max(peak,max(q))
        pending = sum(q)
        cost += pending
    return peak,pending,max(q),cost+sum(comb(x,2) for x in q)


def banks():
    rng = np.random.default_rng(260263)
    tab,queue_rows = [], []
    beta = F(179018,360000)
    for M in (4,8,13,16,32):
        for n in sorted({13,32,M,2*M,128}):
            z,r = divmod(n,M)
            lower = ((n+M-1)//M,M*comb(z,2)+z*r,max(0,n-M),(2*n+M-1)//M,(4*n+M-1)//M)
            models = {}
            for s in (1,2,4,8,16,32):
                stats = burst_stats([(s*i)%M for i in range(n)],M)
                d = M//gcd(M,s)
                a,b = divmod(n,d)
                eq(stats[:3], ((n+d-1)//d,d*comb(a,2)+a*b,n-min(d,n)))
                models["stride"+str(s)] = stats
            models["even"] = burst_stats([i*M//n for i in range(n)],M)
            eq(models["even"],lower)
            models["gold0"] = burst_stats([golden(i,M) for i in range(n)],M)
            models["goldImage"] = burst_stats([golden(i,M,beta) for i in range(n)],M)
            # All discontinuities modulo a common bank rotation. At boundary k, item k lands on 0.
            all_phases = [burst_stats([golden(i-k,M) for i in range(n)],M) for k in range(n)]
            check(models["goldImage"] in all_phases)
            models["goldMin"] = tuple(map(min,zip(*all_phases)))
            models["goldMax"] = tuple(map(max,zip(*all_phases)))
            models["iid4096"] = sample_iid(rng,n,M,4096)
            pairs_iid = F(comb(n,2),M)
            for name,stats in models.items():
                check(all(a>=b for a,b in zip(stats,lower)))
                tab.append(dict(M=M,n=n,method=name,peak=stats[0],pairs=stats[1],excess=stats[2],
                                peak2=stats[3],peak4=stats[4],iid_expected_pairs=pairs_iid))
            if n==32 or n==M:
                print("banks",M,n,*(f"{k}={','.join(map(str,models[k]))}" for k in
                                  ("even","stride2","gold0","goldImage","goldMin","goldMax","iid4096")))
        frames = 256
        # Two golden policies with the same first frame, one restarts its phase.
        methods = {"stride1": lambda t,j:j, "stride2":lambda t,j:(2*j)%M,
                   "goldReset":lambda t,j:golden(j,M), "goldRun":lambda t,j:golden(t*M+j,M),
                   "iid":lambda t,j:int(rng.integers(M))}
        for name,fn in methods.items():
            peak,pending,drain,cost = queue(fn,M,frames)
            if name=="stride1":
                eq(cost,0)
            if name=="goldReset":
                eq(drain,(burst_stats([golden(j,M) for j in range(M)],M)[0]-1)*frames)
            queue_rows.append(dict(M=M,frames=frames,method=name,peak_queue=peak,
                                   pending=pending,drain=drain,wait=cost))
        print("channel drain",M,[(r["method"],r["drain"],r["wait"]) for r in queue_rows[-5:]])
    eq([(r["peak"],r["pairs"]) for r in tab if r["n"]==32 and r["method"]=="goldImage"],
       [(9,114),(5,50),(3,25),(3,19),(2,4)])
    eq([(r["peak"],r["pairs"]) for r in tab if r["n"]==r["M"]==32 and r["method"] in ("goldMin","goldMax")],
       [(2,2),(2,5)])
    eq([r["drain"] for r in queue_rows if r["method"]=="goldRun"],[2,2,1,3,2])
    write("banks.csv",tab)
    write("channels.csv",queue_rows)
    # One-bit mechanical words. Exact rational rates and image model.
    for p,q in ((1,2),(1,4),(5,13),(3,8)):
        for phase in range(q):
            a = [(k*p+phase)//q for k in range(129)]
            for i,j in combinations(range(129),2):
                check(abs((a[j]-a[i])*q-(j-i)*p)<q)
    for start in range(-30,31):
        for length in range(1,130):
            c = gfloor(start+length,beta)-gfloor(start,beta)
            check(c in (gfloor(length), gfloor(length)+1))
    for R in (2,4):
        for L,B in product(range(1,13),range(1,9)):
            # Exact just-in-time fixed slow consumer clock, port use one per direction.
            t = [j*R for j in range(100)]
            eq(all(t[i+B]>=t[i]+L+1 for i in range(len(t)-B)),B*R>=L+1)
    print("rate windows and 2:1,4:1 reuse tests passed")


def coincidence_pmf(cells):
    # Exact within-cell rotation null, one row. Pack 8 loads in a 64-bit int.
    # Fix one nontrivial pattern's phase by common-rotation symmetry.
    multi = [c for c in cells if sum(c)>1]
    singles = sum(sum(c)==1 for c in cells)
    v = Counter({0:1})
    for j,c in enumerate(multi):
        shifts = [int.from_bytes(bytes(c[k:]+c[:k]),"little") for k in range(8 if j else 1)]
        out = Counter()
        for k in shifts:
            for a,n in v.items():
                out[a+k] += n
        v = out
    # Singletons are exchangeable over all eight slots, so now keep sorted loads.
    s = Counter()
    for a,n in v.items():
        s[tuple(sorted(a.to_bytes(8,"little")))] += n*(8 if multi else 1)
    for _ in range(singles):
        out = Counter()
        for a,n in s.items():
            for j in range(8):
                out[tuple(sorted(a[:j]+(a[j]+1,)+a[j+1:]))] += n
        s = out
    pmf = Counter()
    for a,n in s.items():
        pmf[sum(comb(x,2) for x in a)] += n
    eq(sum(pmf.values()),8**(singles+len(multi)))
    return pmf


def exact_pairs(m):
    laws,obs,means = [],[],[]
    for row in m:
        pmf = coincidence_pmf(row.T.tolist())
        laws.append(pmf)
        obs.append(sum(comb(int(x),2) for x in row.sum(1)))
        mean = F(sum(k*n for k,n in pmf.items()),sum(pmf.values()))
        eq(mean, F(sum(int(x*y) for x,y in combinations(row.sum(0),2)),8))
        means.append(mean)
    eq((sum(obs),sum(means)),(875,F(6357,8)))
    for skip in ((),(0,),(55,),(0,55)):
        total = [1]
        for i,law in enumerate(laws):
            if i in skip:
                continue
            new = [0]*(len(total)+max(law))
            for k,n in law.items():
                for j,v in enumerate(total):
                    new[k+j] += v*n
            total = new
        threshold = sum(obs)-sum(obs[i] for i in skip)
        expected = sum(means)-sum(means[i] for i in skip)
        p = F(sum(total[threshold:]),sum(total))
        eq(F(sum(j*v for j,v in enumerate(total)),sum(total)),expected)
        eq(round(float(p),10),{():0.0003232947,(0,):0.0053785510,(55,):0.0083188922,(0,55):0.0713825765}[skip])
        print("exact rotation omit",skip,"pairs",threshold,"mean",expected,
              "p %.12g"%float(p),"reduced_den_bits",p.denominator.bit_length())
    for i in (0,55):
        print("line",i,"pairs",obs[i],"expected",means[i])


def quote_test(lines,m):
    quotes,poem = [],[]
    for j,line in enumerate(lines):
        s = line[20:]
        k = len(s)-len(s.lstrip(" "))
        if "“" in s:
            quotes.append((j,k-4))
        elif s.strip() and "”" not in s:
            poem.append(k)
    eq(Counter(poem),{7:52})
    eq(len(quotes),18)
    counts = Counter(c for _,c in quotes)
    av = m.sum(1)>0
    eq(sum(av[j,c] for j,c in quotes),18)
    dp = {tuple(counts.values()):1}
    for j,_ in quotes:
        out = Counter()
        for state,n in dp.items():
            for k,c in enumerate(counts):
                if state[k] and av[j,c]:
                    out[state[:k]+(state[k]-1,)+state[k+1:]] += n
        dp = out
    den = factorial(18)//math.prod(factorial(v) for v in counts.values())
    eq((sum(dp.values()),den),(20174574,11115232128000))
    print("alignment",sum(dp.values()),den,"iid label null", "%.9g"%math.prod(av[j].mean() for j,c in quotes))


def lag_test(m):
    # Separate aggregate load products from same-channel products, including row boundaries.
    row,col = np.nonzero(m.sum(1))
    lookup = {(r,c):j for j,(r,c) in enumerate(zip(row,col))}
    left,right = np.array([(j,lookup[r+1,c]) for j,(r,c) in enumerate(zip(row,col))
                           if (r+1,c) in lookup]).T
    def metrics(vals):
        z = np.zeros((len(vals),129,8),dtype=np.int16)
        np.add.at(z,(np.arange(len(vals))[:,None],row),vals)
        z = z.reshape(len(vals),-1)
        out = [np.sum(z*(z-1)//2,axis=1)]
        for lag in range(1,6):
            same = (vals[:,:,:-lag]*vals[:,:,lag:]).sum((1,2))
            same += (vals[:,left,-lag:]*vals[:,right,:lag]).sum((1,2))
            out.append((z[:,:-lag]*z[:,lag:]).sum(1)-same)
            if lag==1:
                self1 = same
        motif = ((z[:,:-4]==1)&(z[:,1:-3]==2)&(z[:,2:-2]==2)&(z[:,3:-1]==2)&(z[:,4:]==1))
        return np.array([*out,self1,(z[:,1:]+z[:,:-1]).max(1),motif.sum(1)]).T
    cells = m[row,:,col].astype(np.int8)
    obs = metrics(cells[None])[0]
    other = metrics(cells[:,[0,2,4,6,1,3,5,7]][None])[0]
    x = m.reshape(-1,20)
    load = x.sum(1)
    for i in range(1,6):
        eq(obs[i],int(load[i:]@load[:-i]-(x[i:]*x[:-i]).sum()))
    eq(obs[[0,7,8]].tolist(),[875,14,2])
    print("lags 0..5, self1, peak2, matches",obs.tolist(),"column-major",other.tolist())
    probe = np.stack([np.roll(cells,k,axis=1) for k in range(8)])
    for kind,n,seed in (("rotate",9999,6301),("shuffle",4095,6302)):
        rng = np.random.default_rng(seed)
        draws = []
        for start in range(0,n,128):
            s = min(128,n-start)
            if kind=="rotate":
                vals = probe[rng.integers(8,size=(s,len(row))),np.arange(len(row))]
            else:
                perm = rng.random((s,len(row),8)).argsort(2)
                vals = np.take_along_axis(cells[None],perm,axis=2)
            draws.append(metrics(vals))
        draws = np.vstack(draws)
        hits = (draws>=obs).sum(0)
        z = (obs-draws.mean(0))/draws.std(0)
        print(kind,n,"hits",hits.tolist(),"z",z.round(3).tolist())
        if kind=="rotate":
            eq(hits[[0,7,8]].tolist(),[6,169,2051])
        else:
            print("column-major z",((other-draws.mean(0))/draws.std(0)).round(3).tolist())


def register():
    txt = next(ART.glob("braille*")).read_text()
    other = next((ART/"flight_payloads").glob("chunk_167*")).read_text()
    eq(txt.split("For the first voice")[1],other.split("For the first voice")[1])
    lines = [s for s in txt.splitlines() if re.match(r"^[\u2800-\u28ff]{20}",s)]
    a = np.array([[ord(c)-10240 for c in s[:20]] for s in lines])
    bits = np.array([0,3,1,4,2,5,6,7])
    m = (a[:,None,:]>>bits[None,:,None])&1
    eq(m.shape,(129,8,20))
    x = m.reshape(-1,20)
    z = x.sum(1)
    eq((int(x.sum()),int((z>0).sum()),int((a>0).sum())),(1038,534,696))
    eq(np.flatnonzero((z[:-1]+z[1:])==14).tolist(),[444])
    eq(np.flatnonzero(z==9).tolist(),[7])
    eq((int(z[:229].sum()),int(z[444:].sum())),(285,753))
    eq(np.flatnonzero(m.sum((1,2))==0).tolist(),[19,*range(29,55)])
    occ = np.flatnonzero(z)
    eq(max((int(j-i-1),int(i),int(j)) for i,j in zip(occ,occ[1:])),(215,228,444))
    eq(len(set(np.nonzero(x[444:448])[1])),16)
    eq(np.flatnonzero(np.cumsum(z)==1006).tolist(),[1002,1003])
    motifs = (np.lib.stride_tricks.sliding_window_view(z,5)==[1,2,2,2,1]).all(1)
    eq(np.flatnonzero(motifs).tolist(),[79,747])
    # Per-voice FIFO inverse bounds. Collapse each run to its first slot.
    run = np.zeros_like(x)
    for j in range(len(x)):
        run[j] = x[j]*(1+run[j-1])
    start = run==1
    eq(np.argwhere(run==run.max()).tolist(),[[460,13]])
    eq(int(run.max()),13)
    delay = run-x
    required = start.sum(1)
    early = np.zeros_like(z)
    for c in range(20):
        prev = -1
        for t in np.flatnonzero(x[:,c]):
            arrival = t-delay[t,c]
            eq(t,max(prev+1,arrival))
            early[arrival] += 1
            prev = t
    eq((int(start.sum()),int(delay.sum()),int(early.max())),(861,302,13))
    print("FIFO starts",int(start.sum()),"forced pairs",int(sum(required*(required-1)//2)),
          "max delayed slots",int(delay.sum()),"collapsed peak",int(max(early)),
          "start counts",required[[7,444,445]].tolist(),"collapse peak slots",np.flatnonzero(early==early.max()).tolist())
    # Fixed 20-bit mask per line plus a byte per active column. Bit c of mask is column c.
    code = 0
    length = 0
    for row in a:
        code |= sum(int(v>0)<<c for c,v in enumerate(row))<<length
        length += 20
        for v in row[row>0]:
            code |= int(v)<<length
            length += 8
    stream = code.to_bytes((length+7)//8,"little")
    eq(len(stream),1019)
    code = int.from_bytes(stream,"little")
    decoded = np.zeros_like(a)
    for i in range(len(a)):
        mask = code&((1<<20)-1)
        code >>= 20
        for j in range(20):
            if mask>>j&1:
                decoded[i,j] = code&255
                code >>= 8
    eq(code,0)
    check(np.array_equal(decoded,a) and np.array_equal((m*(1<<bits)[None,:,None]).sum(1),a))
    print("telemetry",length,"bits",len(stream),"bytes",sha256(stream).hexdigest())
    inverse_fifo(x)
    quote_test(lines,m)
    exact_pairs(m)
    lag_test(m)


def inverse_fifo(x):
    # b_t is per-channel queued count just after service. Every path has
    # arrivals x[t]+b_t-b_(t-1), nonnegative. No backlog can span a zero.
    remaining = np.zeros_like(x)
    for j in reversed(range(len(x))):
        remaining[j] = x[j]*(1+remaining[(j+1)%len(x)])
    zero = (0,)*20
    dp = {zero:(1,0,0,0,0,0,0)}
    for service, limit in zip(x,remaining):
        after = {}
        for b in product(*(range(max(1,int(k))) for k in limit)):
            options = []
            for old,(count,lo,hi,lp,hp,low,high) in dp.items():
                a = service+np.array(b)-old
                if min(a)<0:
                    continue
                n = int(a.sum())
                pairs = (n*n-int(a@a))//2
                distinct = comb(int((a>0).sum()),2)
                options.append((count,lo+pairs,hi+pairs,max(n,lp),max(n,hp),low+distinct,high+distinct))
            after[b] = tuple(op(col) for op,col in zip((sum,min,max,min,max,min,max),zip(*options)))
        dp = after
    eq(list(dp),[zero])
    counts = dp[zero]
    total = math.prod(comb(2*int(v),int(v))//(int(v)+1) for v in remaining[(x-np.roll(x,1,axis=0))==1])
    eq(counts[0],total)
    eq(counts[1:],(705,1081,8,14,573,875))
    print("exact FIFO histories, cross-event pair range, peak range, active channel pair range",counts)


def read_image(path):
    # Read RGB without relying on Python imaging packages or accelerator libraries.
    cmd = "djpeg" if path.suffix==".jpg" else "pngtopnm"
    raw = subprocess.check_output([cmd,str(path)])
    head, size, vmax, pixels = raw.split(b"\n",3)
    eq((head,vmax),(b"P6",b"255"))
    w,h = map(int,size.split())
    return np.frombuffer(pixels,np.uint8).reshape(h,w,3)


def score(a):
    # Fit timing arcs and inspect pitch offsets only as spatial measurements.
    light = a.astype(float).mean(2)
    u = np.deg2rad(np.arange(-88,89))
    contrasts, frequencies, offsets, harmonics = [], [], [], []
    def peak(j,x):
        col = np.median(light[245+136*j:331+136*j],axis=0)
        k = x-3+int(np.argmax(col[x-3:x+4]))
        l,c,r = col[k-1:k+2]
        return k+.5*(l-r)/(l-2*c+r)
    for b in (0,1):
        xs = []
        for i,f in enumerate([440,360,480,320]):
            x = (120+36*np.cos(u)) if b else (105-36*np.cos(u))
            y = 288+136*(i+b)+68*np.sin(u)
            values = [light[np.rint(y).astype(int),np.rint(x+s).astype(int)].mean() for s in (-6,0,6)]
            contrasts.append(values[1]-max(values[0],values[2]))
            ideal = 225+156*math.log2(f/2**b/160)
            found = peak(i+b,round(ideal))
            xs.append(found)
            offsets.append(found-ideal)
            harmonics.append([2**((peak(i+b,round(found+shift))-found)/156) for shift in (248,366)])
        frequencies.append(np.array(xs))
    dy = frequencies[0]-frequencies[1]
    print("08 min margin contrast %.3f"%min(contrasts),"octave pixels",dy.round(4).tolist(),
          "grid errors",np.round(offsets,4).tolist(),"far ratios",np.mean(harmonics,0).round(4).tolist())
    check(min(contrasts)>45 and max(abs(dy-156))<.04 and max(abs(x) for x in offsets)<.75)
    # Slot order alone leaves the order of tied asks underdetermined.
    occ = [int(j<4)+int(j>0) for j in range(5)]
    eq(occ,[1,2,2,2,1])


def wheel(a):
    # Brightness centroid near the circular spots, all with the same nominal radius.
    lum = a.astype(float).sum(2)
    cx = 549.5
    tau = (sqrt(5)-1)/2
    S,G = 360*tau,360*(1-tau)
    def disk(t,r=9,q=60):
        x,y = cx+488*sin(math.radians(t)),cx-488*cos(math.radians(t))
        Y,X = np.mgrid[int(y)-15:int(y)+16,int(x)-15:int(x)+16]
        area = lum[Y,X]
        for _ in range(6):
            keep = (X-x)**2+(Y-y)**2<=r*r
            w = np.maximum(0,area-np.percentile(area[keep],q))*keep
            x,y = (X*w).sum()/w.sum(),(Y*w).sum()/w.sum()
        return math.degrees(math.atan2(x-cx,cx-y))%360
    # A radial contrast filter distinguishes straight ticks from nearby round spots.
    u = np.deg2rad(np.arange(18000)/50)
    r = np.arange(490,504)[:,None]
    coords = [cx-r*np.cos(u),cx+r*np.sin(u)]
    z = np.stack([map_coordinates(c.astype(float),coords,order=1) for c in a.transpose(2,0,1)],2)
    contrast = z-(np.roll(z,16,1)+np.roll(z,-16,1))/2
    v = np.percentile(contrast[:6].mean(2),20,axis=0)
    loc = []
    for k in find_peaks(np.tile(v,3),height=16,distance=25)[0]-len(u):
        if 0<=k<len(u):
            red,green,_ = contrast[:6,k].mean(0)
            if green-red>7 or (red>green and red>55):
                loc.append(k)
    eq(len(loc),24)
    eq(np.flatnonzero(contrast[9:,loc].mean((0,2))>30).tolist(),list(range(0,24,3)))
    th = np.array([disk(179.1+k*G) for k in range(13)])
    pred = 179.018+np.arange(13)*G
    z = th + np.rint((pred-th)/360)*360
    grad,intercept = np.polyfit(np.arange(13),z,1)
    err = max(abs(pred-z))
    gaps = np.diff(np.r_[np.sort(th),np.min(th)+360])
    eq(int(sum(gaps<26)),5)
    check(max(abs(gaps-np.where(gaps<26,360*tau**6,360*tau**5)))<.2)
    # Gap types also follow exactly from index differences around the ideal rim.
    order = sorted(range(13),key=lambda k:golden(k,13,F(179018,360000)))
    eq(Counter(j-i for i,j in zip(order,order[1:]+order[:1])),{8:5,-5:8})
    check(err<.16)
    sector = np.floor(th*13/360).astype(int)
    eq(sector.tolist(),[(6+5*i)%13 for i in range(13)])
    eq(sector.tolist(),[golden(i,13,F(179018,360000)) for i in range(13)])
    print("10 disk degrees",np.round(th,4).tolist(),"step/intercept/error",np.round([grad,intercept,err],5).tolist())
    check(min(abs(th*13/360-np.round(th*13/360)))*360/13>1.4)
    print("13 bins",sector.tolist(),"min boundary distance %.5f"%(360/13*min(abs(th*13/360-np.round(th*13/360)))))
    ideal = np.array([i*S/12 for i in range(12)]+[S+i*G/12 for i in range(12)])
    ticks = np.array(loc)/50
    h = np.minimum(np.arange(24),24-np.arange(24))/12
    print("split %.5f, tick fit %.5f max error %.5f"%(ticks[12],S+(ticks-ideal)@h/(h@h),max(abs(ticks-ideal))))
    print("tick errors",np.round(ticks-ideal,4).tolist())
    heads = [disk(189.1,7,70)/S,(360-disk(243.1,7,70))/G]
    print("fractions",np.round(heads,6).tolist())
    check(max(abs(ticks-ideal))<.04 and max(abs(v-.85) for v in heads)<.002)
    # Manual centers from the peer R1 annotations. Index 12 has no transcribed glyph.
    xy = [(955,860),(65,600),(865,195),(560,1000),(250,235),(965,578),(242,795),(612,180),
          (747,838),(237,470),(818,405),(460,805),(456,332),(738,633),(405,597),(593,475)]
    age = np.arange(15,-1,-1)
    r2 = ((np.array(xy)-cx)**2).sum(1)
    for omit in (0,1):
        u,v = (a[:16-omit] for a in (age,r2))
        fit = np.polyfit(u,v,1)
        R2 = 1-((v-np.polyval(fit,u))**2).sum()/((v-v.mean())**2).sum()
        check(R2>.998)
        print("age fit points",len(v),np.round(fit,3).tolist(),"R2 %.6f"%R2)
    beta = F(179018,360000)
    w = compact("W" if gfloor(i+1,beta)>gfloor(i,beta) else "T" for i in range(-3,13))
    eq(w,"TWTTWTWTTWTTWTWT")
    text = "玉花寒玉月暖我你還愛來嗎你玉花"
    eq([compact(c for c,j in zip(text,w) if j==k) for k in "TW"],["玉寒玉暖你還來嗎玉","花月我愛你花"])
    fib = "T"
    for _ in range(17):
        fib = fib.translate(str.maketrans({"T":"TW","W":"T"}))
    factors = {fib[k:k+16] for k in range(len(fib)-15)}
    check(w in factors and len(factors)==17)
    for M in (4,8,13,16,32):
        s = np.sort(np.mod(np.arange(M)*G/360,1))*M-np.arange(M)
        check((np.ptp(s)<1)==(M!=32))
        print("one per bin phase fraction",M,"%.9f"%max(0,1-np.ptp(s)))


def axis_scan(g):
    # Candidate straight rails with >= 25% field coverage and high local contrast.
    # Nonmaximum suppression within 4 px. Test regular spacing (5 rails, +/-1 px).
    edge = (np.abs(np.diff(g,axis=1))>=24).mean(0)
    loc = []
    for j in np.argsort(-edge,kind="stable"):
        if edge[j]<.25:
            break
        if all(abs(x-int(j))>=5 for x in loc):
            loc.append(int(j))
    loc.sort()
    hits = set()
    for i,j in combinations(loc,2):
        pitch = (j-i)/4
        if pitch>=8 and all(any(abs(k-i-pitch*m)<=1 for k in loc) for m in (1,2,3)):
            hits.add((i,j))
    return len(loc),len(hits),round(float(max(edge)),4)


def covers(g):
    # Normalized correlation of a 4th-heading crop with each nominal quarter.
    tpl = g[43:135,1636:1939].copy()
    tpl -= tpl.mean()
    field = g[:180]
    def corr(t,b):
        return fftconvolve(t,b[::-1,::-1],mode="valid")
    ones = np.ones_like(tpl)
    var = corr(field*field,ones)-corr(field,ones)**2/tpl.size
    a = corr(field,tpl)/np.sqrt(np.maximum(var,1)*(tpl*tpl).sum())
    found = []
    for off in range(0,2048,512):
        piece = a[:,off:off+512]
        y,x = np.unravel_index(np.argmax(abs(piece)),piece.shape)
        found.append((int(x+off),int(y),round(float(piece[y,x]),4)))
    print("04 matches",found)
    eq([i[:2] for i in found],[(15,43),(666,43),(1204,43),(1636,43)])


def images():
    ctrl = np.zeros((128,128))
    ctrl[::16,:] = ctrl[:,::16] = 255
    check(axis_scan(ctrl)[1]>0)
    rows, same = [],[]
    for f in sorted((ART/"images").iterdir()):
        a = read_image(f)
        g = a.mean(2)
        tag = f.name[:2]
        v,h = axis_scan(g),axis_scan(g.T)
        rows.append(dict(image=tag,width=g.shape[1],height=g.shape[0],col_rails=v[0],
                         row_rails=h[0],col_grids=v[1],row_grids=h[1],col_max=v[2],row_max=h[2]))
        print("raster",tag,v,h)
        if tag=="04":
            covers(g)
        if tag in ("06","12"):
            same.append(a)
        if tag=="08":
            score(a)
        if tag=="10":
            wheel(a)
        if tag=="11":
            eq(int(np.sum(g==0)),136*48)
            check(np.all(g[956:1004,1902:2038]==0))
        if tag=="09":
            eq(int((g==255).sum()),43022)
    eq(len(rows),14)
    check(all(r["row_grids"]==r["col_grids"]==0 for r in rows))
    a,b = same
    rgb = np.corrcoef(a.ravel(),b.ravel())[0,1]
    gray = np.corrcoef(a.mean(2).ravel(),b.mean(2).ravel())[0,1]
    print("06 vs 12 RGB %.7f, grayscale %.7f"%(rgb,gray))
    check(.995<gray<.996 and .995<rgb<.996)
    write("images.csv",rows)


def main():
    inventory()
    rows = dial()
    dma(rows)
    theater()
    banks()
    images()
    register()
    for name in sorted(PRODUCTS):
        print(digest(HERE/name),name)
    print("PASS")


if __name__=="__main__":
    main()
