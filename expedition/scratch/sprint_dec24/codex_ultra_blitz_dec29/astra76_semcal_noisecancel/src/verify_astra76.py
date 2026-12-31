"""Exact CPU proof. Rational graph checks and separate numerical calibration checks."""
import argparse
import ast
import itertools
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
from archive76 import M, SRC, ROOT, SHORT, DOC, OOD, LENGTHS, cpu, archive, need, read, dump, pin, sha
import det_graph as D
import synthetic_train_gen as S
import semcal as W

EXPECTED = ("state","invalid","hops","threshold","symmetry","guard","parameters","channels","convex","hygiene","disjoint","oracle")


def complete(items):
    need(tuple(k for k,_ in items) == EXPECTED, "manifest order")
    for k,v in items:
        need(isinstance(v,dict) and v.get("passed") is True and v.get("residual")=="0"
             and type(v.get("trials")) is int and v["trials"]>0, "manifest result")
    return True


def checks(n, **kwargs):
    return dict(passed=True, residual="0", trials=n, **kwargs)


def rejects(fn, tag):
    try:
        fn()
    except ValueError:
        return
    raise ValueError(tag)


def edge(t, y="y", x="x", r=0, text="", prev=""):
    return M.Edge(x,r,y,t,text,prev)


def state(d):
    w,r,n = d.ACTIONS
    need((w,r,n)==("WRITE","RETRACT","NONBINDING"),"labels")
    trials = 0
    for size in range(1,6):
        events = tuple(edge(2*i+1,str(i)) for i in range(size))
        for code in itertools.product((w,r,n),repeat=size):
            labels = dict(zip(events,code,strict=True))
            for end in range(size+1):
                last = next((i for i in reversed(range(end)) if code[i]!=n),None)
                want = {("x",0):str(last)} if last is not None and code[last]==w else {}
                need(d.replay(events[::-1],labels,max(0,2*end-1))==want,"prefix")
                trials += 1
            noisy = labels | {edge(t):n for t in range(2,2*size+1,2)}
            need(d.replay(noisy,noisy)==want,"insertion")
            if size<=4:
                for seq in itertools.permutations(events):
                    need(d.replay(seq,labels)==want,"permutation")
                    trials += 1
    ties = [edge(1,"a"),edge(1,"b"),edge(1,"b",text="A"),edge(1,"b",text="A",prev="Z")]
    ops = dict(zip(ties,(r,w,r,w),strict=True))
    for order in itertools.permutations(ties):
        need(sorted(order,key=d.order)==ties,"canonical")
        need(d.replay(order,ops)=={("x",0):"b"},"tie state")
        trials += 1
    return checks(trials)


def invalid(d):
    a = edge(1)
    w = d.WRITE
    bad = (edge(0),edge(-1),edge(True),edge(Q(1)),edge(1,r=False),edge(1,r=-1),
           edge(1,y=""),edge(1,x=""),edge(1,y="NONE"))
    for e in bad:
        rejects(lambda:d.replay([e],{e:w}),"invalid operand")
    rejects(lambda:d.replay([a,a],{a:w}),"duplicate record")
    rejects(lambda:d.replay([],{a:w}),"extra label")
    rejects(lambda:d.replay([a],{a:"bogus"}),"invalid label")
    for k in (-1,True,Q(1)):
        rejects(lambda:d.replay([a],{a:w},k),"invalid cut")
    return checks(len(bad)+6)


def hops(d):
    items = [edge(1,"a"),edge(2,"b"),edge(3,"c","a",1),edge(4,"d","b",1),
             edge(5,"x","d",2),edge(6,"z","a",0),edge(7,"p","x",1)]
    q = ("x",(0,1,2,0))
    graph = M.Graph(items)
    need(d.reachable(graph,q)==tuple(items[:5]),"breadth")
    need(d.reachable(graph,q,True)==tuple(items[:5][::-1]),"reverse")
    active = d.replay(items,dict.fromkeys(items,d.WRITE))
    need(d.walk(active,q)=="b" and d.walk(active,("x",(0,1)))=="d" and d.walk(active,("x",(1,)))=="p","walk")
    need(d.walk(active,("x",()))==d.walk(active,("",(1,)))=="NONE","empty")
    need(d.walk({("NONE",1):"p"},("x",(0,1)))=="NONE","missing")
    many = M.Graph(edge(i) for i in range(1,26))
    rejects(lambda:d.reachable(many,("x",(0,))),"limit")
    need(len(d.reachable(M.Graph(many.edges[:-1]),("x",(0,))))==24,"inclusive cap")
    return checks(7)


def threshold(d):
    # Independent expansion ln 2 = 2(atanh(1/5) + atanh(1/7)).
    lo = sum(Q(2,k*a**k) for a in (5,7) for k in range(1,163,2))
    hi = lo + sum(Q(3,163*a**163) for a in (5,7))
    need(hi-lo<Q(1,10**110),"independent bound")
    for j,(low,high) in enumerate(itertools.islice(d.bounds(),60)):
        k = 2*j+3
        need(low == sum(Q(2,i*3**i) for i in range(1,k,2)) and
             high-low==Q(9,4*k*3**k) and low<lo<hi<high,"series")
    for gap, expected in ((0,True),(lo,True),(hi,False),(Q(7,10),False),(Q(2,3),True),(7,False)):
        for row in itertools.permutations((Q(-9),gap-9,Q(-13))):
            need(d.margin(row)==gap,"margin")
            need(d.weak(row)==expected,"branch")
    need(d.decide((3,3,3))==d.WRITE,"tie")
    calls = []
    def extra():
        calls.append(1)
        return [(0,0,9),(9,0,0)]
    need(d.mgc3((2,0,0),extra)==d.WRITE and calls==[],"lazy")
    need(d.mgc3((0,0,0),extra)==d.RETRACT and calls==[1],"fallback")
    return checks(99, bracket_width=str(hi-lo))


def symmetry(d):
    for i,j in itertools.product(range(3),repeat=2):
        rows = [[int((r,l)==(i,j)) for l in range(3)] for r in range(3)]
        expected = tuple(Q(3*int((c+i)%3==j)-1,9) for c in range(3))
        need(d.cyclic(rows)==expected,"coefficient")
    for k in range(-15,16):
        u = [Q(k,3),Q(2-k,5),Q(k*k,7)]
        rows = [[u[(j-i)%3]+Q(j*k,9)+Q(i,11) for j in range(3)] for i in range(3)]
        need(d.cyclic(rows)==tuple(v-sum(u)/3 for v in u),"invariance")
        need(d.decide(d.cyclic(rows))==MAPPING[u.index(max(u))],"action")
    rejects(lambda:d.row3([0,0,True]),"boolean")
    rejects(lambda:d.row3([0,0]),"arity")
    rejects(lambda:d.cyclic([[0,0,0]]*2),"orbit")
    return checks(61)


MAPPING = ("WRITE","RETRACT","NONBINDING")


def guard(s):
    # Construct an overlap independently for every guarded dimension.
    fixture = s.inventory(["One two Three FOUR."],{"One"},{"two"},{"Three"},lambda _: (1,2,3,4))
    want = dict(entities={"one"},relations={"two"},values={"three"},vocabulary={"one","two","three","four"},
                word4={("one","two","three","four")},masked4={("@","@","@","four")},
                templates={("@","@","@","four")},bpe4={(1,2,3,4)})
    need(fixture==want,"inventory")
    counts = {k:1 for k in want if k!="vocabulary"} | dict(slot_anywhere=3,test_slot_in_synthetic=3)
    need(s.overlap(fixture,fixture)==counts,"collision detection")
    zero = dict.fromkeys(counts,0)
    ok = {k:dict(cases=n,texts=1,overlap=zero,sizes=dict.fromkeys(want,1)) for k,n in S.SIZES.items()}
    s.enforce(ok)
    rejects(lambda:s.enforce(ok|{"extra":ok[DOC]}),"extra suite")
    for k in ok:
        rejects(lambda:s.enforce({t:v for t,v in ok.items() if t!=k}),"missing suite")
    def reject(**change):
        rejects(lambda:s.enforce(ok|{DOC:ok[DOC]|change}),"unsafe guard")
    for key in counts:
        reject(overlap=zero|{key:1})
    reject(overlap={})
    reject(overlap=zero|{"entities":False})
    reject(overlap=zero|{"templates":-1})
    reject(cases=71)
    reject(texts=0)
    reject(sizes={})
    reject(sizes=dict.fromkeys(want,0))
    return checks(10+len(ok)+len(counts))


def parameters(w):
    need(w.budget()==dict(scalars=30,bytes=120) and w.D==9 and w.budget(w.BASE)==dict(scalars=21,bytes=84),"dimension")
    need(w.budget(15)==dict(scalars=48,bytes=192),"cap")
    for x in (0,True,-1,16,10000):
        rejects(lambda:w.budget(x),"budget")
    return checks(7,**w.budget())


def channels(w):
    import verify_terms as t
    return checks(t.channels(w))


def convex(w):
    import verify_terms as t
    return checks(t.convex(w))


def hygiene():
    files = {}
    for p in sorted(ROOT.rglob("*.py")):
        if ".cache" in p.parts:
            continue
        nodes = list(ast.walk(ast.parse(p.read_bytes())))
        need(not any(isinstance(n,ast.Assert) for n in nodes),"assert "+p.name)
        if p.name in ("verify_astra76.py","det_graph.py","mutate_astra76.py","synthetic_train_gen.py","run_r4.py"):
            for n in nodes:
                need(not (isinstance(n,ast.Constant) and type(n.value).__name__ in ("float","complex")
                          or isinstance(n,ast.Name) and n.id=="float"),"float "+p.name)
        files[str(p.relative_to(ROOT))] = sha(p)
    need(all("src/"+k+".py" in files for k in ("det_graph","verify_astra76","mutate_astra76",
                "run_r4","semcal","synthetic_train_gen")),"files")
    return checks(len(files),sources=files,bare_asserts=0)


def oracle(f):
    totals = defaultdict(Counter)
    rows = 0
    for case in M.fixtures(f):
        g,q,row = case.graph,case.query,case.row
        null = M.scramble(g)
        codes = [case.gold.get(e.text,3) for e in g.edges]
        results = []
        for graph in (g,null):
            actions = {e:MAPPING[min(i,2)] for e,i in zip(graph.edges,codes,strict=True)}
            edges = D.reachable(graph,q)
            need(edges==M.candidates(graph,q),"BFS")
            mapped = {e:actions[e] for e in edges}
            for stop in (case.stop,None):
                # Numeric oracle over the whole append-only tape, independent of BFS and sorting.
                ledger = {}
                for e,code in zip(graph.edges,codes,strict=True):
                    if stop is None or e.t <= stop:
                        if code==0:
                            ledger[e.x,e.r] = e.y
                        elif code==1:
                            ledger.pop((e.x,e.r),None)
                x,path=q
                for r in path:
                    x=ledger.get((x,r),"")
                ans = D.walk(D.replay(edges[::-1],mapped,stop),q)
                need(ans==(x or "NONE"),"eager oracle")
            results.append(ans)
        need(results[0]==row["answer"],"archived answer")
        for group in [row["suite"]]+(["T1-T3"] if row["suite"] in SHORT else [])+(
                ["edit_stress"] if row["condition"]=="edit_stress" else [])+(
                ["OOD-"+row["length"]] if row["suite"]==OOD else []):
            totals[group].update(n=1,correct=case.hit(results[0]),scrambled=case.hit(results[1]))
        rows+=1
    need(rows==1080 and [totals[k]["correct"] for k in (DOC,"T1-T3","edit_stress",OOD)]==
         [72,639,213,350],"oracle scores")
    return checks(4*rows,rows=rows,groups=totals,prefix_drift=0)


def verify():
    cpu()
    f = archive()
    items = [(fn.__name__,fn(D)) for fn in (state,invalid,hops,threshold,symmetry)]
    items.extend([("guard",guard(S)),("parameters",parameters(W)),("channels",channels(W)),("convex",convex(W)),("hygiene",hygiene())])
    audit = S.audit(read(S.CORPUS),f)
    need(audit==read(S.AUDIT),"audit replay")
    items.extend([("disjoint",checks(len(audit["suites"]),sha256=sha(S.AUDIT))),("oracle",oracle(f))])
    complete(items)
    need("torch" not in sys.modules and "pynvml" not in sys.modules,"CPU mode")
    return dict(status="PASS",checks=list(EXPECTED),residual="0",cpu_only=True,**dict(items))


def emit(data):
    parser=argparse.ArgumentParser()
    parser.add_argument("--output",type=Path)
    target=parser.parse_args().output
    if target:
        dump(target,data)
    print(data["status"],pin(data))


if __name__=="__main__":
    emit(verify())
