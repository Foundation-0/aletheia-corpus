"""Compile one edit at a time. Only the preassigned diagnostic counts as a kill."""
import sys
import types
from collections import Counter
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_astra76 as V
from archive76 import cpu, need, pin, sha

# (test, exact message, source substring, replacement)
EDITS = """
state|prefix|if a == WRITE:|if a != WRITE:
state|prefix|active[key] = e.y|active[key] = e.x
state|prefix|active[key] = e.y|active.setdefault(key, e.y)
state|insertion|elif a == RETRACT:|elif a == NONBINDING:
state|prefix|elif a == RETRACT:|elif a == RETRACT and active.get(key) == e.y:
state|prefix|active.pop(key, None)|pass
state|prefix|key = (e.x, e.r)|key = (e.y, e.r)
state|prefix|e.t > stop|e.t >= stop
state|prefix|e.t > stop|False
state|prefix|sorted(edges, key=order)|list(edges)
state|prefix|sorted(edges, key=order)|sorted(edges, key=order, reverse=True)
state|canonical|e.t, record_id(e)|e.t, 0
state|canonical|e.y, e.text, e.prev|e.y, e.text, ""
state|canonical|e.y, e.text, e.prev|e.y, "", e.prev
state|canonical|e.y, e.text, e.prev|"", e.text, e.prev
invalid|invalid operand|type(e.t) is int|isinstance(e.t, int)
invalid|invalid operand|e.t > 0|e.t >= 0
invalid|invalid operand|type(e.r) is int|True
invalid|invalid operand|e.r >= 0|True
invalid|invalid operand|e.x and e.y and|e.y and
invalid|invalid operand|e.x and e.y and|e.x and
invalid|invalid operand|e.y != NONE|True
invalid|invalid cut|type(stop) is int|True
invalid|invalid cut|stop >= 0|True
invalid|duplicate record|len(set(events))|len(events)
invalid|extra label|set(events) == set(actions)|True
invalid|invalid label|a in ACTIONS|True
hops|breadth|front = {e.y for e in hop}|front = {root}
hops|breadth|found.update(hop)|found.update(hop[:1])
hops|reverse|reverse=reverse|reverse=False
hops|walk|for r in path:|for r in path[:1]:
hops|walk|active.get((x, r), NONE)|active.get((x, 0), NONE)
hops|empty|if not x or not path:|if not x:
hops|missing|if x == NONE:|if False:
hops|limit|len(found) <= 24|len(found) <= 25
threshold|series|Q(9, 4)|Q(8, 4)
threshold|series|power /= 9|power /= 8
threshold|series|k += 2|k += 1
threshold|series|low += 2|low += 1
threshold|series|Q(1, 3)|Q(1, 4)
threshold|branch|if gap <= low:|if gap <= low + Q(1,10):
threshold|branch|if gap >= high:|if gap >= Q(2,3):
threshold|margin|top - runner|top - _
threshold|margin|reverse=True)|reverse=False)
threshold|tie|max(range(3)|max(reversed(range(3))
threshold|lazy|if weak(first):|if True:
threshold|fallback|if weak(first):|if False:
symmetry|coefficient|(c + i) % 3|(c - i) % 3
symmetry|coefficient|(c + i) % 3|c
symmetry|coefficient|sum(row) / 3|sum(row) / 2
symmetry|coefficient|- center) / 3|+ center) / 3
symmetry|coefficient|- center) / 3|- center) / 2
symmetry|boolean|type(z) in (int, Q)|isinstance(z,(int,Q))
symmetry|arity|len(row) == 3|True
symmetry|orbit|len(rows) == 3|True
guard|extra suite|set(results) == set(SIZES)|set(results) >= set(SIZES)
guard|unsafe guard|item["cases"] == expected|True
guard|unsafe guard|item["texts"] > 0|True
guard|unsafe guard|set(item["overlap"]) ==|set(item["overlap"]) <=
guard|unsafe guard|type(v) is int and v == 0|v == 0
guard|unsafe guard|and v == 0|and v <= 0
guard|unsafe guard|min(item["sizes"].values()) > 0|min(item["sizes"].values()) >= 0
guard|inventory|s.casefold() for s in items|s for s in items
guard|inventory|s.casefold()))|s))
guard|inventory|seq[3:]|seq[2:]
guard|inventory|if w in slots|if False
guard|inventory|add(blank)|add(raw)
guard|inventory|grams(ids(text))|grams(raw)
guard|collision detection|syn[k] & test[k]|syn[k] - test[k]
guard|collision detection|& test["vocabulary"]|- test["vocabulary"]
guard|collision detection|& syn["vocabulary"]|- syn["vocabulary"]
parameters|dimension|3 * (dim + 1)|3 * dim
parameters|dimension|bytes=4*count|bytes=2*count
parameters|budget|count <= 48|True
parameters|budget|type(dim) is int|True
parameters|budget|dim > 0|dim >= 0
channels|orbit logits|raw[:3]])|raw[:3][::-1]])
channels|binary contrast|y[:,0] - y[:,1]|y[:,1] - y[:,0]
channels|context contrast|q[:3] - q[3:]|q[:3] + q[3:]
channels|context contrast|q[:3] - q[3:]|q[3:] - q[:3]
channels|empty context|else np.zeros(3|else np.ones(3
channels|arity check|len(raw)==(9 if framed else 6)|len(raw) in (6,9)
convex|immutable head|w.setflags(write=False)|w.setflags(write=True)
convex|prediction|+ w[:,-1]|- w[:,-1]
convex|stationarity|penalty[-1] = 0|penalty[-1] = lam
convex|stationarity|np.full(size,lam,|np.full(size,lam*2,
convex|validation rule|-float(records[j]["l2"])|float(records[j]["l2"])
convex|validation rule|records[j]["val_nll"],|-records[j]["val_nll"],
""".strip()


def campaign():
    cpu()
    results, identifiers = [],set()

    def check(name,change,expected,fn):
        digest = pin(change)
        need(digest not in identifiers,"duplicate mutation")
        identifiers.add(digest)
        try:
            fn()
        except ValueError as error:
            observed = str(error)
        else:
            observed = ""
        results.append(dict(name=name,sha=digest,assigned=expected,actual=observed,killed=observed==expected))

    for line in EDITS.splitlines():
        name,message,old,new = line.split("|")
        module = {"guard":V.S,"parameters":V.W,"channels":V.W,"convex":V.W}.get(name,V.D)
        source = Path(module.__file__).read_text()
        need(source.count(old)==1 and old!=new,"edit site "+old)
        code = source.replace(old,new)
        mutant = types.ModuleType("mutant")
        mutant.__file__=module.__file__
        exec(compile(code,mutant.__file__,"exec"),mutant.__dict__)
        fn = getattr(V,name)
        fn(module)
        check(name,code,message,lambda:fn(mutant))
        results[-1].update(old=old,new=new)
    full = [(key,V.checks(1)) for key in V.EXPECTED]
    V.complete(full)
    for i,(name,_) in enumerate(full):
        reduced = full[:i]+full[i+1:]
        check("omit "+name,reduced,"manifest order",lambda:V.complete(reduced))
    for name,items in (("duplicate",full+full[-1:]),("permutation",full[::-1])):
        check(name,items,"manifest order",lambda:V.complete(items))
    for k,v in (("passed",False),("residual","1"),("trials",0),("trials",True)):
        items = [(full[0][0],full[0][1]|{k:v})]+full[1:]
        check("bad "+k,items,"manifest result",lambda:V.complete(items))
    survived = [r for r in results if not r["actual"]]
    wrong = [r for r in results if r["actual"] and not r["killed"]]
    need(len(results)>=45 and not survived and not wrong,str((survived,wrong)))
    return dict(status="PASS",total=len(results),killed=sum(r["killed"] for r in results),
                survivors=survived,misattributed=wrong,results=results,
                sources={Path(m.__file__).name:sha(m.__file__) for m in (V,V.D,V.S,V.W)})


if __name__=="__main__":
    V.emit(campaign())
