"""Read-only forensic join of the previous run. No threshold optimization here."""
import gzip
import json
from collections import Counter, defaultdict
from fractions import Fraction as Q

import symcancel74 as m

need = m.need


def first_error(c, groups, gold, acts):
    x, route = c.query
    for r in route:
        group = groups[x, r]
        y = m.replay(group, gold)
        if y != m.replay(group, acts):
            last = next((e for e in reversed(group) if acts[e] != m.IGNORE), None)
            prefix = "multi " if len(group) > 1 else "single "
            return prefix + (gold[last]+" as "+acts[last] if last else "all ignored")
        x = y
    raise ValueError("missing divergence")


def previous(cases, tau):
    m.check_manifest(m.OLD, m.OLD_MANIFEST, 10)
    records = json.loads(gzip.decompress((m.OLD/"OUTPUTS.json.gz").read_bytes()), parse_float=Q)
    indexed = {r["key"]:r for r in records}
    need(len(indexed) == len(records) == 2232, "historical traces")
    data = defaultdict(Counter)
    for c in cases:
        g, q = c.graph, c.query
        d = indexed[c.key+"/original"]
        obs = d["observations"]
        edges = m.candidates(g,q)
        groups = m.buckets(edges)
        doc = c.row["suite"] == m.DOC
        need(d["graph"] == m.pin(g.edges) and d["query"] == [q[0], list(q[1])] and
             d["results"][0]["offsets"] == [e.t for e in edges] and
             len(obs) == 3*len(edges) + 4*int(doc), "archived joins")
        # JSON decimals from the pinned archive are parsed as exact rational literals.
        rows = {e:[v["logits"] for v in obs[i*3:i*3+3]] for i,e in enumerate(edges)}
        gold = {e:m.annotated(c.gold.get(e.text,3)) for e in edges}
        actions = {
            m.ISO:{e:m.classify(m.cyclic(o)) for e,o in rows.items()},
            m.FIXED:{e:m.classify(m.cyclic(o[:1], fixed=True)) for e,o in rows.items()},
        }
        for i, a in enumerate((m.ISO,m.FIXED)):
            rec = d["results"][i]
            need(list(actions[a].values()) == rec["actions"] and
                 m.resolve(g,q,actions[a]) == rec["answer"], "historical verdicts")
        for arm, threshold in ((m.LN,m.LN2),(m.CAL,tau)):
            actions[arm] = {e:m.gated(o[0],lambda o=o:o[1:],threshold) for e,o in rows.items()}
        if doc:
            (pair,) = [v for v in groups.values() if len(v)>1]
            delta = m.antisym([v["logits"] for v in obs[-4:]])
            winner = m.choose(*pair,delta)
            need(winner.y == d["results"][-1]["isolated"] == c.row["target"], "old K4")
            old = actions[m.ISO] | {e:m.WRITE if e==winner else m.IGNORE for e in pair}
            need(m.resolve(g,q,old) == d["results"][-1]["answer"], "old S2")
        counts = Counter(n=1, pairs=sum(len(v)*(len(v)-1)//2 for v in groups.values()),
                         competing=int(any(len(v)>1 for v in groups.values())))
        oracle = c.hit(m.resolve(g,q,gold))
        counts["oracle"] += oracle
        for arm, acts in actions.items():
            answer = m.resolve(g,q,acts)
            counts[arm] += c.hit(answer)
            corrected = {e:gold[e] if len(groups[e.x,e.r])>1 else acts[e] for e in edges}
            counts[arm+" oracle_competitions"] += c.hit(m.resolve(g,q,corrected))
            if not c.hit(answer):
                failure = first_error(c,groups,gold,acts) if oracle else "oracle miss"
                counts[arm+" "+failure] += 1
                counts[arm+" "+("NONE" if answer==m.NONE else "wrong value")] += 1
        for e in edges:
            a,b = actions[m.ISO][e], actions[m.FIXED][e]
            if a != b:
                counts["disagree"] += 1
                counts[a+" vs "+b+" gold "+gold[e]] += 1
        if doc:
            counts["old S2"] += c.hit(m.resolve(g,q,old))
        data[c.row["suite"]].update(counts)
        if c.row["suite"] in m.SHORT:
            data["T1-T3"].update(counts)
            data[c.row["condition"]].update(counts)
        if c.row["suite"] == m.OOD:
            data["OOD-"+c.row["length"]].update(counts)
    for name, n, fx, iso, pairs in (
            (m.DOC,72,38,45,72), (m.OOD,360,309,276,0), ("T1-T3",648,199,193,4237),
            ("edit_stress",216,0,1,2327)):
        need(tuple(data[name][k] for k in ("n",m.FIXED,m.ISO,"pairs")) == (n,fx,iso,pairs), "offline counts")
    need(data[m.DOC]["old S2"] == 50 and data["edit_stress"]["disagree"] == 418, "forensic counts")
    return dict(groups=data, manifest=m.OLD_MANIFEST, original_rows=len(cases),
                diagnostic_only=True, tau_cal=str(tau), tau_fixed=m.LN2)
