"""Offline exact audit of the pinned public crawl and finite operator claims.

The DAG holds field projections and response fingerprints. This program checks
the snapshot, not the live server, Lean compilation or model inference.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json
import re

PIN = "0d669ed6400e344f5a507c0c2975ac776be8bcb514c24643b920cf79558c126f"
counts = Counter()


def check(condition, group, evidence=None):
    if not condition:
        raise ValueError((group, evidence))
    counts[group] += 1


def inventory(d):
    nodes = d["nodes"]
    by_url = {m["url"]: m for m in nodes}
    root = d["root"]
    group = "graph"
    check(len(nodes) == len(by_url) == 1977 and nodes[0]["url"] == root, group)
    check(Counter(m["status"] for m in nodes) == {200:1929, 202:11, 403:30, 404:7}, group)
    check(sum(m["bytes"] for m in nodes) == 1944850818, group)
    check(all(re.fullmatch("[a-f0-9]{64}", m["sha256"]) and not m.get("partial")
              for m in nodes), group)
    check(Counter(m["depth"] for m in nodes) == dict(enumerate([1,75,1799,56,25,21])), group)
    edges = d["edges"]
    back = d["cross_references"]
    check(len(edges) == 2300 and len(back) == 762, group)
    check(len({(u,v) for u,v,_ in edges+back}) == len(edges+back), group)
    check(all(0 <= u < v < len(nodes) and labels and
              nodes[v]["depth"] == nodes[u]["depth"] + 1 for u,v,labels in edges), group)
    check(all(nodes[v]["depth"] <= nodes[u]["depth"] and labels for u,v,labels in back), group)
    check({v for _,v,_ in edges} == set(range(1,len(nodes))), group)
    check(len(set(d["sitemap"])) == 52 and all(by_url[u]["status"] == 200
                                              for u in d["sitemap"]), group)
    repo = d["repository"]
    files = repo["members"]
    group = "corpus"
    check(len(files) == 947 and not repo["tree_truncated"], group)
    check(len(repo["metadata_literal"]) == 39 and
          not any(k.endswith("/deixiv/metadata.json") for k in files), group)
    check("papers/2026.0039/tests/test_verify.py" in repo["metadata_literal"] and
          "papers/2026.0039/metadata.json" in files, group)
    pkg = d["package"]
    check(pkg["version"] == "0.4.0" and len(pkg["wheel_members"]) == 24, group)
    check(all(by_url[u]["sha256"] == h for u,h in pkg["releases"].items()), group)
    check(all(files["sdk/src/"+k] == h for k,h in pkg["wheel_members"].items()), group)
    papers = d["papers"]
    check(len(papers) == 40 and Counter(p["volume"] for p in papers) == {1:16,2:9,3:12,4:3}, group)
    check(sum(p["comparators"] for p in papers) == 100, group)
    direct, sources, mismatch = set(), set(), []
    for i,p in enumerate(papers,1):
        key = f"2026.{i:04d}"
        pref = f"papers/{key}/"
        u = root+pref
        check(p["id"] == p["explainer"] == p["lean"]["paper_id"] == "deixiv:"+key
              and p["number"] == key and p["status"] == "published", group, key)
        check(p["author"] == ["dei"] and p["license"] == "MIT" and
              p["jsonld"] == ["ScholarlyArticle",p["title"],"dei",u], group,key)
        check(u in d["sitemap"] and by_url[u+"explainer.json"]["status"] == 200,group,key)
        for name,path in [("main.pdf","paper/main.pdf"),("citation.bib","citation.bib")]:
            check(files[pref+path] == by_url[root+"assets/"+pref+name]["sha256"],group,key)
        for name,h,j in p["receipts"]:
            m = nodes[j]
            if name.startswith("source/"):
                sources.add(name[7:])
                check(i == 1 and j == p["receipts"][0][2] and
                      d["source_sha256_0001"][name[7:]] == h,group,name)
                continue
            direct.add(j)
            check(m["status"] == 200 and m["url"] == root+"assets/"+pref+name
                  and m["sha256"] == h, group, name)
            if h != files[pref+name]:
                mismatch.append((key,name))
                check(files[pref+name] == d["difference_0007"]["site_after_one_replacement"],group)
    check((len(direct),len(sources),sum(len(p["receipts"]) for p in papers)) == (123,30,153),group)
    check(mismatch == [("2026.0007","code/data/receipts.json")],group)
    group = "lean_record"
    mods = d["lean"]["modules"]
    proof = [m for m in mods if m["role"] == "proof_module"]
    check(len(mods) == 91 and len(proof) == 66,group)
    check(sum(m["index_sha256"] is not None for m in mods) == 86, group)
    check(all(m["index_sha256"] in (None,files[m["file"]]) for m in mods),group)
    check(Counter(m["version"] for m in proof) == {"4.37.1":64,"4.36.0":2},group)
    check(all(m["lean_exit"] == m["warnings"] == m["sorry_mentions"] == 0 for m in proof),group)
    for p in papers:
        a = p["lean"]
        ms = [m for m in proof if m["file"].split("/")[1] == p["number"]]
        check(len(ms) == a["proof_module_count"] and
              sum(m["declaration_lines"] for m in ms) == a["theorem_count"] ==
              a["public_theorem_count"]+a["private_theorem_count"] and
              sum(m["private_lines"] for m in ms) == a["private_theorem_count"],group,p["id"])
    check(sum(p["lean"]["theorem_count"] for p in papers[:37]) == 2300,group)
    check(sum(m["declaration_lines"] for m in proof) == 2404 and
          sum(m["private_lines"] for m in proof) == 122,group)
    check(sum(p["lean"]["status"] == "formalized" for p in papers) == 27,group)


def atlas(a):
    group = "atlas"
    done = a["completed"]
    check(a["requested"] == 10 and len(done) == len({r[0] for r in done}) == 9,group)
    check(sum(i == j for _,i,j in done) == 6,group)
    rows = a["rows"]
    check(a["group_size"] == 64 and len({tuple(r[:4]) for r in rows}) == len(rows) == 32,group)
    check(all(0 < x <= cap and 0 < y <= cap and F(k)>0 and F(l)>0
              for *_,cap,x,y,k,l in rows),group)
    check(Counter((r[5]>r[6])-(r[5]<r[6]) for r in rows) == {-1:2,0:28,1:2},group)
    for subset,n,wins,bp in [(rows,32,31,2726),
                             ([r for r in rows if r[3].endswith("bits34")],24,23,1777),
                             ([r for r in rows if r[5] == r[6]],28,27,2338)]:
        ratios = [F(r[7])/F(r[8]) for r in subset]
        check(len(ratios) == n and sum(r<1 for r in ratios) == wins,group)
        # Bound the geometric mean without a floating-point root.
        check(F(19999-2*bp,20000)**n < prod(ratios) < F(20001-2*bp,20000)**n,group)


def holds(rule,w):
    mode,op,k = rule
    x,event,links = w
    t = 2*k if mode == "percent" else k
    b = {"<":x<t, "<=":x<=t, ">":x>t, ">=":x>=t}[op]
    first,second = links & 3, links >> 2
    return bool({"count":b,"percent":b,"and":b and event,"or":b or event,
                 "unless":b and not event,"each":b and first and second,
                 "common":b and (first & second)}[mode])


def rules(a):
    group = "rules"
    modes = ("count","percent","and","or","unless","each","common")
    codes = list(product(modes,("<","<=",">",">="),range(1,7)))
    kernel = a["kernel"]
    check(len(codes) == kernel["tables"] == 168 and kernel["worlds"] == 480 and
          168*480 == kernel["evaluations"] and kernel["memcmp"] == 0,group)
    # All integer thresholds lie between 1 and 12. Clamp tails to 0 and 13.
    worlds = list(product(range(14),range(2),range(16)))
    suite = ([(0,0,0),(0,1,9),(0,0,5)] +
             [(x,e,5) for x in range(1,7) for e in range(2)] +
             [(7,0,9),(8,0,5),(9,0,5),(10,1,5),(11,1,0),(12,0,5)])
    def table(r,ws):
        return bytes(holds(r,w) for w in ws)
    full = {r:table(r,worlds) for r in codes}
    classes = Counter(full.values())
    check(len(worlds) == 448 and len(classes) == 96 and
          Counter(classes.values()) == {1:34,2:52,3:10},group)
    check(sum(n*(n-1)//2 for n in classes.values()) == 82,group)
    check(len(set(suite)) == 21 and set(suite) <= set(worlds) and
          len({table(r,suite) for r in codes}) == 96,group)
    # Lower bound. Five functions agree off the lower tail, requiring 3 bits there.
    low = [full[(m,"<",1)] for m in ("count","and","unless","each","common")]
    check(len(set(low)) == 5 > 2**2 and all(not any(t[32:]) for t in low),group)
    pairs = [((m,">=",k),(m,">",k)) for k in range(1,7) for m in ("and","unless")]
    pairs += [(("count",">",6),("percent",">=",4))]
    pairs += [(("percent",">=",k),("percent",">",k)) for k in (4,5,6)]
    pairs += [(("percent",">",k),("percent",">=",k+1)) for k in (4,5)]
    used = set(worlds[:32])
    for r,s in pairs:
        diff = {w for w,b,c in zip(worlds,full[r],full[s]) if b != c}
        check(diff and used.isdisjoint(diff),group,(r,s))
        used.update(diff)
    check(3+len(pairs) == len(suite),group)
    group = "trials"
    rows = a["trials"]
    check(len(rows) == 240 and len({r["prompt_sha256"] for r in rows}) == 120,group)
    for r in rows:
        w = tuple(r["witness"][k] for k in ("x","event","links"))
        answers = []
        for col in ("phi_1","phi_2"):
            m,op,k = r[col][1:-1].split()
            code = (m,op,int(k))
            check(code in full,group,code)
            answers.append(holds(code,w))
        check(answers == r["labels"] and answers[0] != answers[1],group,r["id"])
        check((r["arm3b"]=="YES") == ((r["raw"]=="YES")==answers[0]),group,r["id"])
    for lang,expected in [("en",(6,59,52,52)),("zh",(46,45,43,43))]:
        sub = [r for r in rows if r["lang"] == lang]
        pairs = {}
        for row in sub:
            pairs.setdefault(row["prompt_sha256"], []).append(row)
        check(len(pairs) == 60 and all(
            len(v) == 2 and v[0]["raw"] == v[1]["raw"]
            and v[0]["error"] != v[1]["error"] and v[0]["arm3b"] != v[1]["arm3b"]
            for v in pairs.values()),group,lang)
        check(Counter(r["error"] for r in sub) == {True:60,False:60},group)
        check(tuple(sum(r["error"]==err and r[k]==ans for r in sub)
                    for k in ("arm3a","arm3b") for err,ans in [(True,"NO"),(False,"YES")])
              == expected,group,lang)
    gaps = [(i,f) for g,i,f in a["guard"] if not g]
    check(len(gaps) == 20 and all(i=="GAP" for i,_ in gaps)
          and sum(f!="GAP" for _,f in gaps)==19,group)


def controls():
    group = "operators"
    def dot(x,y):
        return sum(i*j for i,j in zip(x,y,strict=True))
    def mv(a,x):
        return tuple(dot(r,x) for r in a)
    def tr(a):
        return tuple(zip(*a))
    def mul(a,b):
        return tuple(mv(tr(b),r) for r in a)
    # A conservative step and a bypass that preserves the fixed line.
    a = ((F(3,4),F(1,4)),(F(1,4),F(3,4)))
    b = ((0,1),(1,0))
    x,y = (3,-1),(2,5)
    check(mv(a,(1,1)) == mv(b,(1,1)) == (1,1) and
          mv(b,mv(a,x)) == (0,2) and mul(tr(b),b) == ((1,0),(0,1)),group)
    check(dot(y,mv(b,mv(a,x))) == dot(mv(tr(a),mv(tr(b),y)),x) == 10,group)
    c = ((0,-1),(1,0))
    check(mul(tr(c),c) == ((1,0),(0,1)) and sum(mv(c,(1,1))) == 0,group)
    check(dot((6,F(-1,2)),(1,10)) == dot(x,y) == 1,group)
    check(64%64 == 256%64 == 0 and 64%256 != 256%256,group)
    check((5-3)>2*F(3,4) and 5-1 == 3+1 and 5-2 < 3+2,group)
    scores = (5,4,3)
    shifted = tuple(i+j for i,j in zip(scores,(0,0,3)))
    check(scores[0] > scores[1] > scores[2] and shifted[2] > shifted[0] > shifted[1],group)
    # A constant change of coordinates cannot fix a nonzero cycle residual.
    potentials = (3,-1,2)
    grad = tuple(potentials[(i+1)%3]-potentials[i] for i in range(3))
    check(sum(grad) == 0 and sum(g+1 for g in grad) == 3,group)
    # Recomputed switch changes the forward map outside the frozen region.
    def gate(x):
        return 2 if x > 0 else 1
    check(gate(1)*(-1) != gate(-1)*(-1),group)
    # Safe-tag invariant and the all-reject null have different utility.
    flags = (False,True)
    for allow_all_safe in flags:
        accepted = [bad for bad in flags if allow_all_safe and not bad]
        check(not any(accepted) and len(accepted) == int(allow_all_safe),group)
    p = ((1,0),(0,0))
    q = ((2,0),(0,0))
    check(mul(p,q)==mul(q,p)==q and 2*q[0][0]==4,group)


def main():
    raw = Path(__file__).with_name("deixiv_link_dag.json").read_bytes()
    check(sha256(raw).hexdigest() == PIN,"snapshot")
    d = json.loads(raw)
    inventory(d)
    atlas(d["atlas"])
    rules(d["rules"])
    controls()
    print("DEIXIV ASTRA PASS",sum(counts.values()),"checks")
    print(" ".join(f"{k}={v}" for k,v in sorted(counts.items())))
    print("papers=40 direct=123 nested=30 lean_modules=66 declarations=2404")
    print("sample_top=6/9 cap_wins=31/32 equal_bytes=27/28")
    print("rules=168 classes=96 equivalent_pairs=82 minimum_fixed_worlds=21")


if __name__ == "__main__":
    main()
