#!/usr/bin/env python3
"""Standalone offline verification. Integer and Fraction arithmetic throughout."""
import ast
from bisect import bisect_left
from collections import Counter
from copy import deepcopy
import csv
from datetime import datetime
from fractions import Fraction
from hashlib import sha256
from html import unescape
import json
from math import gcd, lcm
from operator import mul
from pathlib import Path
import re
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
PRIOR = ROOT / "prior_art"
DIMS = (*range(13, 21), *range(25, 33))
T = 10**12
SITE = "https://spherical-codes.org/"
PLAIN = "c2c589a186cb14dd49f1cffab89aca11d4246a6bee7415262e6a85fb4e8dbdaa"
HTML = "06360267b994a1282934a77c105726a546ffccb83db3517e40fb0847e9fbfb80"
DATA = "03d21c99027f5b939e070d653e35aa2f9c2657d098a0eed1b73dd88ff2ce087d"


class Invalid(ValueError):
    pass


def require(test, message):
    if not test:
        raise Invalid(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def decimal_units(s):
    require(re.fullmatch(r"0\.\d{1,12}", s) is not None, "bad benchmark token")
    return int(s[2:].ljust(12, "0"))


def pin_sources():
    require(digest(PRIOR/"cohn.txt") == PLAIN and digest(PRIOR/"cohn.html") == HTML,
            "primary snapshot digest")
    pages = {}
    with (PRIOR/"sources.csv").open(encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f):
            path = PRIOR/r["file"]
            require(path.name not in pages and path.parent == PRIOR, "page path")
            require(digest(path) == r["sha256"] and path.stat().st_size == int(r["bytes"]),
                    "page digest or length")
            require(r["local_saved_utc"].endswith("+00:00") and
                    r["response_date_utc"].endswith("+00:00"), "page time")
            pages[path.name] = r["url"]
    for stem in ("cohn", "latest", "closing"):
        require(pages[stem+".txt"] == SITE+"plain" and pages[stem+".html"] == SITE, "table URL")
    require(pages["rules.html"] == SITE+"upload-code", "upload rule URL")
    seeds = {}
    for line in (PRIOR/"seeds/sources.tsv").read_text().splitlines():
        utc, http, h, name, url = line.split("\t")
        require(datetime.fromisoformat(utc).isoformat().endswith("+00:00") and
                http.endswith(" GMT"), "seed time")
        d,n = map(int, name.removesuffix(".csv").split("-"))
        require(d in DIMS and 2*d < n <= 1024 and name == f"{d}-{n}.csv" and
                (d,n) not in seeds and url == f"{SITE}coordinates/{d}/{n}", "seed identity")
        raw = (PRIOR/"seeds"/name).read_bytes()
        require(sha256(raw).hexdigest() == h, "seed digest")
        lines = raw.splitlines()
        require(len(lines) == n and all(r.count(b",")==d-1 for r in lines), "seed shape")
        seeds[d,n] = (url,h)
    require(len(seeds) == len(list((PRIOR/"seeds").glob("*.csv"))), "seed inventory")
    return seeds


def load_table(stem):
    csv.field_size_limit(2**22)
    codes = {d: {} for d in DIMS}
    with (PRIOR/(stem+".txt")).open(encoding="utf-8") as f:
        for fields in csv.reader(f):
            d,n = map(int, fields[:2])
            if d in codes:
                require(n not in codes[d] and 2*d < n <= 1024, "plain table keys")
                codes[d][n] = (fields[2], ",".join(fields[3:]))
    refs = {}
    # Match the coordinate and information links, independently of row IDs.
    links = re.compile(r'<a href="/coordinates/(\d+)/(\d+)">(\d+)</a>.*?'
                       r'<a href="/code/(\d+)/(\d+)">([\d.]+)</a></td><td>(.*?)</td>')
    for a,b,c,e,h,t,raw in links.findall((PRIOR/(stem+".html")).read_text()):
        d,n = int(a),int(b)
        if d in codes:
            require(a==e and b==c==h and (d,n) not in refs and codes[d][n][0]==t,
                    "HTML/plain inconsistency")
            refs[d,n] = " ".join(unescape(re.sub(r"<.*?>","",raw.partition("<br>")[0])).split())
    expanded = {}
    for d,rows in codes.items():
        ns = sorted(rows)
        require(ns[-1] == 1024 and ns[0] == 2*d+1, "table endpoints")
        require(all(decimal_units(rows[x][0]) < decimal_units(rows[y][0])
                    for x,y in zip(ns,ns[1:])), "nonincreasing table")
        for n in range(2*d+1,1025):
            m = ns[bisect_left(ns,n)]
            expanded[d,n] = (m,*rows[m],refs[d,m])
    require(len(refs) == sum(map(len,codes.values())), "table cardinality")
    print(stem, "explicit", len(refs), "expanded", len(expanded))
    return expanded


def check_expansion(table):
    with (PRIOR/"benchmarks.csv").open(encoding="utf-8", newline="") as f:
        rows = csv.reader(f)
        require(next(rows) == ["d","N","source_N","token","polynomial","reference"], "columns")
        for (d,n),(m,t,p,ref) in table.items():
            require(next(rows) == [str(d),str(n),str(m),t,p,ref], "incorrect deletion benchmark")
        require(next(rows,None) is None, "extra benchmark")


def reject_number(_):
    raise Invalid("noninteger JSON number")


def reject_duplicates(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def parse(raw):
    return json.loads(raw, object_pairs_hook=reject_duplicates, parse_float=reject_number,
                      parse_constant=reject_number)


def full_rank(points,d):
    basis = {}
    p = 1000000007
    for point in points:
        v = [a % p for a in point]
        for k in range(d):
            if not v[k]:
                continue
            if k not in basis:
                scale = pow(v[k], -1, p)
                basis[k] = [scale*x % p for x in v]
                if len(basis) == d:
                    return True
                break
            a = v[k]
            v = [(x-a*y) % p for x,y in zip(v,basis[k])]
    return False


def check_bound(z,b,ceiling):
    require(z*T < ceiling*b, "pair at or above benchmark")
    require(z*T <= (ceiling-1)*b, "same twelve-place ceiling")


def compare_root(best,poly):
    page = (PRIOR/"27-59.html").read_text()
    require("<code>"+poly+"</code>" in page, "different polynomial on root page")
    token = re.search(r"Root: 0\.(\d+)…",page)[1]
    a,q = int(token),10**len(token)
    # Form Q(Y) = q^75 P((a+Y)/q) by Horner, in increasing degree.
    coeff = []
    for term in re.findall(r"[+-]?[^+-]+",poly):
        b,_,x = term.partition("*")
        k = 0 if not x else 1 if x=="x" else int(x.removeprefix("x^"))
        require(k == 75-len(coeff), "unexpected polynomial powers")
        coeff.append(int(b))
    require(len(coeff)==76, "polynomial degree")
    v = [coeff[0]]
    for i,c in enumerate(coeff[1:],1):
        v = [a*s+t for s,t in zip(v+[0],[0]+v)]
        v[0] += c*q**i
    require(v[0]*sum(v)<0 and abs(v[1])>sum(k*abs(v[k]) for k in range(2,len(v))),
            "root not isolated")
    require(best*q < a, "did not improve isolated root")
    print("PASS 27 59 below isolated degree-75 root")


def geometry(obj,key,bench):
    d,n = key
    m,t,poly,_ = bench
    require(set(obj) == {"d","N","source_N","cohn","method","vectors","maximum",
                         "multiplicity","pair"}, "certificate fields")
    require(all(type(obj[k]) is int for k in ("d","N","source_N","multiplicity")),
            "integer metadata")
    require(d in DIMS and 2*d < n <= 1024 and (obj["d"],obj["N"]) == key, "dimension or size")
    require(obj["source_N"] == m and obj["cohn"] == t, "incorrect baseline")
    require(obj["method"] in ("algebraic","refinement"), "unknown method")
    for name in ("maximum","pair"):
        require(type(obj[name]) is list and len(obj[name]) == 2 and
                all(type(x) is int for x in obj[name]), "bad pair or fraction")
    rows = obj["vectors"]
    require(type(rows) is list and len(rows) == n, "row count")
    den, vectors = [], []
    for row in rows:
        require(type(row) is list and len(row)==d+1 and all(type(v) is int for v in row),
                "noninteger or wrong width")
        a,*x = row
        require(a > 0, "nonpositive denominator")
        require(sum(v*v for v in x) == a*a, "off sphere")
        require(gcd(*row) == 1, "unreduced vector")
        den.append(a)
        vectors.append(x)
    ceiling = decimal_units(t)
    top,bottom = -2,1
    total = multiplicity = 0
    for i,u in enumerate(vectors):
        for j in range(i+1,n):
            z = sum(map(mul,u,vectors[j]))
            b = den[i]*den[j]
            check_bound(z,b,ceiling)
            comparison = z*bottom - b*top
            if comparison > 0:
                top,bottom,first,multiplicity = z,b,[i+1,j+1],1
            elif comparison == 0:
                multiplicity += 1
            total += 1
    require(total == n*(n-1)//2 and top > 0, "pair count or maximum sign")
    best = Fraction(top,bottom)
    require(obj["maximum"] == [best.numerator,best.denominator], "wrong exact maximum")
    require(obj["pair"] == first and obj["multiplicity"] == multiplicity, "wrong contact")
    require(full_rank(vectors,d), "rank deficient")
    if poly == "7*x-1":
        require(7*top < bottom, "failed algebraic comparison")
    if key == (27,59):
        compare_root(best,poly)
    if d==26 and 72<=n<=74:
        require(191*top*top+2*top*bottom < bottom*bottom, "failed quadratic comparison")
    return best,(top*T+bottom-1)//bottom,total


def old_pair(r,d,m,best):
    i,j = map(int,r["old_pair"].split("-"))
    require(1 <= i < j <= m, "seed pair indices")
    raw = (PRIOR/f"seeds/{d}-{m}.csv").read_text().splitlines()
    x,y = [[Fraction(a) for a in raw[k-1].split(",")] for k in (i,j)]
    dot = sum(a*b for a,b in zip(x,y))
    require(dot > 0 and dot**2 > best**2 * sum(a*a for a in x) * sum(b*b for b in y),
            "no strict old pair")


def compare_row(r,obj,table,seeds,result):
    d,n = obj["d"],obj["N"]
    m,t,_,credit = table[d,n]
    best,new,total = result
    old = decimal_units(t)
    require(r["method"] == obj["method"] and int(r["source_N"]) == m and
            r["prior"] == ("explicit" if n==m else "inherited") and
            r["cohn_credit"] == credit, "comparison source")
    require(r["cohn"] == t.ljust(14,"0") and r["new_ceiling"] == f"0.{new:012d}"
            and int(r["ticks"]) == old-new, "wrong tick count")
    require([int(r["max_num"]),int(r["max_den"])] == obj["maximum"] and
            [int(v) for v in r["pair"].split("-")] == obj["pair"] and
            int(r["multiplicity"]) == obj["multiplicity"] and int(r["pairs"]) == total,
            "comparison score")
    scale = 10**24
    require(Fraction(r["lower_24"])*scale == (best*scale)//1 and
            Fraction(r["upper_24"])*scale == -((-best*scale)//1), "wrong interval")
    if obj["method"] == "refinement":
        origin = int(r["seed_N"])
        require(origin>=n and (r["seed_url"],r["seed_sha256"])==seeds[d,origin]
                and r["seed_credit"]==table[d,origin][3], "seed provenance")
        old_pair(r,d,m,best)
        if origin!=m:
            require((d,n,origin)==(32,177,179), "unexpected starting size")
            path = "search/from179/32-177.csv"
        else:
            path = f"search/out/{d}-{n}.csv"
        require(r["construction"]==("same size" if origin==n else "deletion and reoptimization"),
                "deletion label")
    else:
        require(not any(r[k] for k in ("seed_url","seed_N","seed_credit","seed_sha256","old_pair")),
                "algebraic seed")
        path = ("higher" if d >= 27 else "designs")+f"/wins/d{d}_n{n}.csv"
    require(r["directions"] == path and (ROOT/path).is_file(), "directions path")
    # Check that the angle to the saved direction has positive cosine and
    # squared sine below 10^-32, independently of the rationalization scheme.
    lines = (ROOT/path).read_text().splitlines()
    require(len(lines)==n, "directions count")
    for line,(a,*v) in zip(lines,obj["vectors"]):
        y = [Fraction(b) for b in line.split(",")]
        require(len(y)==d, "direction width")
        k = lcm(*(b.denominator for b in y))
        u = [b.numerator*(k//b.denominator) for b in y]
        inner = sum(map(mul,v,u))
        square = a*a * sum(b*b for b in u)
        require(inner>0 and (square-inner*inner)*10**32 < square, "direction mismatch")


def corruptions(pristine,key,bench):
    def reject(label, reason, test):
        try:
            test()
        except Invalid as exc:
            require(str(exc)==reason, "wrong mutation guard "+label+" "+str(exc))
            print("REJECT",label,"|",reason)
            return
        raise Invalid("accepted mutation "+label)

    def change(label,reason,edit):
        obj = deepcopy(pristine)
        edit(obj)
        reject(label,reason,lambda:geometry(obj,key,bench))

    def perturb(obj):
        obj["vectors"][0][1] += 1

    def close_pair(obj):
        a,x,y,*tail = obj["vectors"][0]
        k = 100
        # Rotate by a nonzero rational angle in a coordinate plane.
        require(x!=0 or y!=0, "choose a different test point")
        row = [(k*k+1)*a,(k*k-1)*x-2*k*y,2*k*x+(k*k-1)*y,
               *((k*k+1)*z for z in tail)]
        g = gcd(*row)
        obj["vectors"][1] = [z//g for z in row]

    change("increment numerator","off sphere",perturb)
    change("distinct near-copy","pair at or above benchmark",close_pair)
    change("repeated unit vector","pair at or above benchmark",
           lambda o:o["vectors"].__setitem__(1,o["vectors"][0]))
    change("lost column","noninteger or wrong width",lambda o:o["vectors"][0].pop())
    change("boolean","noninteger or wrong width",lambda o:o["vectors"][0].__setitem__(1,True))
    change("negative denominator","nonpositive denominator",
           lambda o:o["vectors"][0].__setitem__(0,-1))
    change("missing point","row count",lambda o:o["vectors"].pop())
    change("wrong dimension","dimension or size",lambda o:o.update(d=21))
    change("forged incumbent","incorrect baseline",lambda o:o.update(cohn="0.99"))
    change("forged inheritance","incorrect baseline",lambda o:o.update(source_N=1025))
    change("understated maximum","wrong exact maximum",lambda o:o.update(maximum=[0,1]))
    change("wrong witness","wrong contact",lambda o:o.update(pair=[1,1]))
    change("wrong multiplicity","wrong contact",lambda o:o.update(multiplicity=0))
    reject("duplicate field","duplicate JSON key",lambda:parse('{"N":1,"N":1}'))
    reject("decimal JSON","noninteger JSON number",lambda:parse("[1.0]"))
    reject("NaN","noninteger JSON number",lambda:parse("[NaN]"))
    c = decimal_units(bench[1])
    reject("equality","pair at or above benchmark",lambda:check_bound(c,T,c))
    reject("half tick","same twelve-place ceiling",lambda:check_bound(2*c-1,2*T,c))
    check_bound(c-1,T,c)


def integrity():
    for node in ast.walk(ast.parse(Path(__file__).read_text())):
        require(not isinstance(node, ast.Assert), "assertion")
        if isinstance(node,ast.Constant):
            require(type(node.value) in (int,str,bytes,bool,type(None)), "numeric literal")
        if isinstance(node,ast.Name):
            require(node.id not in ("float","complex","Decimal"), "forbidden number type")
    print("Source audit passed")
    index = ROOT/"DATA_SHA256SUMS"
    require(digest(index)==DATA, "data manifest digest")
    for line in index.read_text().splitlines():
        h,name = line.split("  ")
        require(digest(ROOT/name)==h, "input digest "+name)
    codes = ROOT/"codes"
    inventory = {p.name:digest(p) for p in codes.glob("*.json")}
    require((codes/"SHA256SUMS").read_text() ==
            "".join(f"{inventory[p]}  {p}\n" for p in sorted(inventory)), "certificate hashes")
    return inventory


def verify():
    inventory = integrity()
    seeds = pin_sources()
    table = load_table("cohn")
    check_expansion(table)
    latest = load_table("latest")
    closing = load_table("closing")
    require(all(table[d,n][0]==n for d,n in seeds), "seed without explicit source")
    print("Pinned coordinates",len(seeds))
    with (ROOT/"comparisons.csv").open(encoding="utf-8",newline="") as f:
        records = list(csv.DictReader(f))
    require(len(records)==len(inventory)>0, "incomplete comparisons")
    seen = {}
    results = Counter()
    dimensions = Counter()
    for r in records:
        d,n = key = int(r["d"]),int(r["N"])
        name = f"d{d}-n{n:04d}.json"
        require(key not in seen and key in table and name in inventory and
                r["certificate"]=="codes/"+name, "duplicate or unlisted code")
        obj = parse((ROOT/"codes"/name).read_bytes())
        bench = table[key]
        require(bench == latest[key] == closing[key], "comparison changed at recheck")
        result = geometry(obj,key,bench)
        compare_row(r,obj,table,seeds,result)
        if not seen:
            corruptions(obj,key,bench)
        _,new,count = result
        seen[key] = (new,r["covered_by_N"])
        results[obj["method"]] += 1
        results[r["prior"]] += 1
        results["points"] += n
        results["pairs"] += count
        dimensions[d] += 1
        print("PASS",d,n,obj["method"],r["prior"],bench[0],bench[1],
              "->",r["new_ceiling"],"ticks",r["ticks"],"pairs",count)
    require(set(dimensions)==set(DIMS), "dimension coverage")
    # Test dominance against ALL larger witnesses, including nonadjacent sizes.
    review = set()
    with ZipFile(ROOT/"review_integer_directions.zip") as zf:
        for (d,n),(new,mark) in seen.items():
            larger = [(score,-k) for (a,k),(score,_) in seen.items() if a==d and k>n]
            if larger and min(larger)[0] <= new:
                require(mark==str(-min(larger)[1]), "unmarked deletion redundancy")
                continue
            require(mark=="", "spurious redundancy")
            filename = f"{d}-{n}.csv"
            review.add(filename)
            rows = parse((ROOT/f"codes/d{d}-n{n:04d}.json").read_bytes())["vectors"]
            exported = zf.read(filename).decode("ascii").splitlines()
            require(len(exported)==n and all(line.split(",")==list(map(str,v[1:]))
                    for line,v in zip(exported,rows)), "review directions")
        require(sorted(review)==sorted(zf.namelist()), "review selection")
    for d in DIMS:
        print("Dimension",d,dimensions[d])
    print("PASS certificates",len(seen),"nonredundant",len(review),
          "algebraic",results["algebraic"],"refinements",results["refinement"],
          "explicit",results["explicit"],"inherited",results["inherited"],
          "points",results["points"],"pairs",results["pairs"])


if __name__ == "__main__":
    verify()
