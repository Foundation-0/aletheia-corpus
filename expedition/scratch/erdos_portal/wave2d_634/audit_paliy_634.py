"""Reproduce intersection, run from this directory with python3 -I -B audit_paliy_634.py."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import urlopen
from math import gcd, isqrt
from collections import Counter
import sys

root = Path(__file__).resolve().parent
rev = "d5f1ec7bed4e368297166d347e19590dc2bb9b24"
base = "https://raw.githubusercontent.com/DenisUkranian/erdos-634-tilings/" + rev + "/research/"
sources = {
    "2026-12-13/global/census.py": "a1d1099d83ec71c1a2adac42cf36abf26cf3647082d68a5d709e0370410e9282",
    "2026-12-13/global/theta_frame.py": "766c247327c089cb9d33fb7f9fb99e913cd7060e889e9173ff62cd6d459b68a1",
    "2026-11-19/nov19/global/decision.py": "0c8a883b2b4564b312ef1dc43186746155b56c7b045e9199a15fdfd9670f5d29",
    "2026-11-19/nov19/squareclasses/classify.py": "fdcb49f750def315a8fd19660d8c60ed7357bf8dc18cdaff305333bcaba895b3",
    "2026-11-19/nov19/tripleproducts/check_rows.py": "b079641259b0b2a9f4b270c0b58c24fe4e2c20875ac78fd0273dbc968a2e848f",
    "2026-11-19/nov19/powers/check_powers.py": "3d2425271dfe64269b4fd130df0937abb6baadb5991e409c56dfc31549dd7838",
}

with TemporaryDirectory(prefix="paliy634_") as tmp:
    for name, digest in sources.items():
        with urlopen(base+name, timeout=30) as stream:
            data = stream.read()
        if sha256(data).hexdigest() != digest:
            raise ValueError(name)
        target = Path(tmp)/name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    sys.path[:0] = [str(Path(tmp)/d/"global") for d in ("2026-12-13", "2026-11-19/nov19")]
    import census
    import decision
    from check_rows import norm_rows
    X = 10**6
    stages, _, _ = census.census(X, norm_rows, decision)
    last = stages[-1]
    digest = sha256("".join(f"{n}\n" for n in range(1, X+1) if census.status(last[n])=="residual").encode()).hexdigest()
    if digest != "6b8314e20fc681e8346b2c444f693713f8e2ddcb68b2fc8333d6baba8a8dadfc":
        raise ValueError(digest)
    print("source", rev)
    print("Paliy final residual digest matches census.txt", digest)
    initial = {int(x) for x in (root/"open6").read_text().splitlines() if not x.startswith("#")}
    additions = {int(x.split()[0]) for x in (root/"v8.tsv").read_text().splitlines() if not x.startswith("N")}
    filt = initial-additions
    vals = {}
    for u in range(2, 101):
        for v in range(u+1, 2*u):
            if gcd(u,v) != 1:
                continue
            d = v-u
            b = d*(u+v)
            g = v+2*((u+d-1)//d)
            for t in range(g, isqrt(X//b)+1):
                n = b*t*t
                if n > 400 and n in filt:
                    vals.setdefault(n, []).append((u,v,t))
    print("intersection",len(vals),Counter(census.status(last[n]) for n in vals))
    rows = ["N\tu\tv\tg\tPaliy_status\tfirst_yes_stage\tPaliy_families"]
    for n in sorted(vals):
        first = next((name for (name, _), table in zip(census.STAGES, stages) if table[n]&census.YES), "-")
        for u,v,t in vals[n]:
            names = ",".join(name for name,bit in census.BIT.items() if last[n]&bit)
            rows.append("\t".join(map(str,(n,u,v,t,census.status(last[n]),first,names))))
    (root/"paliy_intersection.tsv").write_text("\n".join(rows)+"\n")
    print("rows",len(rows)-1)
    print("additional coverage by stage", Counter(r.split("\t")[5] for r in rows[1:]))
