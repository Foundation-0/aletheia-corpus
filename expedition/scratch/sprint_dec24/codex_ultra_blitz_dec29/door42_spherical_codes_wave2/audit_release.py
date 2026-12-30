"""Supplemental checks using the verified comparison ledger. No network or optimizer."""
import csv
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from zipfile import ZipFile

BASE = Path(__file__).resolve().parent


def require(condition,reason):
    if not condition:
        raise ValueError(reason)


def check_public(d,m,best):
    path = BASE/f"prior_art/{d}-{m}.csv"
    if not path.is_file():
        path = BASE/f"prior_art/seeds/{d}-{m}.csv"
    points = [[Fraction(x) for x in row.split(",")] for row in path.read_text().splitlines()]
    require(len(points)==m and all(len(p)==d for p in points),"old file shape")
    norms = [sum(t*t for t in v) for v in points]
    for i,j in combinations(range(m),2):
        z = sum(x*y for x,y in zip(points[i],points[j]))
        if z>0 and z*z > best*best*norms[i]*norms[j]:
            return i+1,j+1
    raise ValueError("no strict public pair")


def main():
    with (BASE/"comparisons.csv").open(encoding="utf-8",newline="") as f:
        rows = list(csv.DictReader(f))
    with (BASE/"prior_art/benchmarks.csv").open(encoding="utf-8",newline="") as f:
        bounds = {(int(r["d"]),int(r["N"])): Fraction(r["token"]) for r in csv.DictReader(f)}
    gaps = []
    keys = {(int(r["d"]),int(r["N"])) for r in rows}
    print("Algebraic comparison, published size, one-based pair with larger normalized product")
    for row in rows:
        d,n,m = map(int,(row["d"],row["N"],row["source_N"]))
        t = Fraction(int(row["max_num"]),int(row["max_den"]))
        s = Fraction(row["new_ceiling"])
        if row["method"]=="algebraic":
            print(d,n,m,*check_public(d,m,t))
        gaps.append((s-t,d,n))
        require(d<=32 and s-t>Fraction(24,2**53),"rounding margin")
        for k in range(2*d+1,n):
            require(s>=bounds[d,k] or (d,k) in keys,"unaccounted consequence by deletion")
    gap,d,n = min(gaps)
    print("All improved smaller sizes implied by these ceilings are accounted for.")
    print("Least slack below new ceiling",d,n,gap)
    print("Floor in units of 10^-21",gap*10**21//1)
    print("All",len(gaps),"slacks exceed 24 / 2^53.")
    archive = BASE/"review_integer_directions.zip"
    with ZipFile(archive) as z:
        width = max(len(v) for f in z.namelist() for line in z.read(f).splitlines()
                    for v in line.split(b","))
        largest = max(f.file_size for f in z.infolist())
        require(len(z.filelist)<=10000 and width<=128 and largest<=8*2**20
                and archive.stat().st_size<=256*2**20,"review archive limits")
        print("Review files",len(z.filelist),"max field width",width,"max file bytes",largest)
    print("PASS")


if __name__ == "__main__":
    main()
