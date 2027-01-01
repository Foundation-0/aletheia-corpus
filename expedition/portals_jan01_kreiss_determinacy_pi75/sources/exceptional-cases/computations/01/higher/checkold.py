"""Check the direction and all wall comparisons in the CHAMP v1.6 database."""
import bz2
import hashlib
import math
import re
import sys
import zipfile

groups = [*range(4, 16), *range(23, 29)]
archive = sys.argv[1]
with open(archive, "rb") as f:
    digest = hashlib.sha256()
    for block in iter(lambda: f.read(1 << 20), b""):
        digest.update(block)
print("archive", digest.hexdigest())
z = zipfile.ZipFile(archive)


def read(n, key):
    name = f"Champ-DB/ReflectionGroups/G{n}_CHEVIE/{key}.o.m"
    if name in z.namelist():
        return z.read(name).decode()
    return bz2.decompress(z.read(name + ".bz2")).decode()


def normalize(a):
    a = list(a)
    first = next(x for x in a if x)
    d = math.gcd(*a) * (1 if first > 0 else -1)
    return tuple(x // d for x in a)


def linear(expr, names):
    text = "".join(expr.split())
    if text == "1":
        return None
    a = [0] * len(names)
    terms = re.findall(r"[+-]?[^+-]+", text)
    assert "".join(terms) == text
    for term in terms:
        sign, num, var = re.fullmatch(r"([+-]?)(?:(\d+)\*)?(P\.\d+|k\d+_\d+)", term).groups()
        a[names.index(var)] += (-1 if sign == "-" else 1) * int(num or "1")
    return normalize(a)


def parse(source, pattern, names, count):
    data = {}
    for key, value in re.findall(pattern + r"\s*:=\s*\{([^;]*)\}\s*;", source, re.S):
        h = linear(key, names)
        assert h not in data
        assert not re.sub(r"\{[\d,\s]+\}|[,\s]", "", value)
        blocks = [tuple(map(int, re.findall(r"\d+", b)))
                  for b in re.findall(r"\{([\d,\s]+)\}", value)]
        assert all(blocks)
        assert sorted(i for b in blocks for i in b) == list(range(1, count + 1))
        data[h] = tuple(sorted(tuple(sorted(b)) for b in blocks))
    assert None in data
    return data


def finer(a, b):
    ix = {x: i for i, block in enumerate(b) for x in block}
    return all(len({ix[x] for x in block}) == 1 for block in a)


print("G Irr #Rouq-gen #CM-gen R-walls CM-walls R-only CM-only strict(common) strict(union)")
totals = [0] * 6
for n in groups:
    c = read(n, "Cherednik/Gordon")
    r = read(n, "Hecke/RouquierFamilies")
    names = re.findall(r'"(k\d+_\d+)"', c)
    pairs = [(int(a), int(b)) for a, b in re.findall(r'"k_\{(\d+),(\d+)\}"', r)]
    assert names == [f"k{a}_{b}" for a, b in pairs] and names
    degree = {a: 1 + sum(i == a for i, _ in pairs) for a, _ in pairs}
    sharp = [pairs.index((a, degree[a] - b)) for a, b in pairs]
    assert all(sharp[sharp[j]] == j for j in range(len(sharp)))
    N = int(re.search(r"RModule\(Integers\(\),\s*(\d+)\)", c).group(1))
    C = parse(c, r"Results\x60Data\[\{([^}]*)\}\]\x60CMFamilies", names, N)
    R0 = parse(r, r"res\[([^\]]*)\]", [f"P.{j+1}" for j in range(len(names))], N)
    bl = re.search(r"Results\x60BlGen\s*:=\s*\[([^\]]*)\]", c, re.S)
    if len(names) > 1:
        assert bl and {linear(h, names) for h in bl.group(1).split(",")} == set(C)-{None}
    else:
        assert set(C) == set(R0) == {None}
    assert len(C) == c.count("\x60CMFamilies :=")
    assert len(R0) == r.count("res[")
    R = {None if h is None else normalize(h[j] for j in sharp): b for h, b in R0.items()}
    assert len(R) == len(R0)
    for P in [C, R]:
        assert all(finer(P[None], b) for b in P.values())
    strict_common, strict_union = 0, 0
    for h in set(C) | set(R):
        A, B = R.get(h, R[None]), C.get(h, C[None])
        assert finer(A, B), (n, h, A, B)
        if h is not None and A != B:
            strict_union += 1
            if h in C and h in R:
                strict_common += 1
    print(n, N, len(R[None]), len(C[None]), len(R)-1, len(C)-1,
          len(set(R)-set(C)), len(set(C)-set(R)), strict_common, strict_union)
    row = [len(R)-1, len(C)-1, len(set(R)-set(C)), len(set(C)-set(R)),
           strict_common, strict_union]
    totals = [a+b for a,b in zip(totals,row)]
    if n == 4:
        assert R[(0,1)] == C[(0,1)] and not finer(R0[(0,1)], C[(0,1)])
    if n == 25:
        print("G25 generic split", [b for b in C[None] if b not in R[None]],
              [b for b in R[None] if b not in C[None]])
assert totals == [507, 652, 0, 145, 11, 156]
print("All generic and wall inclusions passed.")
