"""Extra source and finite checks for the comparison argument. No compilation."""
import ast
from hashlib import sha256
from itertools import product
from pathlib import Path
import runpy
import sys
import tomllib


ROOT = Path(__file__).resolve().parent
CUTOFF = "OAI.CategoryTheory.Globular.CutoffExpansion"
IMPORTS = {
    "Range": ("Range.Comparison",),
    "Range.Closure": (),
    "Range.Path": (),
    "Range.Shape": (),
    "Range.Submodel": (),
    "Range.Transport": ("Range.Path",),
    "Range.Expansion": ("Range.Closure", "Range.Submodel", "Range.Shape", "Range.Transport"),
    "Range.Quotients": ("Range.Expansion",),
    "Range.Comparison": ("Range.Quotients",),
}
FORBIDDEN = {"universal_hitting", "product_counterexample", "ramsey_cospherical",
             "elementary_expansion", "IsCellular"}
PIN = "dbc66a40cbc3687db5d01fd121de0542da04191b22aa58d2807ea63fbfa62d1f"
STATIC = runpy.run_path(str(ROOT / "verify_lean4_wave2_static.py"))
AUDIT = runpy.run_path(str(ROOT / "verify_lean4_wave2_independent.py"))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def reject(condition, message):
    try:
        check(condition, message)
    except ValueError:
        return
    raise ValueError("accepted negative control " + message)


def read_sources():
    seen = set()
    lines = []
    names = set()
    def visit(mod, trail):
        check(mod in IMPORTS and mod not in trail, "cycle or unknown import")
        if mod in seen:
            return
        src = ROOT / Path(*mod.split(".")).with_suffix(".lean")
        data = src.read_bytes()
        raw = data.decode("utf-8")
        deps, toks = STATIC["parse"](raw)
        ts, imports, _, theorems = AUDIT["syntax"](raw)
        check("uncompiled_source" in raw and toks == ts and deps == imports, mod)
        check(not FORBIDDEN.intersection(toks), "cellularity or target used")
        expected = (() if mod == "Range" else ("Mathlib", CUTOFF)) + IMPORTS[mod]
        check(tuple(deps) == expected, "unexpected imports")
        for d in IMPORTS[mod]:
            visit(d, trail | {mod})
        for name, _, _, _ in theorems:
            check(name not in names, "duplicate theorem " + name)
            names.add(name)
        lines.append(mod + " " + sha256(data).hexdigest())
        seen.add(mod)
    visit("Range", set())
    check(seen == set(IMPORTS), "unreachable source")
    check({p.stem for p in (ROOT / "Range").glob("*.lean")} ==
          {k.split(".")[-1] for k in seen if k != "Range"}, "unreviewed file")
    check({"expansion_bijective_le", "split_bijective_iff_joined",
           "expansion_bijective_succ_of_comparison"} <= names, "missing theorem")
    check(sha256("\n".join(sorted(lines)).encode()).hexdigest() == PIN, "range pin")
    src = (ROOT / "Range/Quotients.lean").read_text()
    check("k+1 ≤ n → Function.Bijective" in src, "degree convention")
    reject("k+1 ≤ n → Function.Bijective" in src.replace("k+1 ≤ n", "k ≤ n"), "index shift")
    src = (ROOT / "Range/Comparison.lean").read_text()
    check("(D : ExpansionComparison Y n)" in src, "explicit extra hypothesis")
    reject("(D : ExpansionComparison Y n)" in src.replace("ExpansionComparison Y n", "True"),
           "dropped comparison")
    root = tomllib.loads((ROOT / "lakefile.toml").read_text())
    for path in ("lakefile-range.toml", "SingleFile/lakefile.toml"):
        other = tomllib.loads((ROOT / path).read_text())
        check(other["require"] == root["require"] and other["leanOptions"] == root["leanOptions"],
              "config pin")
    print("uncompiled_source | 9 additional modules | no cellularity or target imports")


def shape_checks():
    # For the face category every strict face remembers its first side.
    count = 0
    for n, k in product(range(24), repeat=2):
        faces = () if n > k else ("id",) if n == k else (0, 1)
        if n == k:
            check(faces == ("id",), "globe endomorphism")
        elif k:
            lower = () if n > k-1 else ("id",) if n == k-1 else (0, 1)
            composites = {b if a == "id" else a for a, b in product(lower, (0, 1))}
            check(set(faces) == composites, "face factorization")
        count += 1
    reject({0, 1} == {0}, "missing target")
    tables = 0
    for n in range(1, 13):
        for h, k in product(range(1, n+1), repeat=2):
            for d in range(min(h, k)):
                check(d < n, "seam below n")
                # The two labels project to one seam. A second lift would destroy uniqueness.
                for seam in range(3):
                    lifts = {j for j in range(3) if (j+1) % 3 == seam}
                    check(len(lifts) == 1, "unique seam lift")
                tables += 1
    reject(len({j for j in range(4) if j % 2 == 0}) == 1, "noninjective endpoint")
    print("shape checks", count, "dimension pairs,", tables, "table seams")


def quotient_checks():
    # Finite split maps on quotients. The loop shift and obstruction are separate.
    trials = 0
    for a in range(1, 5):
        for b in range(a, a+4):
            for vals in product(range(a), repeat=b-a):
                r = tuple(range(a)) + vals
                for labels in product(range(a+1), repeat=b-a):
                    cls = tuple(range(a)) + labels
                    if any(cls[j] == cls[k] and r[j] != r[k]
                           for j, k in product(range(b), repeat=2)):
                        continue
                    check(all(r[j] == j for j in range(a)), "split")
                    onto = set(cls[:a]) == set(cls)
                    fixed = all(cls[r[j]] == cls[j] for j in range(b))
                    check(onto == fixed, "retraction obstruction")
                    trials += 1
    # A fresh unjoined loop in degree n+1 is compatible with the lower tests.
    for n in range(16):
        q = lambda j: 1 + int(j == n+1)
        check(all(q(j) == 1 for j in range(n+1)), "lower range")
        reject(q(n+1) == 1, "uncontrolled higher loop")
    print("quotient checks", trials, "split examples, 16 degree controls")


def comparison_checks():
    # Arrows form a cyclic group at each object. A commuting square is determined
    # by its top edge and the two vertical arrows. The diagonal is the zero arrow.
    trials = 0
    for m in range(2, 16):
        for a, b, p in product(range(m), repeat=3):
            q = (b+p-a) % m
            check((a+q) % m == (p+b) % m, "commuting comparison")
            if p == 0:
                check(q == (b-a) % m, "joint source")
            if p == q == 0:
                check(a == b, "diagonal loop")
            reject((a+q+1) % m == (p+b) % m, "mutated square")
            trials += 1
    # Objectwise comparison alone imposes no square on a nontrivial loop.
    reject(1 % 2 == 0, "missing square")
    print("comparison checks", trials, "cyclic squares with matched negative controls")


if __name__ == "__main__":
    tree = ast.parse(Path(__file__).read_text())
    check(not any(isinstance(t, ast.Assert) or
                  (isinstance(t, ast.Constant) and isinstance(t.value, (float, complex)))
                  for t in ast.walk(tree)), "inexact arithmetic")
    read_sources()
    shape_checks()
    quotient_checks()
    comparison_checks()
    print("PASS finite checks only | degree n+1 depends on a comparison model")
