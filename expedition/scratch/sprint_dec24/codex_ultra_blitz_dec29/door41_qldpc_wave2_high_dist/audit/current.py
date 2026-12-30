import csv, json, sys, math
from pathlib import Path
from fractions import Fraction
from collections import Counter

root = Path(__file__).resolve().parent.parent
D = root / "audit" / sys.argv[1]


def preload(path):
    with open(path) as f:
        records = list(csv.DictReader(f))
    for a in records:
        for j in ("n", "k", "d", "w"):
            a[j] = int(a[j])
        a["level"] = ["single", "bilayer", "unrestricted"].index(a["class"])
        a["dc"] = int(a["d_circ"] or 0)
    return records


board = preload(D / "board.csv")
pending = preload(D / "pending.csv")
S = []
for slug in sys.argv[2:]:
    a = json.loads((root / "designs" / (slug + ".json")).read_text())
    n, k, d = map(int, slug.split("-")[:3])
    w = max(map(len, a["X"] + a["Z"]))
    S.append(
        dict(
            slug=slug,
            n=n,
            k=k,
            d=d,
            w=w,
            dc=d,
            level=a["layers"] - 1,
            source="staged",
            type="CSS",
        )
    )


def knapsack(eligible, N):
    best = [(0, [])]
    for i in range(1, N + 1):
        choices = [best[-1]] + [
            (v["k"] + best[i - v["n"]][0], best[i - v["n"]][1] + [v["slug"]])
            for v in eligible
            if v["n"] <= i
        ]
        best.append(max(choices, key=lambda z: z[0]))
    return best[-1]


def solo(A):
    return (
        sorted(A, key=lambda a: (-a["k"], a["n"], -a["d"], a["w"], a["slug"]))[0]
        if A
        else None
    )


summary = {}
f = open(D / "comparisons.csv", "w")
T = csv.writer(f)
T.writerow(
    "candidate source slug type n k d w locality d_circ same_n_k in_cell no_worse_n no_worse_k no_worse_d no_worse_w blocks_code blocks_circuit strictly_beaten".split()
)
for c in S:
    n, k, d, w, l = [c[j] for j in ("n", "k", "d", "w", "level")]
    allrows = board + pending + [a for a in S if a != c]
    nm = c["slug"]

    def filt(A, level=l, metric="d"):
        return [
            a
            for a in A
            if a["type"] == "CSS"
            and a["w"] <= w
            and a["level"] <= level
            and a[metric] >= d
        ]

    def cap(A):
        return [a for a in A if a["n"] <= n]

    def ids(A):
        return [a["slug"] for a in A]

    before = board + pending
    v = cap(filt(before))
    va = cap(filt(before, 2))
    vs = cap(filt(allrows))
    blockers = [a for a in vs if a["k"] >= k]
    beat = []
    block_c = []
    for a in allrows:
        css = a["type"] == "CSS"
        cell = css and a["level"] <= l
        W = a["w"] <= w
        N = a["n"] <= n
        K = a["k"] >= k
        A = a["d"] >= d
        blocks = cell and W and N and K and A
        circ = cell and W and N and K and a["dc"] >= d
        win = (
            css
            and a["level"] >= l
            and a["w"] >= w
            and a["n"] >= n
            and a["k"] <= k
            and a["d"] <= d
            and not blocks
        )
        if win and a["source"] != "staged":
            beat.append(a)
        if circ:
            block_c.append(a)
        T.writerow(
            [nm]
            + [a[j] for j in ("source", "slug", "type", "n", "k", "d", "w")]
            + [["single", "bilayer", "unrestricted"][a["level"]], a["dc"] or ""]
            + [
                int(q)
                for q in (
                    a["n"] == n and a["k"] == k,
                    cell,
                    N,
                    K,
                    A,
                    W,
                    blocks,
                    circ,
                    win,
                )
            ]
        )
    shortest = sorted(
        [a for a in filt(before) if a["k"] >= k],
        key=lambda a: (a["n"], -a["k"], a["slug"]),
    )
    best = solo(v)
    pack = knapsack(vs, n)
    print(
        nm,
        "max",
        best and best["slug"],
        "glob",
        solo(va) and solo(va)["slug"],
        "pack",
        pack,
        "shortest",
        ids(shortest[:1]),
        "beat",
        len(beat),
        ids(beat[:6]),
        "same nk",
        [(a["slug"], a["type"], a["w"]) for a in before if a["n"] == n and a["k"] == k],
        flush=True,
    )
    summary[nm] = dict(
        main=solo(cap(filt(board))),
        open=cap(filt(pending)),
        local=best,
        global_peer=solo(va),
        shortest=shortest[:1],
        best_circuit=solo(cap(filt(before, l, "dc"))),
        local_pack=knapsack(v, n),
        global_pack=knapsack(va, n),
        siblings_pack=pack,
        beaten=ids(beat),
        blockers=ids(blockers),
        circuit_blockers=ids(block_c),
        matching_nk=ids([a for a in before if a["n"] == n and a["k"] == k]),
        score=str(Fraction(k * d * d, n)),
    )
    if blockers or block_c or pack[0] >= k:
        print("BLOCK", nm)
f.close()
(D / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
print(
    len(board),
    len(pending),
    Counter(a["type"] for a in board),
    Counter(a["type"] for a in pending),
)
