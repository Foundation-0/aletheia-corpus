"""Recompute CSS baselines across published entries, pending claims and the staged set."""

import csv
import json
import sys
from pathlib import Path

import stim
from board import row, save

hub = Path(__file__).resolve().parent
base = hub.parent
folder = hub / sys.argv[1] if len(sys.argv) > 1 else hub
pin = base / "upstream_qldpc_challenge"


def load(name):
    with (folder / name).open() as f:
        data = list(csv.DictReader(f))
    for a in data:
        for key in ("n", "k", "d", "w"):
            a[key] = int(a[key])
    return data


paths = sorted(
    (base / "pr_staging" / "codes").glob("*.json"),
    key=lambda x: tuple(map(int, x.stem.split("-")[:3])),
)
save([row(p, "new") for p in paths], folder / "staged.csv")
candidates = load("staged.csv")
published = load("board.csv")
pending = load("pending.csv")


def kind(a):
    return ["single", "bilayer", "unrestricted"].index(a["class"])


def head(xs):
    order = sorted(
        xs, key=lambda a: (-a["k"], a["n"], -a["d"], a["w"], kind(a), a["slug"])
    )
    return order[0] if order else None


def knapsack(xs, n):
    # Every published or claimed d counts, even without a certificate.
    best = [(0, [])]
    for cap in range(1, n + 1):
        choices = [best[-1]]
        for a in xs:
            if a["n"] <= cap:
                k, pack = best[cap - a["n"]]
                choices.append((k + a["k"], pack + [a["slug"]]))
        best.append(max(choices, key=lambda p: p[0]))
    return best[-1]


for a in published + pending + candidates:
    if a["n"] < 1 or a["k"] < 1:
        raise ValueError(a)


def detail(a):
    if not a:
        return None
    repo = base / "pr_staging" if a["source"] == "new" else pin
    if a["source"].startswith("pr-"):
        repo = folder / a["source"]
    cert = repo / "certs" / (a["slug"] + ".json")
    exact = cert.exists() and json.loads(cert.read_text()).get("d_exact", False)
    counts = []
    if a["cycles"]:
        for side in "xz":
            path = repo / "circuits" / a["slug"] / ("memory_" + side + ".stim")
            if not path.is_file():
                continue
            c = stim.Circuit.from_file(path).flattened()
            tick = 0
            slots = set()
            for inst in c:
                if inst.name == "TICK":
                    tick += 1
                elif inst.name == "CX":
                    slots.add(tick)
            counts.append(len(slots) / int(a["cycles"]))
    return dict(a, exact=exact, cx=counts)


results = []
for c in candidates:
    cap = c["n"]

    def eligible(a):
        return a["type"] == "CSS" and a["w"] <= c["w"] and a["d"] >= c["d"]

    constraints = [a for a in published if eligible(a)]
    old = [a for a in constraints if a["n"] <= cap]
    local = [a for a in old if kind(a) <= kind(c)]
    shorter = [a for a in constraints if a["k"] >= c["k"]]
    shorter.sort(key=lambda a: (a["n"], -a["k"], a["w"], a["slug"]))
    peers = [a for a in pending if eligible(a) and a["n"] <= cap]
    other = [a for a in candidates if a != c and eligible(a) and a["n"] <= cap]
    union = old + peers + other
    solo = head(union)
    packing = knapsack(union, cap)
    if max(solo["k"], packing[0]) >= c["k"]:
        raise ValueError((c, solo, packing))
    result = {
        "new": detail(c),
        "local": detail(head(local)),
        "old": detail(head(old)),
        "open": [detail(x) for x in peers],
        "fewest_n": detail(shorter[0]),
        "side_by_side_all": packing,
        "side_by_side_prior": knapsack(old + peers, cap),
        "side_by_side_local_prior": knapsack(local, cap),
        "best_with_siblings": detail(solo),
    }
    results.append(result)
    print(
        c["slug"],
        result["local"]["slug"],
        result["old"]["slug"],
        packing,
        result["new"]["cx"],
        "pending eligible:",
        len(peers),
    )
extras = "76-13-4 76-13-4-b 76-12-4 9-4-2 9-5-2 21-9-3 25-9-3 77-14-5 6-4-2".split()
limits = {}
for w, level in ((5, 2), (5, 0), (6, 0), (6, 1)):
    subset = [
        r for r in published if r["type"] == "CSS" and r["w"] <= w and kind(r) <= level
    ]
    limits[f"w{w} class{level}"] = {
        q: detail(max(subset, key=lambda a: float(a[q]))) for q in ["k", "kd2_per_n"]
    }
print([(k, [v[q]["slug"] for q in v]) for k, v in limits.items()])
output = {
    "results": results,
    "peers": {a["slug"]: detail(a) for a in published if a["slug"] in extras},
    "leaders": limits,
    "all": len(published),
    "css": sum(a["type"] == "CSS" for a in published),
    "pending": len(pending),
}
(folder / "comparison.json").write_text(json.dumps(output, indent=2) + "\n")
