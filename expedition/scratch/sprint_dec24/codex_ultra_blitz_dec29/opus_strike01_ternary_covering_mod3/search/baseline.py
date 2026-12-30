"""Best located published/claimed lower bounds for mixed K(t,b,R), R<=3.

Sources (all snapshotted under prior_art/):
  keri   : Keri mixed_tables.pdf (Nov 2011), pdftotext transcription
  shao   : Shao-Xu-Rao-Shi-Zhu Zenodo 10.5281/zenodo.25434359 updated.csv
           (coordinate order (b,t;R) in the file; converted here)
  math0  : Foundation-0/math0 PR #402 data/mixed.tsv (merged 2026-12-29)
  parsons: Noah-Parsons/covering-codes README claims (float MIP, R=1)
Writes results/baseline.csv
"""
import csv, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
from keri_parse import parse_mixed
from classical import sphere, vlvw

PARSONS = {(2, 5, 1): 34, (2, 6, 1): 59, (1, 7, 1): 45, (1, 8, 1): 77}


def load():
    keri = parse_mixed(os.path.join(ROOT, "prior_art/keri/mixed.txt"))
    shao = {}
    with open(os.path.join(ROOT, "prior_art/web/zenodo_25434359_extracted/updated.csv")) as f:
        for r in csv.DictReader(f):
            b, t, R = int(r["b"]), int(r["t"]), int(r["R"])
            shao[(t, b, R)] = (int(r["retained_lower"]), int(r["reference_upper"]), r["method"])
    math0 = {}
    with open(os.path.join(ROOT, "prior_art/web/github_math0_pr402_data_mixed.tsv")) as f:
        for r in csv.DictReader(f, delimiter="\t"):
            t, b, R = int(r["t"]), int(r["b"]), int(r["R"])
            math0[(t, b, R)] = (int(r["lower"]), int(r["classical"]))
    out = {}
    for (t, b, R), e in keri.items():
        if R > 3 or t < 1 or b < 1:
            continue
        if e["kind"] != "range":
            continue  # closed cells: nothing to improve
        lo, hi = e["lo"], e["hi"]
        cands = [("keri:" + str(e["lower_key"]), lo)]
        if (t, b, R) in shao:
            cands.append(("shao:" + shao[(t, b, R)][2], shao[(t, b, R)][0]))
        if (t, b, R) in math0:
            cands.append(("math0", math0[(t, b, R)][0]))
        if (t, b, R) in PARSONS:
            cands.append(("parsons(float)", PARSONS[(t, b, R)]))
        best = max(v for _, v in cands)
        src = "+".join(s for s, v in cands if v == best)
        out[(t, b, R)] = dict(t=t, b=b, R=R, keri_lo=lo, keri_hi=hi, keri_key=e["lower_key"],
                              shao=shao.get((t, b, R), (None,))[0],
                              math0=math0.get((t, b, R), (None,))[0],
                              parsons=PARSONS.get((t, b, R)),
                              best=best, best_src=src,
                              sphere=sphere(t, b, R), vlvw=vlvw(t, b, R))
    return out


if __name__ == "__main__":
    out = load()
    keys = ["t", "b", "R", "keri_lo", "keri_hi", "keri_key", "shao", "math0", "parsons",
            "best", "best_src", "sphere", "vlvw"]
    os.makedirs(os.path.join(ROOT, "results"), exist_ok=True)
    with open(os.path.join(ROOT, "results/baseline.csv"), "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(keys)
        for k in sorted(out, key=lambda k: (k[2], k[0] + k[1], k[0])):
            w.writerow(["" if out[k][c] is None else out[k][c] for c in keys])
    print(len(out), "open mixed cells with R<=3")
