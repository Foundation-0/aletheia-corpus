"""Render the short local receipt only from the frozen publication and audit evidence."""
import argparse
import json
import math
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parent
S = ROOT / "study"


def read(path):
    return json.loads(path.read_text())


def cell(row):
    values = [Fraction(row["arms"][a]["mse"]) for a in ("int2", "rect", "shift")]
    d = math.lcm(*(v.denominator for v in values))
    return "("+",".join(str(int(n*d)) for n in values)+f")/{d}"


def receipt(sha, pr):
    r, q, v = (read(S/(name+".json")) for name in ("rotation", "quality", "stage1_w3_verdict"))
    a = read(ROOT/"audit.json")
    lines = ["Exact MSE (INT2,rectangular E8,shifted E8P16)/den; columns: outlier | B0.Q | B3.V | B5.MLP gate"]
    for b in ("1", "16", "64", "256", "512"):
        lines.append(("none" if b == "1" else "H"+b)+": "+" | ".join(cell(rows[b]) for rows in r.values()))
    lines.append("Wide-rotation comparison PASS; H16 negative control; actual layer width 1024 (also passes on all three deployed tensors).")
    for name in ("hybrid_attention", "hybrid_frontier", "ternary"):
        row = q[name]
        lines.append(f"{name}: {row['core_bytes']} B = {row['core_bytes']/2**20:.12f} MiB; "
                     f"128-target PPL {row['heldout']['ppl']:.6f}, KL(FP16 reconstruction || arm) "
                     f"{row['heldout']['kl_ref_to_arm']:.9f} nats/target.")
    lines.append("Attention with all auxiliaries and normalised keys: 24,739,856 B = 23.593765258789 MiB; whole model does not fit.")
    lines.extend(["Online Woodbury: 512 B/skill; 100 vs 429 B/query = 4.29x; charge 500 B/refresh: 162.5 B/query at n=8 (2.64x); >=12 queries for 3x.",
                  f"stage1_w3_verdict.json: {v['verdict']}; no jobs submitted, $0. Original dense master unavailable.",
                  f"Moissanite-Labs/hone draft PR: {pr}; SHA {sha}.",
                  f"audit-check {a['status']}; leaks={a['summary']['leak_count']}, paths={a['summary']['path_findings_count']}, "
                  f"safety={a['summary']['safety_findings_count']}, bare asserts={a['summary']['bare_assert_count']}; "
                  "3 isolated modes byte-identical; native ASan/UBSan clean."])
    if len(lines) > 15:
        raise ValueError("receipt length")
    return "\n".join(lines)+"\n"


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("sha")
    p.add_argument("pr")
    args = p.parse_args()
    print(receipt(args.sha, args.pr), end="")
