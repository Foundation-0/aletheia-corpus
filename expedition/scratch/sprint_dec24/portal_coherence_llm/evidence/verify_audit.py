"""Exact receipt arithmetic, source-only theorem registry checks and operator counterexamples."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from math import comb
from pathlib import Path
import re

import yaml

BASE = Path(__file__).resolve().parent
REPO = BASE.parent / "repo"


def require(test, message):
    if not test:
        raise AssertionError(message)


def mcnemar(wins, losses):
    n = wins + losses
    return min(Q(1), Q(2 * sum(comb(n, i) for i in range(min(wins, losses) + 1)), 2**n))


def verify_receipt():
    fair = json.loads((REPO / "results/fair_fp16_quest_vs_ir_apple_silicon.json").read_text())
    pooled = Counter()
    total = 0
    for model, row in fair["models"].items():
        for arm, stats in row["arms"].items():
            pooled[arm] += stats["exact_hits"]
        total += row["n_trials"]
        for comparison, stats in row["paired_mcnemar"].items():
            p = mcnemar(stats["a_only"], stats["b_only"])
            require(abs(Q(str(stats["p_exact"])) - p) <= Q(1, 2_000_000), comparison)
            print(f'{model} {comparison} ({stats["a_only"]},{stats["b_only"]}) p={p}')
    require(total == 32 and pooled["ir_centroid_4bit"] == 27 and pooled["quest_fp16_per_head"] == 25,
            "pooled fair-Quest recall")
    print(f"pooled marginal hits {pooled['ir_centroid_4bit']}/{total} vs {pooled['quest_fp16_per_head']}/{total}")
    # Conditional illustrative pooling of the published within-model discordances.
    require(mcnemar(5, 3) == Q(93, 128), "pooled conditional binomial")
    print("illustrative pooled discordances (5,3) p=93/128 under independent exchangeable pairs")
    print(f"canonical simple nulls: 10:0 p={mcnemar(10,0)}; 12:0 p={mcnemar(12,0)}; 47:0 p={mcnemar(47,0)}")


def verify_paired_results_and_figures():
    paired_count = 0
    for receipt in sorted((REPO / "results").glob("*.json")):
        rows = [json.loads(receipt.read_text())]
        count = 0
        while rows:
            row = rows.pop()
            if isinstance(row, list):
                rows.extend(row)
            if not isinstance(row, dict):
                continue
            rows.extend(row.values())
            if {"a_only", "b_only"} <= row.keys() and ("p_exact" in row or "p_value" in row):
                p = mcnemar(row["a_only"], row["b_only"])
                seen = Q(str(row.get("p_exact", row.get("p_value"))))
                require(abs(seen - p) <= Q(1, 2_000_000), receipt.name)
                count += 1
        if count:
            print(f"{receipt.name}: {count} paired tests recomputed")
            paired_count += count
    require(paired_count == 57, "paired record roster")
    data = json.loads((REPO / "papers/knife_edge/figures/fig1_data.json").read_text())
    for name, expected in (("g1", Q(17, 24)), ("g3", Q(47, 80)), ("g4", Q(37, 60))):
        row = data[name]
        scores = [-x for x in row["margin"]] if name == "g1" else row["score_maxKL"]
        pairs = list(zip(scores, row["flip_label"], strict=True))
        positives = [score for score, label in pairs if label]
        negatives = [score for score, label in pairs if not label]
        wins_twice = sum(2 * (p > n) + (p == n) for p in positives for n in negatives)
        auc = Q(wins_twice, 2 * len(positives) * len(negatives))
        require(auc == expected and abs(float(auc) - row["auc"]) < 1e-12, name)
        print(f"Knife-Edge {name} figure AUC {auc} ({len(positives)} positive, {len(negatives)} negative)")

def verify_registry():
    path = BASE / "depth2/foundation"
    registry = yaml.safe_load((path / "registry.yaml").read_text())
    claim_map = yaml.safe_load((REPO / "CLAIM_THEOREM_MAP.yaml").read_text())
    nodes = {n["decl"]: n for n in registry["nodes"]}
    blessed = {"propext", "Classical.choice", "Quot.sound"}
    checked = Counter()
    errors = []
    for mechanism in claim_map["mechanisms"]:
        for thm in mechanism["formal_backing"]["theorems"]:
            name = thm["decl"]
            node = nodes.get(name)
            local = path / Path(thm["file"]).name
            source = local.read_text()
            source = re.sub(r"/-.*?-/", "", source, flags=re.S)
            source = re.sub(r"--[^\n]*", "", source)
            short_name = name.rsplit(".", 1)[-1]
            issues = []
            if not re.search(r"\b(?:theorem|def)\s+" + re.escape(short_name) + r"\b", source):
                issues.append("declaration")
            if re.search(r"\bsorry\b", source):
                issues.append("source sorry")
            if (node is None or node["kind"] != thm["kind"] or node["sorry"] is not False
                    or not set(node.get("axiom_basis", [])).issubset(blessed)):
                issues.append("registry")
            if issues:
                errors.append((name, issues))
            else:
                checked[thm["kind"]] += 1
    print(f"Foundation registry nodes {len(nodes)}; kinds {dict(Counter(n['kind'] for n in nodes.values()))}")
    print(f"claim map mechanisms {len(claim_map['mechanisms'])}; declaration references {dict(checked)}; discrepancies {errors}")
    require(not errors, "claim map versus pinned Foundation")


def verify_quotient():
    a = [Q(-1), Q(-1), Q(1), Q(1)]
    b = [Q(-7, 5), Q(-1, 5), Q(1, 5), Q(7, 5)]
    moments = lambda rows: (len(rows), sum(rows), sum(k * k for k in rows))
    require(moments(a) == moments(b) == (4, 0, 4), "moment collision")
    za, zb = (sum(Q(2) ** int(5 * k) for k in rows) for rows in (a, b))
    require((za, zb) == (Q(1025, 16), Q(16705, 128)), "different inverse normalizers")
    out_a, out_b = 1 / (1 + za), 1 / (1 + zb)
    require(out_a != out_b, "unit hot value distinguishes archives")
    print(f"moment collision m,Σk,Σk²=(4,0,4); Z={za} vs {zb}; output={out_a} vs {out_b}")

    q = (Q(3), Q(-2))
    lower, upper = (Q(-2), Q(-1)), (Q(4), Q(5))
    corners = product(*zip(lower, upper))
    exact = max(sum(a * b for a, b in zip(q, k)) for k in corners)
    support = sum(max(s, 0) * hi + min(s, 0) * lo for s, lo, hi in zip(q, lower, upper))
    require(exact == support == 14, "support is exact on the box")
    print(f"box support h_box(3,-2)={support}; only an upper bound for discrete rows in that box")

    # Initial u, retained denominator Z and dropped denominator U.
    kept, omitted = [Q(1), Q(2)], [Q(16), Q(4)]
    vk, vo = [Q(1), Q(1)], [Q(-1), Q(-1)]
    zk, zo = sum(kept), sum(omitted)
    keep_out = sum(v*w for v,w in zip(vk,kept)) / zk
    full_out = (sum(v*w for v,w in zip(vk,kept)) + sum(v*w for v,w in zip(vo,omitted))) / (zk+zo)
    require(abs(full_out - keep_out) == 2 * zo / (zk+zo), "sharp omitted-value bound")
    print(f"omitted-mass example attains 2Vδ={2 * zo / (zk+zo)}")


def verify_affine_scan():
    # Exact scalar instance of the GatedDeltaNet update with fixed token operands.
    triples = [(Q(1, 2), Q(3, 4), Q(1)), (Q(3, 4), Q(1, 2), Q(2)),
               (Q(1, 3), Q(1, 4), Q(-1))]
    maps = [(decay * (1 - beta), beta * value) for decay, beta, value in triples]

    def compose(later, earlier):
        a2, b2 = later
        a1, b1 = earlier
        return a2 * a1, a2 * b1 + b2

    sequential = Q(4)
    for decay, beta, value in triples:
        state = decay * sequential
        sequential = state + beta * (value - state)
    a, b, c = maps
    left = compose(c, compose(b, a))
    right = compose(compose(c, b), a)
    require(left == right, "affine scan association")
    require(left[0] * 4 + left[1] == sequential, "GatedDeltaNet closed form")
    require(compose(b, a) != compose(a, b), "ordered scan versus commutative addition")
    print(f"ordered affine prefix {left} produces state {sequential}")


verify_receipt()
verify_paired_results_and_figures()
verify_registry()
verify_quotient()
verify_affine_scan()
print("PASS")
