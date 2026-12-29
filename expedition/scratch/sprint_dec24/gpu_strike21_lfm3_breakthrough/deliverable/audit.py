"""Replay frozen decisions, per-window metrics, exact mirrors and control checks."""

import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import torch
from common import HERE, RES, KEYS, fingerprint, path, read, save, slots, sha, check
from choose import ARMS, ELIGIBLE, FITTED, recipes, reflect, choose
from checks import compare, quality
from freeze import verify, STAGES


def stage(name):
    r = read(RES / (name + ".json"))
    check(r["cleanup_bytes"] == 0 and r["stage"] == name, name)
    check(r["protocol_sha256"] == sha(HERE / "PROTOCOL.md"), "protocol changed")
    return dict(
        cleanup_bytes=r["cleanup_bytes"], seconds=r["seconds"], peak_mib=r["peak_mib"]
    )


def summary(a, base, v1, teacher, m2):
    out = {}
    for k in KEYS:
        rec = a[k]
        rows = rec["windows"]
        n, w = (32, 512) if k == "long" else (8, 256)
        check(
            len(rows) == n
            and rec["targets"] == n * w
            and all(r["targets"] == w for r in rows),
            k,
        )
        for f in ("kl", "nll", "top1_pct"):
            check(
                math.isclose(rec[f], math.fsum(r[f] for r in rows) / n, rel_tol=1e-12),
                k,
            )
        check(rec["ppl"] == math.exp(rec["nll"]), "ppl")
        row = {f: rec[f] for f in ("kl", "nll", "top1_pct", "ppl")}
        if k in ("arc", "math"):
            check(
                len(rec["greedy"]) == 8
                and all(len(seq) == 16 for seq in rec["greedy"]),
                k,
            )
            count = sum(x == y for x, y in zip(rec["greedy"], teacher[k], strict=True))
            check(count == rec["exact16"], "exact")
            row["exact16"] = count
        for label, control in (("A", base), ("v1", v1), ("M2", m2)):
            wins = compare(rec, control[k])
            row["window_wins_" + label] = wins
            row["wins_" + label] = sum(wins)
            row["win_rate_" + label] = sum(wins) / n
        out[k] = dict(
            **row,
            reduction_pct=100 * (1 - rec["kl"] / base[k]["kl"]),
            gain_pp=100 * (v1[k]["kl"] - rec["kl"]) / base[k]["kl"],
        )
    for label in ("A", "v1", "M2"):
        out["wins_" + label] = sum(out[k]["wins_" + label] for k in KEYS)
    return out


def audit():
    digest = verify()
    cleanup = {k: stage(k) for k in (*STAGES, "evaluation")}
    sel = read(RES / "selection.json")["result"]
    ev = read(RES / "evaluation.json")["result"]
    check(
        tuple(ev["files"]) == tuple(sel["arms"]) == ARMS and ev["freeze"] == digest,
        "freeze",
    )
    check(ev["packed"] == 153 and ev["identical"] == len(ARMS), "packing")
    check(
        tuple(sel["candidates"]) == ELIGIBLE
        and all(sel[k] == v for k, v in choose(sel["metrics"]).items()),
        "rank",
    )
    for k, r in recipes().items():
        check(r == sel["hyper"][k], k)
    raw = {}
    for k in ARMS:
        p = RES / (k + ".json")
        fingerprint(p, ev["files"][k])
        fingerprint(path(k), sel["arms"][k]["sha256"])
        raw[k] = read(p)
    base = slots("A")
    for k in FITTED:
        null = reflect(base, slots(k))
        check(all(torch.equal(null[n], v) for n, v in slots("N_" + k).items()), k)
    arms = {
        k: summary(v, raw["A"], raw["v1"], ev["teacher"], raw["M2"])
        for k, v in raw.items()
    }
    check(
        arms["BEST"] == arms[sel["best"]]
        and arms["N_BEST"] == arms["N_" + sel["best"]],
        "alias",
    )
    expected = read(HERE / "reference.json")
    errors = {
        a: {k: abs(arms[a][k]["kl"] - row[k]) for k in KEYS}
        for a, row in expected.items()
    }
    check(
        set(errors) == {"A", "v1", "M2"}
        and max(max(x.values()) for x in errors.values()) < 1e-9,
        "control KL",
    )
    ratios = {}
    for a in FITTED:
        ratios[a] = {}
        for k in KEYS:
            b = arms["A"][k]["kl"]
            ratios[a][k] = (arms["N_" + a][k]["kl"] - b) / abs(arms[a][k]["kl"] - b)
    # Independently replay the predeclared primary test and the readout exception.
    gates = {}
    for name in ("BEST", "M2+R"):
        best = arms[name]
        null = arms["N_" + name]
        long = null["long"]["wins_A"]
        short = null["wins_A"] - long
        gains = {k: best[k]["gain_pp"] for k in KEYS}
        base_pass = quality(gains, best["wins_A"], best["wins_v1"], short, long)

        def drop(key, arm):
            return arms["A"][key]["kl"] - arms[arm][key]["kl"]

        def pooled(arm):
            return sum(raw["A"][k]["targets"] * drop(k, arm) for k in KEYS)

        retention = {k: drop(k, name) / drop(k, "M2") for k in KEYS}
        total = pooled(name) / pooled("M2")
        cured = sum(best[k]["ppl"] <= arms["v1"][k]["ppl"] for k in KEYS)
        ppl = sum(best[k]["ppl"] < arms["M2"][k]["ppl"] for k in KEYS)
        kl = sum(best[k]["kl"] < arms["M2"][k]["kl"] for k in KEYS)
        primary = (
            name == "BEST"
            and sel["candidates"][sel["best"]] < sel["candidates"]["M2"]
            and kl == 4
            and all(best[k]["ppl"] <= arms["M2"][k]["ppl"] for k in KEYS)
        )
        readout = (
            name == "M2+R"
            and sel["readout_selected"]
            and ppl == 4
            and cured >= 3
            and min(retention.values()) >= 0.99
            and total >= 0.993
        )
        gates[name] = dict(
            base_pass=base_pass,
            primary=primary,
            readout=readout,
            quality_pass=base_pass and (primary or readout),
            retention=retention,
            pooled=total,
            cured=cured,
            ppl_wins_M2=ppl,
            kl_wins_M2=kl,
            null_short=short,
            null_long=long,
            gains_pp=gains,
        )
    winner = next((k for k, v in gates.items() if v["quality_pass"]), None)
    result = dict(
        arms=arms,
        best=sel["best"],
        winner=winner,
        freeze=digest,
        control_abs_error=errors,
        reflection=ratios,
        eta_naive={
            a: {k: 2 * (x - 1) / (x + 1) for k, x in vals.items()}
            for a, vals in ratios.items()
        },
        deltas={
            a: {k: arms[a][k]["kl"] - arms["M2"][k]["kl"] for k in KEYS}
            | {
                "selection": sel["metrics"][a]["kl"] - sel["metrics"]["M2"]["kl"],
                "hyper": sel["hyper"][a]["kl"] - sel["hyper"]["M2"]["kl"],
            }
            for a in sel["metrics"]
        },
        gates=gates,
        quality_pass=winner is not None,
        cleanup=cleanup,
    )
    save(RES / "audit.json", result)
    print(winner, gates)
    return result


if __name__ == "__main__":
    torch.set_num_threads(2)
    audit()
