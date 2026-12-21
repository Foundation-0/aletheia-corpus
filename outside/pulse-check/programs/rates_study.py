#!/usr/bin/env python3
"""Detection and false-survivor rates of heldout_program.py on synthetic packs of the plan's size
(210 discovery rows, 59 sealed rows, 800 and 191 posts), F1 on audit rows with a declared cut.

Usage: python3 -I -B rates_study.py <scenario> <reps> <draws>
  scenario: null (iid 0.65), plant (0.5 before row 120, 0.8 after), chain833 (two-state chain, lag-1 0.833, stationary 0.7),
            chain95 (lag-1 0.95, stationary 0.7)
The scripted reader takes the cut with the largest absolute difference of VERIFIED shares in the discovery rows
(at least 15 rows on each side) and declares the direction of that difference. Full program, 100 decoys, 200 candidates.
Writes tmp/rates_<scenario>.jsonl and prints one summary line. Standard library only.
"""
import importlib.util
import json
import os
import random
import sys

W = os.path.dirname(os.path.abspath(__file__))


def load(name):
    sp = importlib.util.spec_from_file_location(name, os.path.join(W, name + ".py"))
    m = importlib.util.module_from_spec(sp)
    sys.modules[name] = m
    sp.loader.exec_module(m)
    return m


synth = load("synth")
H = load("heldout_program")


def make_world(rng, scenario):
    state = {"y": 1 if rng.random() < 0.7 else 0}
    lam = {"chain833": 0.8333, "chain95": 0.95}.get(scenario)

    def vf(r, rg):
        if scenario == "null":
            p = 0.65
        elif scenario == "plant":
            p = 0.5 if r < 120 else 0.8
        else:
            q = 0.7 * (1 - lam)
            rr = 0.3 * (1 - lam)
            if state["y"] == 1:
                state["y"] = 0 if rg.random() < rr else 1
            else:
                state["y"] = 1 if rg.random() < q else 0
            return "VERIFIED" if state["y"] else "PARTIAL"
        return "VERIFIED" if rg.random() < p else "PARTIAL"
    return synth.build(rng, nd_rows=210, ns_rows=59, nd_posts=800, ns_posts=191,
                       gap_fn=lambda g, r: 1 + int(r.expovariate(1 / 150.0)), verdict_fn=vf)


def main():
    scenario, reps, draws = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    opts = {"draws": draws, "decoys": 100, "cand": 200, "strata_reading": "literal", "undefined_decoy": "fail"}
    out_path = os.path.join(W, "tmp", "rates_%s.jsonl" % scenario)
    seed0 = {"null": 10000, "plant": 20000, "chain833": 30000, "chain95": 40000}[scenario]
    n_surv = n_p = n_cap = n_dec = 0
    lines = []
    for rep in range(reps):
        rng = random.Random(seed0 + rep)
        w = make_world(rng, scenario)
        d = H.Part(w["disc"][0], w["disc"][1], "d")
        s = H.Part(w["seal"][0], w["seal"][1], "s")
        ctx = H.Ctx(d, s)
        ys = [1 if r["verdict"] == "VERIFIED" else 0 for r in d.rows]
        pre = [0]
        for v in ys:
            pre.append(pre[-1] + v)
        best = None
        nd = len(ys)
        for c in range(15, nd - 14):
            a = pre[c] / c
            b = (pre[nd] - pre[c]) / (nd - c)
            if best is None or abs(b - a) > abs(best[1]):
                best = (c, b - a)
        c, dv = best
        cut = synth.fmt_min(d.rows[c]["t"])
        pat = {"id": "P01", "family": "F1", "unit": "audit row", "outcome": "VERIFIED", "cut": cut,
               "direction": "plus" if dv >= 0 else "minus"}
        spec = H.validate_pattern(pat)
        r = H.run_pattern(spec, ctx, "H1", opts)
        rec = {"rep": rep, "status": r["status"], "p_ok": r.get("all_four_p_at_most_1_over_80"),
               "decoy_pass": (r.get("decoy_primary") or {}).get("pass"), "lag1": r.get("lag1_discovery"),
               "sign_ok": r.get("sign_matches_in_both_nets"), "survivor": r.get("survivor", False)}
        lines.append(json.dumps(rec))
        n_surv += 1 if rec["survivor"] else 0
        n_p += 1 if rec["p_ok"] else 0
        n_cap += 1 if r["status"] == "CAPACITY_FAIL" else 0
        n_dec += 1 if rec["decoy_pass"] else 0
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")
    print("scenario %s reps %d draws %d: survivors %d (%.3f), all four p ok %d (%.3f), decoy pass %d, capacity fail %d" % (
        scenario, reps, draws, n_surv, n_surv / reps, n_p, n_p / reps, n_dec, n_cap))


if __name__ == "__main__":
    main()
