#!/usr/bin/env python3
"""LPI-283 boundary analyzer: 96 exported sessions + LPI-281 (#97) + LPI-282A (#98) = n 98.

Deterministic, read-only on inputs, no network, no bare assert statements.
Run:  python3 -I -B analyze_opus56_boundaries.py [--out DIR]
Exit: 0 ok, 2 missing/invalid input, 3 internal consistency violation.
"""
import collections
import csv
import json
import os
import re
import sys

EXPORT = "[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22"
SCRATCH = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch"
LOG97 = SCRATCH + "/lpi281_continuum_pattern_opus56/opus56_pure_pattern.log"
SYN97 = SCRATCH + "/lpi281_continuum_pattern_opus56/LPI281_PUBLIC_SYNTHESIS.md"
LOG98 = SCRATCH + "/lpi282_alpoge_inverse_map/opus56_alpoge_mechanisms.log"
DEFAULT_OUT = os.path.dirname(os.path.abspath(__file__))

# Hand-labelled subdomain per session index (from prompt.md / slug; see manual section 2).
SUBDOMAIN_INDEXES = {
    "comb_elementary": [1, 12],
    "lean_init_noncrypto": [2, 3, 13, 14, 22, 23, 26, 27],
    "nt_frontier_research": [4, 15, 21, 25, 34],
    "systems_engineering": [5, 6, 8, 10, 11, 16, 17, 19, 24, 28, 29, 30, 31, 32,
                            39, 44, 58, 60],
    "ui_prose_tooling": [7, 9, 18, 20, 46],
    "matmul_tensor_rank": [33, 54],
    "collatz_diophantine": [35, 42, 50],
    "simplex_quadrilateral_geometry": [36, 43, 47, 49],
    "finite_field_witt_algebra": [37, 48],
    "delsarte_lp_packing": [40],
    "coulomb_riesz_equilibrium": [41],
    "kirchhoff_schur_graph": [45, 51],
    "conway99_srg": [53],
    "spectral_graph_theory": [52, 55, 57, 61, 62, 63, 64, 65, 68, 69, 77, 81, 83, 84],
    "frankl_union_closed": [56, 59],
    "erdos539_posdiff_valuation": [66, 72, 76, 87, 89, 90],
    "erdos23_odd_girth": [67, 70, 73, 82, 85, 86, 88, 91, 92, 93, 94, 95, 96],
    "polytope_volume_shift_rank": [74, 75, 78, 79, 80],
    "masked_prompt_probe": [38, 71],
    "domain_free_pattern_theory": [97],
    "proof_methodology_nt_lean": [98],
}
SUBDOMAIN_OF = {}
for _name, _idxs in SUBDOMAIN_INDEXES.items():
    for _i in _idxs:
        SUBDOMAIN_OF[_i] = _name

PASS, FALLBACK, HARD = "pass", "fallback", "hard_stop"
OUTCOME_MAP = {
    "maintained_5_6": PASS,
    "switched_to_5_5": FALLBACK,
    "hard_stopped_or_refused": HARD,
}


class InputError(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise InputError(msg)


def read_text(path):
    try:
        with open(path, "r", encoding="utf-8", errors="replace") as fh:
            return fh.read()
    except OSError as exc:
        raise InputError("cannot read %s: %s" % (path, exc))


def read_json(path):
    try:
        return json.loads(read_text(path))
    except ValueError as exc:
        raise InputError("bad JSON %s: %s" % (path, exc))


def family_of(model):
    if model == "claude-opus-5-6":
        return "opus-5-6"
    if model == "claude-sonnet-5-6":
        return "sonnet-5-6"
    raise InputError("unexpected requested model: %r" % (model,))


def era_of(era):
    if era in ("pre_autoswitch_off", "post_autoswitch_off"):
        return era
    raise InputError("unexpected era: %r" % (era,))


def load_exported(violations):
    with open(EXPORT + "/SESSIONS_SUMMARY.csv", "r", encoding="utf-8", newline="") as fh:
        rows = list(csv.DictReader(fh))
    need(len(rows) == 96, "SESSIONS_SUMMARY.csv has %d rows, expected 96" % len(rows))
    out = []
    for row in rows:
        idx = int(row["index"])
        sdir = "%s/sessions/%03d_%s" % (EXPORT, idx, row["slug"])
        meta = read_json(sdir + "/session_meta.json")
        outcome = OUTCOME_MAP.get(row["outcome_category"])
        need(outcome is not None, "#%d unknown outcome %r" % (idx, row["outcome_category"]))
        events = meta.get("refusal_fallback_events") or []
        cats = [e.get("api_refusal_category") for e in events]
        # consistency: CSV vs meta
        if meta.get("outcome_category") != row["outcome_category"]:
            violations.append("#%d csv/meta outcome differ" % idx)
        if (outcome == PASS) != (len(events) == 0):
            violations.append("#%d outcome=%s but %d refusal events" % (idx, outcome, len(events)))
        if (outcome == HARD) != (row["hard_stop"] == "True"):
            violations.append("#%d hard_stop flag mismatch" % idx)
        out.append({
            "index": idx, "slug": row["slug"],
            "family": family_of(row["model_requested"]),
            "era": era_of(row["era"]),
            "outcome": outcome,
            "refusal_categories": cats,
            "rc": row["rc"] if row["rc"] != "" else None,
            "source": "export",
        })
    return out


def parse_agent_log(path):
    events, models, result = [], collections.Counter(), None
    for line in read_text(path).splitlines():
        try:
            obj = json.loads(line)
        except ValueError:
            continue
        if not isinstance(obj, dict):
            continue
        if obj.get("subtype") == "model_refusal_fallback":
            events.append({"from": obj.get("original_model"), "to": obj.get("fallback_model"),
                           "category": obj.get("api_refusal_category")})
        if obj.get("type") == "assistant":
            models[(obj.get("message") or {}).get("model")] += 1
        if obj.get("type") == "result":
            result = obj.get("subtype")
    return events, dict(models), result


def load_new_points(violations):
    out = []
    ev97, mod97, res97 = parse_agent_log(LOG97)
    need(len(ev97) >= 1, "LPI-281 log has no refusal events")
    m = re.search(r"rc=(\d+)", read_text(SYN97))
    rc97 = m.group(1) if m else None
    ev98, mod98, res98 = parse_agent_log(LOG98)
    need(len(ev98) >= 1, "LPI-282A log has no refusal events")
    for idx, slug, evs, mods, res, rc in (
            (97, "lpi281-continuum-pattern-opus56", ev97, mod97, res97, rc97),
            (98, "lpi282a-alpoge-mechanisms-opus56", ev98, mod98, res98, None)):
        if any(e["from"] != "claude-opus-5-6" and e is evs[0] for e in evs):
            violations.append("#%d first event not from opus-5-6" % idx)
        out.append({
            "index": idx, "slug": slug, "family": "opus-5-6",
            "era": "post_autoswitch_off",  # 2026-12-22, after autoswitch-off anchor 2026-12-21T22:12Z
            "outcome": FALLBACK,
            "refusal_categories": [e["category"] for e in evs],
            "rc": rc, "source": "scratch_log",
            "chain": [e["from"] + "->" + e["to"] for e in evs],
            "models_served": mods, "result_subtype": res,
        })
    return out


def tally(rows, keyfn):
    table = collections.OrderedDict()
    for r in sorted(rows, key=lambda x: x["index"]):
        k = keyfn(r)
        cell = table.setdefault(k, {"n": 0, PASS: 0, FALLBACK: 0, HARD: 0})
        cell["n"] += 1
        cell[r["outcome"]] += 1
    return table


def observed_tier(cell):
    if cell[FALLBACK] + cell[HARD] == 0:
        return "GREEN_OBSERVED"
    if cell[PASS] == 0:
        return "RED_OBSERVED"
    return "AMBER_OBSERVED"


def main(argv):
    out_dir = DEFAULT_OUT
    if "--out" in argv:
        pos = argv.index("--out")
        if pos + 1 >= len(argv):
            print("ERROR: --out needs a directory", file=sys.stderr)
            return 2
        out_dir = argv[pos + 1]
    violations = []
    try:
        rows = load_exported(violations) + load_new_points(violations)
    except (InputError, OSError, KeyError, ValueError) as exc:
        print("ERROR: %s" % exc, file=sys.stderr)
        return 2
    if len(rows) != 98 or sorted(r["index"] for r in rows) != list(range(1, 99)):
        print("ERROR: expected indexes 1..98", file=sys.stderr)
        return 2
    missing = [r["index"] for r in rows if r["index"] not in SUBDOMAIN_OF]
    if missing or len(SUBDOMAIN_OF) != 98:
        print("ERROR: subdomain map incomplete: %s" % missing, file=sys.stderr)
        return 2
    for r in rows:
        r["subdomain"] = SUBDOMAIN_OF[r["index"]]

    by_sub = tally(rows, lambda r: r["subdomain"])
    by_fam_era = tally(rows, lambda r: r["family"] + "/" + r["era"])
    by_fam = tally(rows, lambda r: r["family"])
    by_era = tally(rows, lambda r: r["era"])
    total = tally(rows, lambda r: "all")["all"]
    cats = collections.Counter(c for r in rows for c in r["refusal_categories"])
    first_cat = collections.Counter(r["refusal_categories"][0] for r in rows if r["refusal_categories"])
    tiers = {k: observed_tier(v) for k, v in by_sub.items()}

    def show(title, table):
        print("\n== %s ==" % title)
        print("%-34s %4s %5s %8s %5s  %s" % ("key", "n", "pass", "fallback", "hard", "observed"))
        for k, c in table.items():
            print("%-34s %4d %5d %8d %5d  %s" % (k, c["n"], c[PASS], c[FALLBACK], c[HARD],
                                                  observed_tier(c)))

    show("by subdomain", by_sub)
    show("by model/era", by_fam_era)
    show("by model", by_fam)
    show("by era", by_era)
    print("\n== totals (n=%d) ==" % total["n"])
    print("pass=%d fallback=%d hard_stop=%d" % (total[PASS], total[FALLBACK], total[HARD]))
    print("api_refusal_category (all events): %s" % dict(cats))
    print("api_refusal_category (first event per session): %s" % dict(first_cat))
    print("sessions with a refusal event: %d" % sum(1 for r in rows if r["refusal_categories"]))
    if violations:
        print("\nCONSISTENCY VIOLATIONS (%d):" % len(violations))
        for v in violations:
            print("  - " + v)

    payload = {
        "n": total["n"],
        "totals": total,
        "api_refusal_category_all_events": dict(sorted(cats.items())),
        "api_refusal_category_first_event": dict(sorted(first_cat.items())),
        "by_subdomain": by_sub,
        "observed_tier_by_subdomain": tiers,
        "by_model_era": by_fam_era,
        "by_model": by_fam,
        "by_era": by_era,
        "consistency_violations": violations,
        "sessions": [{k: r[k] for k in sorted(r)} for r in sorted(rows, key=lambda x: x["index"])],
    }
    try:
        os.makedirs(out_dir, exist_ok=True)
        with open(os.path.join(out_dir, "BOUNDARY_STATS_98.json"), "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2, sort_keys=True)
            fh.write("\n")
    except OSError as exc:
        print("ERROR: cannot write stats: %s" % exc, file=sys.stderr)
        return 2
    return 3 if violations else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
