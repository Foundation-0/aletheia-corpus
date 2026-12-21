"""Author A, section 4.5 counting script. Only counts and booleans are printed.
Usage: python3 -I -B ra_trans_count.py <corpus_root> <report_S19a_path>"""
import hashlib
import json
import os
import re
import sys
from fractions import Fraction

ROOT, REPORT = sys.argv[1], sys.argv[2]
CUT = "2026-11-22T19:22:59Z"
BIO = re.compile(rb"(?i)oncolog|tumou?r|carcinoma|chemotherap|biomedical|clinical trial|cancer")
NAMES = {"browser": "browser-subagent"}
for i in range(1, 6):
    NAMES["blind-verifier-%d" % i] = "blinded-verifier-%d" % i
AGENTS = ["coordinator", "verifier", "verifier-2", "session-cartographer", "peer-weaver", "fractals-probe",
          "spectral-prover", "continuum-bridge", "gravity-probe", "monitor", "bio-geometry", "browser"] + \
         ["blind-verifier-%d" % i for i in range(1, 6)]
CORE = ["coordinator", "verifier", "verifier-2", "session-cartographer", "peer-weaver", "fractals-probe",
        "spectral-prover", "continuum-bridge", "gravity-probe", "monitor", "bio-geometry"]


def report_rows():
    out = {}
    for l in open(REPORT, encoding="utf-8"):
        m = re.match(r"\| `([a-z0-9-]+)` \| `[a-z]+` \| `([\d,]+)` \| `([\d,]+)` \| `([\d,]+)` \| `([\d,]+)` \| `(\d+)` \| `([0-9a-f]{64})` \|", l)
        if m:
            out[m.group(1)] = {"steps": int(m.group(2).replace(",", "")), "planner": int(m.group(3).replace(",", "")),
                                "tcturn": int(m.group(4).replace(",", "")), "calls": int(m.group(5).replace(",", "")),
                                "posts": int(m.group(6)), "sha": m.group(7)}
    return out


def main():
    rep = report_rows()
    res = {"agents": {}, "skipped_bio": []}
    tot = {"steps": 0, "planner": 0, "tcturn": 0, "calls": 0, "serial": 0, "batched": 0}
    for d in AGENTS:
        name = NAMES.get(d, d)
        p = os.path.join(ROOT, "transcripts", d, "transcript.jsonl")
        raw = open(p, "rb").read()
        lines = raw.split(b"\n")
        if lines and lines[-1] == b"":
            lines = lines[:-1]
        hits = sum(1 for l in lines if BIO.search(l))
        if hits >= 50 or hits * 50 >= len(lines):
            res["skipped_bio"].append("%s/transcript.jsonl" % d)
            continue
        keep = []
        c = {"steps": 0, "planner": 0, "tcturn": 0, "calls": 0, "serial": 0, "batched": 0}
        for l in lines:
            o = json.loads(l.decode("utf-8"))
            if o["created_at"] > CUT:
                continue
            keep.append(l)
            c["steps"] += 1
            if o.get("type") == "PLANNER_RESPONSE":
                c["planner"] += 1
                tc = o.get("tool_calls") or []
                if tc:
                    c["tcturn"] += 1
                    c["calls"] += len(tc)
                    if len(tc) == 1:
                        c["serial"] += 1
                    else:
                        c["batched"] += 1
        d1 = hashlib.sha256(b"".join(l + b"\n" for l in keep)).hexdigest()
        d3 = hashlib.sha256(b"\n".join(keep)).hexdigest()
        fp = os.path.join(ROOT, "transcripts", d, "transcript_full.jsonl")
        rawf = open(fp, "rb").read()
        fl = rawf.split(b"\n")
        if fl and fl[-1] == b"":
            fl = fl[:-1]
        keepf = [l for l in fl if json.loads(l.decode("utf-8"))["created_at"] <= CUT]
        d2 = hashlib.sha256(b"".join(l + b"\n" for l in keepf)).hexdigest()
        r = rep.get(name)
        c["digest_match_D1"] = bool(r and r["sha"] == d1)
        c["digest_match_D2"] = bool(r and r["sha"] == d2)
        c["digest_match_D3"] = bool(r and r["sha"] == d3)
        c["report"] = {k: r[k] for k in ("steps", "planner", "tcturn", "calls")} if r else None
        c["equal_to_report"] = bool(r and all(c[k] == r[k] for k in ("steps", "planner", "tcturn", "calls")))
        c["calls_per_tcturn"] = "%d/%d" % (Fraction(c["calls"], c["tcturn"]).numerator, Fraction(c["calls"], c["tcturn"]).denominator) if c["tcturn"] else "n/a"
        c["batched_share"] = "%d/%d" % (c["batched"], c["tcturn"])
        c["serial_share"] = "%d/%d" % (c["serial"], c["tcturn"])
        res["agents"][name] = c
        for k in tot:
            tot[k] += c[k]
    res["total"] = tot
    res["report_total"] = {"steps": 44040, "planner": 11856, "tcturn": 10863, "calls": 23199, "serial": 4816, "batched": 6047}
    # A48 ranking among core agents
    core = {}
    for d in CORE:
        n = NAMES.get(d, d)
        if n in res["agents"] and res["agents"][n]["tcturn"]:
            a = res["agents"][n]
            core[n] = (Fraction(a["calls"], a["tcturn"]), Fraction(a["batched"], a["tcturn"]))
    if core:
        best = max(core, key=lambda k: core[k][0])
        worst = min(core, key=lambda k: core[k][0])
        res["A48"] = {"best_by_calls_per_turn": best, "worst_by_calls_per_turn": worst,
                      "best_by_batched_share": max(core, key=lambda k: core[k][1]),
                      "worst_by_batched_share": min(core, key=lambda k: core[k][1]),
                      "verifier_calls_per_turn": "%d/%d" % (core["verifier"][0].numerator, core["verifier"][0].denominator) if "verifier" in core else None,
                      "monitor_calls_per_turn": "%d/%d" % (core["monitor"][0].numerator, core["monitor"][0].denominator) if "monitor" in core else None,
                      "n_core_agents_counted": len(core)}
    sys.stdout.write(json.dumps(res, sort_keys=True, indent=1) + "\n")


main()
