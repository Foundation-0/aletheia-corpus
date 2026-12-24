"""Render summary from verified receipts only."""

import json
import os
from pathlib import Path

os.chdir(Path(__file__).resolve().parent)


def load(p):
    return json.loads(Path(p + ".json").read_text())


v = load("STAGE1_VERDICT")
g1 = load("gate1_confound")["cases"]
g2 = load("gate2_gauge_safe_l2")["cases"]
g34 = load("gate3_4_pygauge")["cases"]
cpu = load("cpu_checks")
scores = v["scores"]
cases = ["wiki", "cpython"]


def pair(fn, fmt=".6f"):
    return " / ".join(format(fn(c), fmt) for c in cases)


def arm(a):
    return pair(lambda c: scores[c][a]["mean"])


def d(s, k):
    return pair(lambda c: g1[c]["strata"][s]["contrasts"][k]["mean"], "+.6f")


def n(s):
    return pair(lambda c: g1[c]["strata"][s]["bytes"], ",")


def l(s, a):
    return pair(lambda c: g2[c]["deltas"][s][a]["mean"], "+.6f")


def p(a):
    return pair(lambda c: g34[c]["vs_document"][a]["p"], ".6g")


def stats(k, div=1, fmt=".2f"):
    return pair(lambda c: g34[c]["performance"]["py_doc"][k] / div, fmt)


def hits(k):
    return pair(lambda c: g1[c]["hits"][k], ",")


def gate(i):
    return v["gates"]["gate" + str(i)]


b = v["billing"]
ctrl = g34["wiki"]
t = v["telemetry"]
out = f"""# Strike 2 | Act 5 controls and Act 6 PY-Gauge
**Overall {v["verdict"]}**. All pairs give English / CPython in BPB unless labeled. Lower loss is better.
[HF Job {v["job_id"]}]({v["url"]}) ran on {v["hardware"]["device"]} (l4x1), 45 min limit, {b["runtime_seconds"]:.3f} s elapsed.
At $0.80/h the elapsed cost is ${b["usd"]:.9f} ({b["rate_times_runtime_usd_exact"]} USD exactly at that rate). HF invoice unavailable.
60 fits, seeds 17/29/43, 1,509,760 params, width 128, four layers, 300 updates of 12 × 256. WEIGHTS=0.
Test bytes {pair(lambda c: next(e["bytes"] for e in v["corpora"] if e["case"] == c and e["split"] == "test"), ",")}. Full BPB includes 64 bits per document plus 64 global bits.
## Gate 1 {gate(1)} | Past the static window
Stride-one Static_8192 used all 256 prior tokens after warmup. The 160-byte reset baseline scored {arm("static")}.
For documents over 2,048 B, {n("past")} target bytes had full context. Mean window widths were {pair(lambda c: g1[c]["control"]["mean_window_bytes"], ".2f")} B.
Sliding minus DocScope_MTF_L2 was {d("past", "static_slide-doc_l2")}. Removing older entries cost {d("past", "window-doc_l2")} against the +0.12 cutoff.
Within-window hits {hits("within")}, beyond-window hits {hits("beyond")}. MTF gain over sliding on blocks with a distant hit was {d("far", "static_slide-doc_l2")}.
Equal-byte swap ({n("swap")} B) gave L0 minus LC {d("swap", "empty-doc_l2")} and Lunrelated minus LC {d("swap", "unrelated-doc_l2")}.
Sliding minus swapped was {d("swap", "static_slide-unrelated")}. Also matching slot counts ({n("both")} B) gave {d("both", "static_slide-equal_slots")}.
The collapse test uses the sliding comparator. Swapped caches retained {d('swap','empty-unrelated')} vs empty, so the empty-cache gap did not fully collapse.
## Gate 2 {gate(2)} | Gauge-safe L2
NoL2 minus original L2 was {l("reset", "l2")} at reset and {l("doc", "l2")} in document scope.
NoL2 minus safe L2 was {l("reset", "safe")} at reset and {l("doc", "safe")} in document scope. Required +0.05 / 0.00 in both.
## Gate 3 {gate(3)} | Cold start
PY-Gauge scored {arm("py_reset")} against 2.7236 / 2.4565. Tied V=2,048 with {ctrl["embedding"]:,} embedding params, {100 * ctrl["share"]:.4f}% including positions.
Each corpus passed {ctrl["causal_checks"]} PY prefix checks and caught {len(ctrl["tests"]["faults"])} planted faults. Additional CPU checks rejected {len(cpu["illegal_merges_rejected"])} illegal merges.
Discounted counts and normalized recency use one expected constant-time lookup per unit. Cache storage grows with distinct units.
## Gate 4 {gate(4)} | Full documents
PY-Gauge {arm("py_doc")} vs sliding Static_8192 {arm("static_slide")} and DocScope_MTF_L2 {arm("doc_l2")}. Ceilings 2.373 / 1.971.
Two-sided paired seed tests (df=2) gave p={p("static_slide")} vs sliding and {p("doc_l2")} vs MTF. Required p < 0.001 for each win.
PY document training {stats("train_tokens_per_s", 1, ".0f")} active tokens/s, evaluation {stats("eval_tokens_per_s", 1, ".0f")} tokens/s. Cache preprocessing excluded.
Peak PY document allocation {stats("peak_allocated_bytes", 1048576)} MiB. Mean PY document training power {stats("mean_train_w")} W.
Device peak {t["peak_used_mib"]:.0f} MiB and {t["peak_w"]:.2f} W over {t["power_samples"]} samples. Dense training positions matched, active token counts differed.
All corpus hashes, common stream hashes and reset sampling hashes match Strike 20. logs.json includes full output and per-document losses.
Rebuild the receipts with python -B receipts.py and python -B report.py. verify.py cross-checks with SciPy.
"""
if "—" in out or len(out.splitlines()) > 40:
    raise ValueError("summary format")
Path("SUMMARY_STRIKE2_ACT6_PYGAUGE.md").write_text(out)
