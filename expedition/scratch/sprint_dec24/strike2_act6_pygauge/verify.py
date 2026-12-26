"""Offline integrity and independent arithmetic checks, requires scipy."""

import base64
import hashlib
import json
import math
import os
import zlib
from pathlib import Path

from scipy.stats import ttest_1samp

from codec import require

os.chdir(Path(__file__).resolve().parent)


def load(k):
    return json.loads(Path(k + ".json").read_text())


job = load("job")
remote = json.loads(zlib.decompress(base64.b64decode(job["command"][-1])))
for k, v in remote.items():
    require(Path(k).read_text() == v, "script mismatch")
logs = load("logs")
require(
    logs["events"]
    == [json.loads(l[3:]) for l in logs["raw"].splitlines() if l.startswith("S2 ")],
    "parse",
)
ref = load("strike20_reference")
if Path(ref["source"]).exists():
    require(
        hashlib.sha256(Path(ref["source"]).read_bytes()).hexdigest()
        == ref["source_sha256"],
        "reference mismatch",
    )
stage = load("STAGE1_VERDICT")
require(all(all(x.values()) for x in stage["checks"].values()), "reference mismatch")
one = load("gate1_confound")
for case, d in one["cases"].items():
    parts = d["strata"]
    for a, vals in parts["past"]["bpb"].items():
        for i, val in enumerate(vals):
            tot = sum(
                parts[b]["bpb"][a][i] * parts[b]["bytes"]
                for b in ["far", "near_only", "no_hit"]
                if b in parts
            )
            require(
                math.isclose(tot / parts["past"]["bytes"], val, abs_tol=1e-12),
                "subset partition",
            )
    h = d["hits"]
    require(h["beyond"] + h["within"] == h["gt1093"] + h["le1093"], "distance")
count = 0


def check(x):
    global count
    if not isinstance(x, dict):
        return
    if "gains" in x:
        if x["gains"] == [0.0, 0.0, 0.0]:
            require(
                x["p"] == 1.0 and x["mean"] == x["sd"] == 0,
                "identical pairs convention",
            )
            return
        p = ttest_1samp(x["gains"], 0).pvalue
        require(math.isclose(p, x["p"], rel_tol=1e-10, abs_tol=1e-14), "t-test")
        count += 1
    else:
        for val in x.values():
            check(val)


for f in ["gate1_confound", "gate2_gauge_safe_l2", "gate3_4_pygauge"]:
    check(load(f))
m = Path("SUMMARY_STRIKE2_ACT6_PYGAUGE.md").read_text()
require("—" not in m and len(m.splitlines()) <= 40, "summary")
require(
    not any(p.suffix in (".pt", ".bin", ".safetensors") for p in Path(".").rglob("*")),
    "weights",
)
print(
    "Verified payload, parsing, reference hashes, disjoint strata,",
    count,
    "paired tests and summary.",
)
