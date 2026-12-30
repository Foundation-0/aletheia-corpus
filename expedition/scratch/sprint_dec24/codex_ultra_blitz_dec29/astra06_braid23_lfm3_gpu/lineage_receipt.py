"""Reapply the pinned upstream assessment to the exact decimal GPU contrasts."""

from pathlib import Path
import sys, json, hashlib
from fractions import Fraction as F
from dataclasses import asdict, replace

root = Path(__file__).resolve().parent
sys.path.insert(0, str((root / "../../portal_enuminous/inbound_upgrades").resolve()))
import lineage_applicability_gate as audit


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


reg = json.loads((root / "PREREGISTRATION.json").read_text())
graph = reg["graph"]
if sha(Path(audit.__file__)) != graph["upstream_gate_sha256"]:
    raise ValueError("upstream gate")
rows = []
states = {}
for r in graph["lineages"]:
    n = r["name"]
    p = root / "plans" / (n + ".json")
    source = audit.Source(
        r["root"],
        hashlib.sha256(
            json.dumps(r["files"], sort_keys=True, separators=(",", ":")).encode()
        ).hexdigest(),
        r["seed"],
        r["model_tokenizer"],
        r["split_family"],
        r["study"],
    )
    ok = sha(p) == r["plan_sha256"] and all(
        sha(Path.home() / k) == v for k, v in r["files"].items()
    )
    w, c = [
        json.loads(
            (root / "receipts" / (n + "_" + s + ".json")).read_text(), parse_float=F
        )["result"]
        for s in ("warm", "cold")
    ]
    ok = (
        ok
        and w["study"] == c["study"] == r["study"]
        and all(
            c["arms"][k]["logits"]["sha256"] == w["arms"][k]["logits"]["sha256"]
            and c["arms"][k]["logits"]["max_abs_diff"] == 0
            for k in w["arms"]
        )
    )
    states[n] = "verified" if ok else "unknown"
    gain = w["arms"]["raw_lut4"]["test"]["kl"] - w["arms"]["m2_cov"]["test"]["kl"]
    rows.append(audit.Evidence(n, source, gain, True, ((n,),)))
clones = [replace(rows[0], split=label) for label in ("train", "validation", "test")]
shared = [
    replace(r, source=replace(r.source, study="one pooled selection")) for r in rows
]
out = dict(
    gate=graph["upstream_gate_sha256"],
    states=states,
    exact_gain={r.split: str(r.gain) for r in rows},
)
for label, group in [
    ("independent", rows),
    ("clones", clones),
    ("pooled", shared),
    ("permuted", rows[::-1]),
]:
    out[label] = asdict(audit.assess(group, states, scope="study"))
print(json.dumps(out, sort_keys=True, indent=2))
