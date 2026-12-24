"""Offline analysis. Use python -B collect.py first once HF reports COMPLETED."""

import hashlib
import json
import math
import os
import statistics
from datetime import datetime
from fractions import Fraction
from pathlib import Path

from codec import bpb, require

os.chdir(Path(__file__).resolve().parent)


def read(p):
    return json.loads(Path(p + ".json").read_text())


def save(p, x):
    Path(p + ".json").write_text(json.dumps(x, allow_nan=False, indent=2) + "\n")


def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def verdict(x):
    return "PASS" if x else "FAIL"


def paired(a, b):
    vals = [i - j for i, j in zip(a, b, strict=True)]
    require(len(vals) == 3, "seed count")
    m = statistics.mean(vals)
    sd = statistics.stdev(vals)
    # Two-sided paired Student t, df=2. Stable closed form for 1 - |t|/sqrt(t*t+2).
    t = abs(m) * math.sqrt(3) / sd if sd else None
    q = math.hypot(t, math.sqrt(2)) if sd else None
    p = 2 / (q * (q + t)) if sd else float(m == 0)
    return dict(mean=m, sd=sd, p=p, gains=vals)


def select(kind, **kw):
    return [
        e
        for e in events
        if e["kind"] == kind and all(e.get(k) == v for k, v in kw.items())
    ]


def one(kind, **kw):
    a = select(kind, **kw)
    require(len(a) == 1, str((kind, kw, len(a))))
    return a[0]


seeds = [17, 29, 43]
cases = ["wiki", "cpython"]
arms = [
    "static",
    "static_slide",
    "doc_l2",
    "doc_no",
    "doc_safe",
    "reset_no",
    "reset_l2",
    "reset_safe",
    "py_reset",
    "py_doc",
]
mean = statistics.mean
job = read("job")
sub = read("submission")
ref = read("strike20_reference")
logs = read("logs")
events = logs["events"]
require(
    job["id"] == logs["job_id"] == sub["job_ids"][0]
    and job["flavor"] == "l4x1"
    and job["status"]["stage"] == "COMPLETED",
    "incomplete job",
)
require(all(digest(k) == v for k, v in sub["source_sha256"].items()), "source drift")
require(
    len(select("fit")) == 60
    and len(select("docs")) == 60
    and one("hardware")["weights"] == 0,
    "coverage",
)
elapsed = datetime.fromisoformat(job["finished_at"]) - datetime.fromisoformat(
    job["started_at"]
)
seconds = Fraction(elapsed.days * 86400 + elapsed.seconds) + Fraction(
    elapsed.microseconds, 1000000
)
cost = seconds / 4500
billing = dict(
    runtime_seconds=float(seconds),
    hf_running_seconds=job["durations"]["running_secs"],
    usd_hour=0.8,
    rate_times_runtime_usd_exact=str(cost),
    usd=float(cost),
    hf_integer_second_usd=job["durations"]["running_secs"] / 4500,
    invoice=False,
)
g1 = {}
g2 = {}
g34 = {}
scores = {}
checks = {}
for c in cases:
    test = one("corpus", case=c, split="test")
    streams = select("stream", case=c)
    checks[c] = dict(
        strike20_corpus=all(e["match"] for e in select("corpus", case=c)),
        strike20_streams=all(
            one("stream", case=c, split=s, arm=a)["sha256"] == h
            for s, tab in ref["streams"][c].items()
            for a, h in tab.items()
        ),
        sample_match=all(
            e["sample_sha256"] == ref["samples"][c][str(e["seed"])]
            for e in select("fit", case=c)
            if e["arm"] != "static_slide"
        ),
    )
    fits = {a: [one("fit", case=c, arm=a, seed=s) for s in seeds] for a in arms}
    for arm, runs in fits.items():
        for f in runs:
            nats = one("docs", case=c, arm=arm, seed=f["seed"])["nats"]
            require(
                f["params"] == 1509760
                and f["steps"] == 300
                and f["bytes"] == test["bytes"]
                and len(nats) == test["documents"]
                and f["scored_tokens"]
                == one("stream", case=c, split="test", arm=arm.replace("_slide", ""))[
                    "tokens"
                ],
                "fit",
            )
            require(
                math.isclose(
                    bpb(math.fsum(nats), test["bytes"], len(nats)),
                    f["bpb"],
                    abs_tol=1e-10,
                ),
                "bpb",
            )
            if arm == "static_slide":
                require(f["train_tokens"] == 921600 and f["full"] > 0, "padding")
    for s in seeds:
        require(
            len(
                {
                    f["sample_sha256"]
                    for f in select("fit", case=c, seed=s)
                    if f["arm"] != "static_slide"
                }
            )
            == 1,
            "pairing",
        )
    sc = {a: [f["bpb"] for f in runs] for a, runs in fits.items()}
    scores[c] = {a: dict(bpb=v, mean=mean(v)) for a, v in sc.items()}
    control = one("control", case=c)
    strata = {}
    for k in sorted(set(e["subset"] for e in select("subset", case=c))):
        rr = select("subset", case=c, subset=k)
        sizes = {r["bytes"] for r in rr}
        require(len(sizes) == 1 and len(rr) == 12, "paired subset")
        n = sizes.pop()
        losses = {}
        for r in rr:
            for key, x in r["bits"].items():
                losses.setdefault(key, {})[r["seed"]] = x / n
        cols = {key: [v[s] for s in seeds] for key, v in losses.items()}
        contrasts = {
            key + "-doc_l2": paired(v, cols["doc_l2"])
            for key, v in cols.items()
            if key != "doc_l2"
        }
        for donor in ["unrelated", "equal_slots"]:
            if donor in cols:
                for baseline in ("empty", "static_slide", "reset_l2"):
                    contrasts[baseline + "-" + donor] = paired(
                        cols[baseline], cols[donor]
                    )
        strata[k] = dict(
            blocks=rr[0]["blocks"],
            bytes=n,
            bpb=cols,
            means={a: mean(v) for a, v in cols.items()},
            contrasts=contrasts,
        )
    past = strata["past"]
    require(
        sum(strata[k]["bytes"] for k in ["far", "near_only", "no_hit"] if k in strata)
        == past["bytes"],
        "strata",
    )

    def delta(k, a):
        return strata[k]["contrasts"][a]["mean"]

    flags = dict(
        slide_gain=delta("past", "static_slide-doc_l2") >= 0.12,
        tail_attribution=delta("past", "window-doc_l2") >= 0.12,
    )
    for k, donor in [("swap", "unrelated"), ("both", "equal_slots")]:
        flags[k + "_collapse"] = (
            delta(k, donor + "-doc_l2") > 0 and delta(k, "static_slide-" + donor) <= 0
        )
    g1[c] = dict(
        verdict=verdict(all(flags.values())),
        checks=flags,
        remaining_gain_over_empty={
            k: delta(k, "empty-" + donor)
            for k, donor in (("swap", "unrelated"), ("both", "equal_slots"))
        },
        complete_loss_of_empty_cache_advantage=all(
            delta(k, "empty-" + donor) <= 0
            for k, donor in (("swap", "unrelated"), ("both", "equal_slots"))
        ),
        control=control,
        hits=one("hits", case=c),
        strata=strata,
    )
    safe = {
        scope: {
            key: paired(sc[scope + "_no"], sc[scope + "_" + key])
            for key in ["l2", "safe"]
        }
        for scope in ("doc", "reset")
    }
    bound = 0.05 if c == "wiki" else 0.0
    g2[c] = dict(
        verdict=verdict(all(scope["safe"]["mean"] >= bound for scope in safe.values())),
        threshold=bound,
        rules=one("rules", case=c),
        deltas=safe,
    )
    cold, front = (2.7236, 2.373) if c == "wiki" else (2.4565, 1.971)
    perf = {}
    for a, runs in fits.items():
        pw = [x for f in runs for x in f["train_watts"]]
        perf[a] = dict(
            train_tokens_per_s=sum(f["train_tokens"] for f in runs)
            / sum(f["train_s"] for f in runs),
            eval_tokens_per_s=sum(f["scored_tokens"] for f in runs)
            / sum(f["eval_s"] for f in runs),
            peak_allocated_bytes=max(f["peak_allocated"] for f in runs),
            peak_reserved_bytes=max(f["peak_reserved"] for f in runs),
            mean_train_w=mean(pw) if pw else None,
            samples=len(pw),
        )
    py = fits["py_doc"] + fits["py_reset"]
    share = max(f["including_positions"] / f["params"] for f in py)
    causal = (
        sum(f["prefix_checks"] for f in py)
        + control["suffix_mutations"]
        + control["reset_mutations"]
    )
    g3 = (
        mean(sc["py_reset"]) <= cold
        and share <= 0.2
        and causal > 0
        and len(control["faults"]) >= 6
    )
    paired_doc = {a: paired(sc[a], sc["py_doc"]) for a in ("static_slide", "doc_l2")}
    g4 = (
        mean(sc["py_doc"]) <= front
        and all(p["mean"] > 0 and p["p"] < 0.001 for p in paired_doc.values())
        and cost <= Fraction(4, 5)
    )
    g34[c] = dict(
        gate3=verdict(g3),
        gate4=verdict(g4),
        cold_ceiling=cold,
        doc_ceiling=front,
        embedding=py[0]["embedding"],
        including_positions=py[0]["including_positions"],
        share=share,
        causal_checks=causal,
        failures=0,
        tests=control,
        vs_padded_cold=paired(sc["static"], sc["py_reset"]),
        vs_document=paired_doc,
        performance=perf,
        cache=select("point_queries", case=c),
    )
common = dict(
    job_id=job["id"],
    url=job["url"],
    seeds=seeds,
    units="bits per original byte",
    inference="Two-sided paired t over seeds, df=2, fixed test documents. Positive contrast means first loss exceeds second. Identical zero contrasts use p=1 by Strike 20 convention (undefined t).",
    billing=billing,
)


def passed(table, k="verdict"):
    return verdict(all(r[k] == "PASS" for r in table.values()))


gates = {
    "gate1": passed(g1),
    "gate2": passed(g2),
    "gate3": passed(g34, "gate3"),
    "gate4": passed(g34, "gate4"),
}
save(
    "gate1_confound",
    dict(
        **common,
        verdict=gates["gate1"],
        cases=g1,
        definitions=[
            "past = blocks starting with at least 256 real Static_8192 history tokens in documents over 2048 B. No headers in subset contrasts. Sliding train uses uniform full windows. Evaluation uses stride 1 with all preceding 256 tokens, or the available prefix at document start.",
            "Empty L0, intact LC, unrelated and window use one fitted doc_l2 model with intervention at every block start. reset_l2 separately retrains empty. Each intervention replays within-block updates normally.",
            "Swap uses a uniformly drawn different held-out document prefix of identical byte length. Both also matches slot count by retaining the K most recent donor entries. Subsets omit blocks without a donor. RNG seed 1729.",
            "Within and beyond compare the previous unit end with the beginning of the preceding 256 complete static tokens at unit start. gt1093 counts start-to-start byte distances. Stratum losses are whole blocks with those hits, not isolated hit costs. Prior_far requires an occurrence already out of view at block start.",
            "Window deletes only entries wholly outside the block-start context. Tail gain = window minus doc_l2. Gate checks both slide and tail gains >=0.12 and no surviving advantage over sliding after each swap. Empty-minus-swapped is reported separately.",
        ],
    ),
)
save(
    "gate2_gauge_safe_l2",
    dict(
        **common,
        verdict=gates["gate2"],
        cases=g2,
        definition="NoL2 minus original or safe L2 by scope. Require the threshold in both scopes. All 244 merges audited inductively. Block HOT, controls, spellings, rank bytes and closed symbols containing ()[]{}:,.= CR LF.",
    ),
)
cache_cost = dict(
    method="One keyed point query per lexical unit. Hash lookup expected O(1) in history length, O(unit length) to hash new bytes, O(K) state. No scan or direct semantic attention. Generating all K masses would be O(K).",
    mass="sigmoid(g(h)+log((n-.5K)/(10+.5K))) gate, zero if empty. alpha=(1-sigmoid(a(h)))*(c-.5)/(n-.5K)+sigmoid(a(h))*.97^age/Z. Z updates lazily. Age counts open-unit occurrences. Values are teacher-forced target masses, never inputs. End-marked BPE makes base P the product for the full unit.",
    logical_read="On hit, count and timestamp (2 int64 = 16 B) plus n,K,Z (24 B shared). Excludes word keys, hash probes and Python object overhead. CPU precomputation materializes five float32 fields (20 B per padded position including group and tag, 12 B for odds and masses). This is logical payload, not measured DRAM traffic.",
    cpu_hit_arithmetic="With n-0.5K reused, prior uses multiply, subtract, add, division and log. Hit uses count subtraction, two divisions, integer time difference and one power. Update additionally uses one power, subtraction, multiplication and addition. Dictionary operations and integer increments excluded.",
    gpu="Two 128-wide dot products (512 FLOPs at 2 per MAC) per processed position including padding, 128 adds for tag, alpha uses subtract, multiply, add, one sigmoid. One odds add, two softplus, one log and logaddexp for log-space mixture plus reductions. Gate projection already in dense_train_flops. No K-dependent neural work.",
    gpu_head_flops_per_train_fit=512 * 921600,
    materialized_feature_bytes_per_train_fit=20 * 921600,
)
save(
    "gate3_4_pygauge",
    dict(
        **common,
        gate3=gates["gate3"],
        gate4=gates["gate4"],
        cases=g34,
        scores=scores,
        accounting=cache_cost,
        telemetry=one("done"),
        hardware=one("hardware"),
    ),
)
save(
    "STAGE1_VERDICT",
    dict(
        **common,
        verdict=verdict(all(v == "PASS" for v in gates.values())),
        gates=gates,
        by_case={
            c: [g1[c]["verdict"], g2[c]["verdict"], g34[c]["gate3"], g34[c]["gate4"]]
            for c in cases
        },
        checks=checks,
        corpora=select("corpus"),
        scores=scores,
        hardware=one("hardware"),
        telemetry=one("done"),
        weights=0,
        source_sha256=sub["source_sha256"],
        seeds_test="paired t, two-sided df=2",
        header_bits="64*(1+documents) for full scores; none in paired subsets",
        note="Fixed padded-position budget. Active training targets differ. PY spends six vectors on tags, reducing estimated dense train FLOPs by 0.0442%.",
    ),
)
print(gates, checks, billing)
