"""One selection pass. Report both objectives without tuning on selection."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import torch
import factorial
from common import (
    RES,
    NORM,
    GAUSSIAN,
    calibration,
    check,
    fingerprint,
    install,
    path,
    read,
    ref,
    run,
    save,
    sha,
    slots,
    store,
    student,
)
from sequential import previous

ELIGIBLE = ("M2", "M2+R", "GS_S1", "M2_damp", "M3_damp", "LUT_global")
FITTED = (
    ("v1", "S1")
    + ELIGIBLE
    + ("GS_S1_1.0", "M3_damp_1.0", "LUT_per_proj", "LUT_fixed", "BEST")
)
ARMS = ("A",) + FITTED + tuple("N_" + k for k in FITTED)


def reflect(a, d):
    check(a.keys() <= d.keys(), "keys")
    out = {NORM: a[NORM]}
    for k, v in d.items():
        if k == NORM:
            continue
        check(k.endswith((".scales_f16", ".lut")) and v.dtype == torch.float16, k)
        orig = v.new_tensor(GAUSSIAN) if k.endswith(".lut") else a[k]
        n = (2 * orig.double() - v.double()).half()
        check(torch.equal(n.double() - orig, orig.double() - v), "inexact reflection")
        out[k] = n
    return out


def drift(a, d):
    rows = []
    for i in range(24):
        keys = [k for k in a if k.startswith(f"model.layers.{i}.")]
        v = torch.cat([a[k].flatten() for k in keys]).double()
        z = torch.cat([d[k].flatten() for k in keys]).double()
        delta = z - v
        rel = delta / v.clamp_min(1e-30)
        check(torch.isfinite(z).all() and (delta.abs() <= v / 4).all(), "scale range")
        levels = [
            d[k].double() - torch.tensor(GAUSSIAN, dtype=torch.double)
            for k in d
            if k.startswith(f"model.layers.{i}.") and k.endswith(".lut")
        ]
        rows.append(
            dict(
                layer=i,
                centroid_l2=float(torch.cat(levels).norm()) if levels else 0.0,
                projections=len(keys),
                scales=len(v),
                changed=int((z != v).sum()),
                mean_relative=float(rel.mean()),
                mean_abs_relative=float(rel.abs().mean()),
                rms_relative=float(rel.square().mean().sqrt()),
                max_abs_relative=float(rel.abs().max()),
                l2_delta=float(delta.norm()),
            )
        )
    check(sum(r["scales"] for r in rows) == 22910464, "scales")
    return rows


def recipes():
    start = previous("start")
    pins = start["pins"]
    records = {
        k: dict(kl=v, sha256=pins["M2"] if k == "M2" else pins["controls"][n])
        for k, n in [("A", "A"), ("S1", "S"), ("v1", "S+R"), ("M2", None)]
        for v in [start["hyper"][k]]
    }
    for stage in ("second", "gs", "third", "lut_global", "lut_per_proj"):
        r = previous(stage)
        trials = r["trials"]
        eligible = [
            k
            for k, v in trials.items()
            if stage not in ("second", "third") or v["gamma"] < 1
        ]
        check(
            min(eligible, key=lambda k: trials[k]["kl"]) == r["selected"],
            "hyper selection",
        )

        def short(k):
            return {
                f: v
                for f, v in trials[k].items()
                if f in ("gamma", "kl", "lam", "sha256")
            } | {"source": r["source"]}

        records[r["arm"]] = short(r["selected"])
        if stage in ("gs", "third"):
            tag = r["arm"] + "_1.0"
            records[tag] = short(tag)
        if stage.startswith("lut"):
            check(
                r["source"] == min(("M2", "GS_S1"), key=lambda k: records[k]["kl"]),
                "source",
            )
    fixed = previous("ablation")
    records["LUT_fixed"] = {k: fixed[k] for k in ("kl", "source", "sha256")}
    return records


def choose(metrics):
    ranks = {f: min(ELIGIBLE, key=lambda k: metrics[k][f]) for f in ("kl", "loss")}
    special = metrics["M2+R"]["loss"] < metrics["M2"]["loss"]
    best = "M2+R" if ranks["kl"] == "M2" and special else ranks["kl"]
    return dict(best=best, ranks=ranks, readout_selected=special)


def measure(m, ids, th, labels):
    x = m.model(ids, use_cache=False).last_hidden_state[56:]
    sums = torch.zeros(2, device=ids.device, dtype=torch.double)
    for u, v, y in zip(
        x.flatten(0, 1).split(64),
        th[56:].flatten(0, 1).split(64),
        labels[56:].flatten().split(64),
        strict=True,
    ):
        lp = m.lm_head(v).float().log_softmax(1)
        lq = m.lm_head(u).float().log_softmax(1)
        sums[0] += (lp.exp() * (lp - lq)).sum(dtype=torch.double) / 2048
        sums[1] -= lq.gather(1, y[:, None]).sum(dtype=torch.double) / 2048
    check(torch.isfinite(sums).all(), "metrics")
    kl, nll = sums.tolist()
    return dict(kl=kl, nll=nll, loss=kl + 0.05 * nll)


def select():
    config = recipes()
    for name, row in config.items():
        fingerprint(path(name), row["sha256"])
    labels, ids = calibration()
    h, m = ref(), student()
    first = slots("M2")
    install(m, first)
    tail = factorial.tail(m.model, ids)
    norm, fit = factorial.readout(m, tail, h, labels, hinge=True)
    store("M2+R", first | {NORM: norm})
    config["M2+R"] = dict(
        source="M2", sha256=sha(path("M2+R")), **fit["cv"][fit["best"]]
    )
    metrics = dict(zip(("M2", "M2+R"), fit["validation"], strict=True))
    cache = {config[k]["sha256"]: v for k, v in metrics.items()}
    for name, row in config.items():
        digest = row["sha256"]
        if digest not in cache:
            install(m, slots(name))
            cache[digest] = measure(m, ids, h, labels)
        metrics[name] = cache[digest]
        print(name, metrics[name]["kl"], metrics[name]["loss"], flush=True)
    decision = choose(metrics)
    best = decision["best"]
    print("selection", decision, flush=True)
    store("BEST", slots(best))
    base = slots("A")
    for name in FITTED:
        null = reflect(base, slots(name))
        if name == "S1":
            check(
                all(torch.equal(v, null[k]) for k, v in slots("N_S1").items()),
                "S1 null",
            )
        else:
            store("N_" + name, null)
    arms = {
        k: dict(
            sha256=sha(path(k)),
            delta_bytes=4896 if k.endswith("LUT_per_proj") else 0,
            extra_flops=0,
        )
        for k in ARMS
    }
    drifts = {}
    for k in ARMS:
        key = arms[k]["sha256"]
        if key not in drifts:
            drifts[key] = drift(base, slots(k))
    save(RES / "drift.json", {k: drifts[r["sha256"]] for k, r in arms.items()})
    return dict(
        **decision,
        candidates={k: metrics[k]["kl"] for k in ELIGIBLE},
        metrics=metrics,
        hyper=config,
        readout=fit,
        norm_changed=int((norm != base[NORM]).sum()),
        data_sha256=read(RES / "overlap.json")["data_sha256"],
        arms=arms,
    )


if __name__ == "__main__":
    check(not (RES / "freeze.sha256").exists(), "selection frozen")
    run("selection", select)
