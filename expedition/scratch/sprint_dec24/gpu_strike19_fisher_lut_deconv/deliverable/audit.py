"""Independent replay of selection, packaging arithmetic, fidelity and release gates."""

import math
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import hashlib

import torch
from safetensors.torch import load_file

from checks import verdict
from choose import details, families, reflect
from common import BASE, HERE, KEYS, RES, controls, fingerprint, path, read, save, slots
from lut4 import NORM, check
from preflight import sha


def stage(name):
    r = read(RES / (name + ".json"))
    log = (HERE.parent / ("run_" + name + ".log")).read_text()
    post = int(log.strip().split("post_exit_mib=")[-1])
    check(post < 50 and r["cleanup_bytes"] == 0 and r["stage"] == name, name)
    check(
        r["protocol_sha256"] == sha(HERE / "results/registration/PROTOCOL.txt"),
        "protocol changed",
    )
    return dict(
        cleanup_bytes=r["cleanup_bytes"],
        post_exit_mib=post,
        seconds=r["seconds"],
        peak_mib=r["peak_mib"],
    )


def summary(a, base, teacher):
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
                math.isclose(
                    rec[f], math.fsum(r[f] for r in rows) / n, rel_tol=1.0e-12
                ),
                k,
            )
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
        out[k] = dict(
            **row,
            wins=sum(
                x["kl"] < y["kl"] for x, y in zip(rows, base[k]["windows"], strict=True)
            ),
            reduction_pct=100 * (1 - rec["kl"] / base[k]["kl"]),
        )
    out["wins24"] = sum(out[k]["wins"] for k in KEYS if k != "long")
    return out


def selection_checks(sel):
    rec = lambda k: read(RES / (k + ".json"))["result"]
    check(sel["use"] == families(sel["selection"]), "families")
    check(sel["best"] == min(sel["candidates"], key=sel["candidates"].get), "best")
    r = sel["readout"]
    check(r["best"] == min(range(27), key=lambda i: r["cv"][i]["loss"]), "readout")
    kls = [x["kl"] for x in r["validation"]]
    check(sel["winner"] == ("BEST" if kls[0] <= kls[1] else "BEST+R"), "winner")
    check(sel["diagnostic"] == sha(HERE / "DIAGNOSTIC.md"), "diagnostic")
    if not rec("fisher")["beta"]:
        cv = rec("fisher")["hyper"]
        check(
            sel["positive"] == float(min((k for k in cv if float(k) > 0), key=cv.get)),
            "positive beta",
        )
        check(
            sha(path("F1")) == sha(path("S1"))
            and sha(path("N_S1")) == sha(path("N_F1")),
            "control equality",
        )
    start = rec("start")
    check(float(min(start["curve"], key=start["curve"].get)) == start["gamma"], "damp")
    for name, item in ({"F1": rec("fisher")} | rec("multi") | rec("centroids")).items():
        choice = min(item["hyper"], key=item["hyper"].get)
        if name.startswith("M"):
            check(choice == item["target"], name)
        else:
            check(float(choice) == item["beta" if name == "F1" else "lam"], name)
        check(item["selection"] == sel["selection"][name], name)
        fingerprint(path(name), item["sha256"])


def storage(sel, ev):
    base = load_file(str(BASE))
    a = slots("A")
    fingerprint(BASE, read(HERE / "pins.json")["base"])
    codes = {k: v for k, v in base.items() if k.endswith(".packed")}
    digest = hashlib.sha256()
    for k in sorted(codes):
        digest.update(codes[k].numpy())
    check(
        len(codes) == 153
        and digest.hexdigest() == ev["packed_sha256"]
        and ev["identical"] == len(sel["arms"]),
        "codes",
    )
    check(
        len(a) == 154 and all(torch.equal(v, base[k]) for k, v in a.items()), "baseline"
    )
    report = {}
    for name in sel["arms"]:
        d = slots(name)
        fingerprint(path(name), sel["arms"][name]["sha256"])
        extra = details(d)
        for k, v in extra.items():
            check(v == sel["arms"][name][k], name)
        for key, v in d.items():
            if key.endswith(".lut"):
                check(v.dtype == torch.float16 and v.shape == (16,), key)
            else:
                check(
                    key in a and v.shape == a[key].shape and v.dtype == a[key].dtype,
                    key,
                )
                if key != NORM:
                    check(
                        (
                            (v.float() - a[key].float()).abs() <= 0.25 * a[key].float()
                        ).all(),
                        "scale bound",
                    )
            check(torch.isfinite(v).all(), key)
        if not name.endswith("+R"):
            check(torch.equal(a[NORM], d[NORM]), "norm")
        if name in ("S1", "F1", "BEST", "F_pos"):
            null = slots("N_pos" if name == "F_pos" else "N_" + name)
            check(
                all(torch.equal(null[k], v) for k, v in reflect(a, d).items()), "mirror"
            )
        if name == "BEST+R":
            check(
                all(
                    k == NORM or torch.equal(d[k], v) for k, v in slots("BEST").items()
                ),
                "norm only",
            )
        if extra["lut"] == "perproj":
            payload = b"".join(
                d[k].numpy().tobytes() for k in sorted(d) if k.endswith(".lut")
            )
            check(len(payload) == extra["delta_bytes"], "sidecar")
            extra["sidecar_sha256"] = hashlib.sha256(payload).hexdigest()
        report[name] = dict(
            **extra,
            checkpoint_bytes=BASE.stat().st_size + extra["delta_bytes"],
            norm_changes=int((a[NORM] != d[NORM]).sum()),
        )
    return report


def audit():
    torch.set_num_threads(2)
    fingerprint(
        HERE / "results/registration/PROTOCOL.txt",
        (RES / "preregistration.sha256").read_text().split()[0],
    )
    fingerprint(RES / "selection.json", (RES / "freeze.sha256").read_text().split()[0])
    sel = read(RES / "selection.json")["result"]
    ev = read(RES / "evaluation.json")["result"]
    check(ev["freeze"] == sha(RES / "selection.json"), "freeze")
    selection_checks(sel)
    stages = {
        k: stage(k)
        for k in (
            "start",
            "multi",
            "sensitivities",
            "fisher",
            "centroids",
            "selection",
            "evaluation",
        )
    }
    store = storage(sel, ev)
    base = read(RES / "A.json")
    arms = {}
    for name in sel["arms"]:
        p = RES / (name + ".json")
        fingerprint(p, ev["files"][name])
        arms[name] = summary(read(p), base, ev["teacher"])
    reference = read(HERE / "reference18.json")
    for name, old in controls.items():
        for k, row in reference[old].items():
            for f, v in row.items():
                check(arms[name][k][f] == v, (name, k, f, v, arms[name][k][f]))
    decision = verdict(arms, sel["winner"])
    out = dict(
        **decision,
        winner=sel["winner"],
        best=sel["best"],
        replayed=list(controls),
        arms=arms,
        storage=store,
        cleanup=stages,
    )
    save(RES / "audit.json", out)
    print(decision)
    return out


if __name__ == "__main__":
    audit()
