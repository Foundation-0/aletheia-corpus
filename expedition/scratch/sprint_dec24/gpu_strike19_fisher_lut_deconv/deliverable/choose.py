"""Select and freeze the candidate interventions before any test forward."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import torch

from centroids import alternate
from common import (
    HERE,
    RES,
    calibration,
    fingerprint,
    install,
    path,
    projections,
    read,
    ref,
    run,
    save,
    slots,
    store,
    student,
    teacher,
    val,
)
from factorial import readout, tail
from fisher import weights
from lut4 import GAUSSIAN, NORM, check
from march import march, rounded
from preflight import sha

ARMS = (
    "A",
    "S1",
    "N_S1",
    "S+R",
    "S_damp",
    "F1",
    "N_F1",
    "M2",
    "M3",
    "C1_global",
    "C1_perproj",
    "BEST",
    "BEST+R",
    "N_BEST",
)


def tested(beta):
    return ARMS if beta else ARMS + ("F_pos", "N_pos")


def anchor(a, key):
    if key.endswith(".lut"):
        return torch.tensor(GAUSSIAN, dtype=torch.half)
    return a[key]


def reflect(a, d):
    out = {}
    for k, v in d.items():
        orig = anchor(a, k)
        n = (2 * orig.double() - v.double()).to(orig.dtype)
        check(torch.equal(n.double() - orig.double(), orig.double() - v.double()), k)
        out[k] = n
    return out


def damp(a, d, gamma):
    return {
        k: rounded(a[k], a[k].double() + gamma * (v.double() - a[k].double()))
        if k.endswith(".scales_f16")
        else v
        for k, v in d.items()
    }


def families(loss):
    return [
        k
        for group in [("F1",), ("M2", "M3"), ("C1_global", "C1_perproj"), ("S_damp",)]
        if loss[k := min(group, key=loss.get)] < loss["S1"]
    ]


def details(d):
    lut = [t for k, t in d.items() if k.endswith(".lut")]
    check(len(lut) in (0, 153), "lut count")
    storage = 4896 if lut and any(not torch.equal(v, lut[0]) for v in lut) else 0
    return dict(
        delta_bytes=storage,
        extra_flops=0,
        lut="perproj" if storage else "global" if lut else "original",
    )


def select():
    from lut4 import table_bytes, unpack_tables, verify_lookup

    lookup = verify_lookup()
    labels, ids = calibration()
    th = ref()
    m = student()
    start, multi, fisher, cent = [
        read(RES / (k + ".json"))["result"]
        for k in ("start", "multi", "fisher", "centroids")
    ]
    a = slots("A")
    store("N_F1", reflect(a, slots("F1")))
    loss = {
        "S1": start["curve"]["1.0"],
        "S_damp": min(start["curve"].values()),
        "F1": fisher["selection"],
    }
    for k, v in (multi | cent).items():
        loss[k] = v["selection"]
    for name, rec in (multi | cent | {"F1": fisher}).items():
        fingerprint(path(name), rec["sha256"])
    use = families(loss)
    print("selection", loss, "combine", use)
    gamma = start["gamma"]
    # Direct interpolation may land on a finer grid than its reflection.
    # Score the pair-compatible version separately if it is eligible for BEST.
    candidates = {"S1": loss["S1"]}
    for k in use:
        if k == "S_damp":
            d = damp(a, slots("S1"), gamma)
            store("paired_damp", d)
            install(m, d)
            candidates["paired_damp"] = val(m, ids, th, 56)
        else:
            candidates[k] = loss[k]
    if len(use) > 1:
        t = teacher()
        w = weights(m, fisher["beta"]) if "F1" in use else None
        d = slots("F1" if "F1" in use else "S1")
        for name in ("M2", "M3"):
            if name in use or (name == "M2" and "M3" in use):
                if w is None:
                    d = slots(name)
                else:
                    install(m, d)
                    d, audit = march(t, m, ids, multi[name]["target"], weights=w)
                    save(RES / ("joint_" + name + ".json"), audit)
        for name in cent:
            if name in use:
                install(m, d)
                stats, _ = march(t, m, ids, centroid=True, weights=w)
                d, audit = alternate(
                    t, m, ids, d, stats, name[3:], cent[name]["lam"], w
                )
                save(RES / "joint_C.json", audit)
        if "S_damp" in use:
            d = damp(a, d, gamma)
        store("joint", d)
        install(m, d)
        candidates["joint"] = val(m, ids, th, 56)
    best = min(candidates, key=candidates.get)
    print("candidates", candidates, best)
    d = slots(best)
    store("BEST", d)
    store("N_BEST", reflect(a, d))
    install(m, d)
    r, audit = readout(m, tail(m.model, ids), th, labels, True)
    store("BEST+R", d | {NORM: r})
    kl = [row["kl"] for row in audit["validation"]]
    check(abs(kl[0] - candidates[best]) < 1.0e-10, "validation replay")
    winner = "BEST" if kl[0] <= kl[1] else "BEST+R"
    # A validation-only lack-of-fit check, never used for ranking.
    install(m, a)
    origin = val(m, ids, th, 56)
    install(m, slots("N_S1"))
    null_kl = val(m, ids, th, 56)
    slope = (loss["S1"] - null_kl) / 2
    curvature = loss["S1"] + null_kl - 2 * origin
    line = dict(
        A=origin,
        N_S1=null_kl,
        gamma_star=-slope / curvature,
        ratio=(null_kl - origin) / abs(loss["S1"] - origin),
        residuals={
            g: v - origin - float(g) * slope - 0.5 * float(g) ** 2 * curvature
            for g, v in start["curve"].items()
        },
    )
    print("line", line)
    arms = {}
    positive = None
    if not fisher["beta"]:
        hyper = fisher["hyper"]
        b = min((k for k in hyper if float(k) > 0), key=hyper.get)
        positive = float(b)
        positive_slots = slots("F" + str(positive))
        store("F_pos", positive_slots)
        store("N_pos", reflect(a, positive_slots))
    for name in tested(fisher["beta"]):
        v = slots(name)
        install(m, v)
        check(all(torch.isfinite(t).all() for t in v.values()), name)
        if not name.endswith("+R"):
            check(torch.equal(a[NORM], v[NORM]), "norm")
        if name == "C1_perproj":
            raw = table_bytes(v)
            install(m, a)
            unpack_tables(m, raw)
            check(
                all(
                    torch.equal(p.lut.cpu(), v[k + ".lut"])
                    for k, p in projections(m).items()
                ),
                "sidecar",
            )
        arms[name] = dict(sha256=sha(path(name)), **details(v))
    for name in ("S1", "F1", "BEST"):
        null = slots("N_" + name)
        check(
            all(torch.equal(null[k], v) for k, v in reflect(a, slots(name)).items()),
            "null",
        )
    print("winner", winner, kl)
    return dict(
        lookup=lookup,
        line=line,
        positive=positive,
        diagnostic=sha(HERE / "DIAGNOSTIC.md"),
        selection=loss,
        use=use,
        candidates=candidates,
        best=best,
        readout=audit,
        winner=winner,
        arms=arms,
        data_sha256=read(RES / "overlap.json")["data_sha256"],
    )


if __name__ == "__main__":
    run("selection", select)
    (RES / "freeze.sha256").write_text(
        sha(RES / "selection.json") + "  results/selection.json\n"
    )
