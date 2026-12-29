"""Use one local target, one grid and one rounding path for all update orders."""

import sys
from contextlib import ExitStack
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import torch
import ridge
from common import (
    HERE,
    RES,
    calibration,
    install,
    path,
    ref,
    run,
    slots,
    store,
    student,
    teacher,
    val,
    read,
    fingerprint,
    sha,
)
from lut4 import check, fold_pair, groups, NORM


def previous(stage):
    r = read(RES / (stage + ".json"))
    check(r["protocol_sha256"] == sha(HERE / "PROTOCOL.md"), stage)
    return r["result"]


def commit(base, current, delta):
    proposal = current.double() * (1 + delta.double())
    gain = (proposal - base.double()) / base.double().clamp_min(1e-30)
    return fold_pair(base, gain)[0]


def sweep(t, m, ids, gammas, sequential=False, centroid=False):
    check(not sequential or len(gammas) == 1, "one live trajectory")
    base = slots("A")
    outputs = {g: {NORM: base[NORM]} for g in gammas}
    grid, stats, trace = {}, {}, []
    layers = m.model.layers

    def process(i, layer, args, kw):
        check(i == len(trace) and kw.get("cache") is None, "causal order")
        names = groups(m.config.layer_types[i])
        seen, pending = [], []

        def capture(group, x):
            check(group == names[len(seen)], "projection order")
            seen.append(group)
            x = x[:48]
            batch = []
            for n in group:
                k = f"model.layers.{i}.{n}"
                p = m.get_submodule(k)
                w = t.get_submodule(k).weight.to(x.device)
                y = torch.nn.functional.linear(x, w)
                if centroid:
                    from centroids import normal

                    stats[k] = normal(p, x, y)
                else:
                    d, scores, e = ridge.fit(p, x, y)
                    batch.append((k, p, d, scores, e))
                del w, y
            if centroid:
                return
            cv = sum(r[3] for r in batch).sum(0)
            check(torch.isfinite(cv).all() and len(cv) == 12, "ridge grid")
            j = int(cv.argmin())
            for k, p, d, scores, e in batch:
                key = k + ".scales_f16"
                grid[k] = dict(index=j, sse=(scores.sum(0) + e.sum()).tolist())
                delta = d[:, :, j].double().clamp(-0.25, 0.25)
                a = base[key].to(x.device)
                for gamma in gammas:
                    new = commit(a, p.scales, delta * gamma)
                    outputs[gamma][key] = new.cpu()
                    if sequential:
                        pending.append((p, new))

        with ExitStack() as hooks:
            for group in names:
                mod = layer.get_submodule(group[0])
                hooks.enter_context(
                    mod.register_forward_pre_hook(
                        lambda p, a, g=group: capture(g, a[0])
                    )
                )
            result = layer.forward(*args, **kw)
        check(seen == names, "coverage")
        for p, new in pending:
            p.scales.copy_(new)
        trace.append(len(pending))
        print("layer", i, "commits", len(pending), flush=True)
        return result

    with ExitStack() as hooks:
        for i, layer in enumerate(layers):
            if sequential:

                def probe(layer, args, kw, i=i):
                    process(i, layer, args, kw)

                hooks.enter_context(
                    layer.register_forward_pre_hook(probe, with_kwargs=True)
                )
            else:
                from unittest.mock import patch

                original = layer.forward

                def forward(*args, i=i, layer=layer, original=original, **kw):
                    with patch.object(layer, "forward", original):
                        return process(i, layer, args, kw)

                hooks.enter_context(patch.object(layer, "forward", forward))
        m.model(ids, use_cache=False)
    check(
        len(trace) == len(layers) and len(stats if centroid else grid) == len(base) - 1,
        "coverage",
    )
    if centroid:
        return stats
    return outputs, dict(grid=grid, commits=trace)


def jacobi(t, m, ids):
    return sweep(t, m, ids, (1.0,))[0][1.0]


def fit(stage):
    _, ids = calibration()
    h, t, m = ref(), teacher(), student()
    source = "M2" if stage == "third" else "S1"
    pins = read(HERE / "pins.json")
    fingerprint(path(source), pins["M2"] if source == "M2" else pins["controls"]["S"])
    gs = stage == "gs"
    options = [(1.0,), (0.9,)] if gs else [(1.0, 0.8, 0.9)]
    name = {"gs": "GS_S1", "second": "M2_damp", "third": "M3_damp"}[stage]
    records, traces = {}, []
    for gsizes in options:
        install(m, slots(source))
        out, trace = sweep(t, m, ids, gsizes, sequential=gs)
        traces.append(trace)
        for g, d in out.items():
            tag = name + "_" + str(g)
            store(tag, d)
            if stage == "second" and g == 1:
                fingerprint(path(tag), read(HERE / "pins.json")["M2"])
                check(
                    {k: v["index"] for k, v in trace["grid"].items()}
                    == read(HERE / "m2_grid.json"),
                    "M2 schedule",
                )
            install(m, d)
            records[tag] = dict(gamma=g, kl=val(m, ids, h, 48), sha256=sha(path(tag)))
            print(tag, records[tag], flush=True)
    selected = min(
        (k for k in records if gs or records[k]["gamma"] < 1),
        key=lambda k: records[k]["kl"],
    )
    store(name, slots(selected))
    fingerprint(path(name), records[selected]["sha256"])
    return dict(
        source=source, arm=name, selected=selected, trials=records, traces=traces
    )


if __name__ == "__main__":
    stage = sys.argv[1]
    check(
        stage in ("gs", "second", "third") and not (RES / "freeze.sha256").exists(),
        "stage",
    )
    run(stage, lambda: fit(stage))
