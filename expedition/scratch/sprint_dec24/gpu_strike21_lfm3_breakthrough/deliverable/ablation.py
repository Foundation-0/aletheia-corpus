"""Measure the effect of changing levels separately from the extra scale step."""

import sys
from contextlib import ExitStack
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import torch
from common import (
    RES,
    calibration,
    install,
    path,
    projections,
    ref,
    run,
    slots,
    store,
    student,
    teacher,
    val,
    fingerprint,
    sha,
)
from lut4 import GAUSSIAN, check, expand
from sequential import previous, sweep


def diagnostic():
    _, ids = calibration()
    h, t, m = ref(), teacher(), student()
    records = [previous("lut_" + k) for k in ("global", "per_proj")]
    source = records[0]["source"]
    check(source == records[1]["source"], "common source")
    d = {source: slots(source)}
    for r in records:
        fingerprint(path(r["arm"]), r["trials"][r["selected"]]["sha256"])
        d[r["arm"]] = slots(r["arm"])
    install(m, d[source])
    tag = "LUT_fixed"
    out, trace = sweep(t, m, ids, (1.0,))
    d[tag] = out[1.0]
    store(tag, d[tag])
    install(m, d[tag])
    score = val(m, ids, h, 48)
    install(m, d[source])
    # Hold the entire incoming activation stream at the common source.
    # Evaluate each rounded projection on exactly these eight windows.
    default = torch.tensor(GAUSSIAN, dtype=torch.half, device=ids.device)
    errors = {}

    def capture(k, p, x):
        x = x[48:56]
        y = torch.nn.functional.linear(x, t.get_submodule(k).weight.to(x.device))
        errors[k] = {}
        for name, state in d.items():
            scale = state[k + ".scales_f16"].to(x.device)
            lut = state.get(k + ".lut", default).to(x.device)
            w = expand(p.packed, scale, p.signs, lut, x.dtype)
            diff = torch.nn.functional.linear(x, w).float() - y.float()
            errors[k][name] = float(diff.square().sum(dtype=torch.double))

    with ExitStack() as hooks:
        for k, p in projections(m).items():
            hooks.enter_context(
                p.register_forward_pre_hook(lambda p, a, k=k: capture(k, p, a[0]))
            )
        m.model(ids, use_cache=False)
    check(len(errors) == 153, "coverage")
    total = {k: sum(row[k] for row in errors.values()) for k in d}
    print(tag, score, total)
    return dict(
        source=source,
        arm=tag,
        kl=score,
        sha256=sha(path(tag)),
        trace=trace,
        hyper_sse=total,
        by_projection=errors,
    )


if __name__ == "__main__":
    check(not (RES / "freeze.sha256").exists(), "frozen")
    run("ablation", diagnostic)
