"""Physical-layer fit and a single joint sweep over the four recurrent visits."""

import time, statistics
from contextlib import ExitStack
import torch
import torch.nn.functional as F
from meter import aggregate
from experiment import (
    read,
    save,
    check,
    release,
    extract,
    evaluate,
    verify_baseline,
    ids,
    SPLITS,
    branch,
    estimate,
    projection,
)
from packing import Linear
from ridge import fold, shuffled, multiband, GRID
from timing import trial


def trace_teacher(model, cal):
    trace = [[] for _ in model.layers]

    def capture(layer, args, y):
        trace[layer.layer_idx].append((args[0].cpu(), y.cpu()))

    with ExitStack() as stack:
        for layer in model.layers:
            stack.enter_context(layer.register_forward_hook(capture))
        target = model(input_ids=cal, num_loops=4)[0].cpu()
    check([len(t) for t in trace] == [1] * 14 + [4] * 24 + [1] * 14, "teacher visits")
    return trace, target


def projectors(model):
    return {
        name: m
        for name, m in model.named_modules()
        if isinstance(m, Linear) and ".mixer." in name
    }


def snapshot(model):
    return {
        name: m.parts[1].cpu() for name, m in projectors(model).items()
    }, model.model.norm_f.weight.cpu()


def restore(model, state):
    scales, norm = state
    mods = projectors(model)
    check(mods.keys() == scales.keys() and len(mods) == 231, "projection inventory")
    for key, m in mods.items():
        m.parts[1].copy_(scales[key])
    model.model.norm_f.weight.copy_(norm)


def prepared(layer, x, kw):
    h = layer.norm(x)
    if kw.get("cond") is None:
        return h, None
    return layer.loop_conditioning.modulate(h, kw["cond"])


def cat(items):
    return torch.cat(items, dim=1) if len(items) > 1 else items[0]


def fit_one(mod, x, target, gate, multi):
    s = mod.parts[1]
    check(mod.bias is None and s.is_cuda, "projection")
    if multi:
        gain, detail = multiband(mod, x, target, gate)
    else:
        y = mod(x)
        if gate is not None:
            y = y * gate.repeat_interleave(256, dim=0)
        gain = estimate(y, target)[1][:, None].expand_as(s).clamp(0.75, 1.25)
        detail = {}
    updated = fold(s, gain)
    detail.update(
        groups=s.size(1),
        rows=len(s),
        changed=(s != updated).sum().item(),
        rms_delta=(gain - 1).square().mean().sqrt().item(),
    )
    s.copy_(updated)
    return (gain - 1).cpu() if multi else None, detail


def orthogonal(q, t):
    # Keep the original, uncorrected error denominator for the paired comparison.
    q, t = q.double(), t.double()
    qq = (q * q).sum((0, 1))
    qt = (q * t).sum((0, 1))
    tt = (t * t).sum((0, 1))
    return (tt - qt.square() / qq.clamp_min(1e-30)).clamp_min(0), (q - t).square().sum(
        (0, 1)
    )


def fit_layer(src, layer, visits, teacher, multi, audit, deltas, local):
    i = layer.layer_idx
    prefix = f"model.layers.{i}.mixer."
    teacher = teacher[: len(visits)]
    xs, kwargs = zip(*visits)
    txs = [a.cuda() for a, b in teacher]
    if multi:
        t = teacher[0][1].cuda().float() - txs[0].float()
        orth, err = orthogonal(branch(layer, txs[0], kwargs[0]), t)
    pre = [prepared(layer, x, k) for x, k in visits]
    x = cat([a for a, b in pre])
    tx = cat([prepared(layer, v, k)[0] for v, k in zip(txs, kwargs)])
    output = projection(layer)
    for name, mod in layer.mixer.named_children():
        if not isinstance(mod, Linear) or mod is output:
            continue
        path = prefix + name
        # The teacher and student share norm and loop-conditioning parameters.
        y = F.linear(tx, src.base[path + ".weight"].cuda())
        deltas[path], audit[path] = fit_one(mod, x, y, None, multi)
        del y
    del x, tx, pre
    # Recompute the actual inputs to the last linear after all earlier folds.
    captured = []

    def capture(mod, args):
        captured.append(args[0])

    with output.register_forward_pre_hook(capture):
        for v, k in visits:
            branch(layer, v, k)
    x = cat(captured)
    captured.clear()
    target = cat([b.cuda().float() - v.float() for v, (_, b) in zip(xs, teacher)])
    gate = None
    if kwargs[0].get("cond") is not None:
        gate = torch.stack(
            [1 + layer.loop_conditioning.gate_head(k["cond"]) for k in kwargs]
        )
    path = prefix + next(n for n, m in layer.mixer.named_children() if m is output)
    deltas[path], audit[path] = fit_one(output, x, target, gate, multi)
    del x, target
    if multi:
        remaining, _ = orthogonal(branch(layer, txs[0], kwargs[0]), t)
        valid = (orth > 0) & (err > 0)
        local.append(torch.stack([orth[valid], remaining[valid], err[valid]]).cpu())
        audit[path]["orthogonal_sse"] = [orth.sum().item(), remaining.sum().item()]
    print(
        "layer",
        i + 1,
        "visits",
        len(visits),
        "time",
        round(time.monotonic(), 2),
        flush=True,
    )


def sweep(src, model, cal, trace, arm, report):
    m = model.model
    audit, deltas, local = {}, {}, []
    multi = arm == "3"

    # Seed each loop entry by replaying the untouched cavity after prefix fitting.
    # March all four states together, then replay the updated cavity before the tail.
    def before(layer, args, kw):
        i = layer.layer_idx
        if 14 <= i < 38:
            if arm != "1" or kw["loop_idx"] != 0:
                return
        if arm != "1" and (i < 14) != seeding:
            return
        fit_layer(src, layer, [(args[0], kw)], trace[i], multi, audit, deltas, local)

    def forward():
        with ExitStack() as stack:
            for layer in m.layers:
                stack.enter_context(
                    layer.register_forward_pre_hook(before, with_kwargs=True)
                )
            return m(input_ids=cal, num_loops=4)[0]

    seeding = True
    if arm != "1":
        visits = []

        def entry(layer, args, kw):
            visits.append((args[0], kw))

        with m.layers[14].register_forward_pre_hook(entry, with_kwargs=True):
            forward()
        check(len(visits) == 4, "cavity entries")
        for i in range(14, 38):
            layer = m.layers[i]
            fit_layer(src, layer, visits, trace[i], multi, audit, deltas, local)
            visits = [(layer(x, **k), k) for x, k in visits]
        del visits
        seeding = False
    hidden = forward()
    check(len(audit) == 231, "missing projections")
    if multi:
        q, r, e = torch.cat(local, dim=1)
        report["local"] = dict(
            rows=len(q),
            median_before=(q / e).quantile(0.5).item(),
            median_after=(r / e).quantile(0.5).item(),
            pooled_removed=(1 - r.sum() / q.sum()).item(),
        )
        print(report["local"])
    return audit, deltas, hidden


def trajectory(model, cal, trace):
    stats = []

    def capture(layer, args, kw, y):
        i = layer.layer_idx
        p = kw.get("loop_idx", 0)
        t = trace[i][p][1].cuda().float()
        stats.append(
            [
                i + 1,
                p + 1,
                ((y.float() - t).square().sum() / t.square().sum()).sqrt().item(),
            ]
        )

    with ExitStack() as stack:
        for layer in model.model.layers:
            stack.enter_context(layer.register_forward_hook(capture, with_kwargs=True))
        model.model(input_ids=cal, num_loops=4)
    check(len(stats) == 124, "trajectory")
    return stats


def null(model, base, deltas, norm):
    rng = torch.Generator().manual_seed(14005)
    for path, mod in sorted(projectors(model).items()):
        mod.parts[1].copy_(fold(base[0][path], 1 + shuffled(deltas[path], rng)))
    model.model.norm_f.weight.copy_(norm)


def layout(src, state):
    original = src.release
    updates = {p + ".scales_f16": s for p, s in state[0].items()}
    updates["model.norm_f.weight"] = state[1]
    for key, t in updates.items():
        s = original[key]
        check(s.shape == t.shape and s.dtype == t.dtype, key)
    return dict(
        extra_bytes=0,
        updated_slots=len(updates),
        scale_elements=sum(s.numel() for s in state[0].values()),
    )


def train(src, data, report, out):
    teacher, _ = src.load("bf16")
    trace, target = trace_teacher(teacher.model, ids(data["cal_split"]))
    _, refs = extract(teacher, {k: data[k] for k in SPLITS}, True)
    del teacher
    release()
    model, _ = src.load("v4", True)
    cal = ids(data["cal_split"])
    base = snapshot(model)
    report["trajectory"] = {"raw": trajectory(model, cal, trace)}
    report["grid"] = GRID
    for arm in ["1", "2", "3"]:
        print("starting", arm)
        restore(model, base)
        audit, deltas, h = sweep(src, model, cal, trace, arm, report)
        save(out / f"fit_{arm}.json", audit)
        report["trajectory"][arm] = trajectory(model, cal, trace)
        evaluate(model, data, refs, report, arm)
        save(out / "progress.json", report)
    # Multiplication only, in the stored BF16 norm parameter.
    w = model.model.norm_f.weight
    gain = estimate(h, target.cuda())[1].clamp(0.75, 1.25)
    w.copy_((w.float() * gain).to(w.dtype))
    report["changed_norm"] = (w.cpu() != base[1]).sum().item()
    evaluate(model, data, refs, report, "4")
    best = report["best"] = min(
        ("3", "4"), key=lambda a: report["quality"]["eval_ood"][a]["kl"]
    )
    if best == "3":
        w.copy_(base[1])
    state = snapshot(model)
    report["layout_check"] = layout(src, state)
    null(model, base, deltas, state[1])
    report["permutations_checked"] = len(deltas)
    evaluate(model, data, refs, report, "5")
    save(out / "progress.json", report)
    return state


def memory_roundtrip(src, data, state):
    """Serialize only the replacements, in RAM. Compare against a fresh base."""
    from safetensors.torch import save as encode, load as decode
    from lens import project

    updates = {p + ".scales_f16": s for p, s in state[0].items()}
    updates["model.norm_f.weight"] = state[1]
    copied = decode(encode(updates))
    check(
        copied.keys() == updates.keys()
        and all(
            torch.equal(v.view(torch.uint8), copied[k].view(torch.uint8))
            for k, v in updates.items()
        ),
        "roundtrip bytes",
    )
    restored = (
        {p: copied[p + ".scales_f16"] for p in state[0]},
        copied["model.norm_f.weight"],
    )
    test = {k: data[k] for k in SPLITS[:2]}

    def hidden(weights):
        m, _ = src.load("v4", True)
        restore(m, weights)
        return extract(m, test, False)[0]

    first = hidden(state)
    release()
    m, _ = src.load("v4", True)
    restore(m, restored)
    second = extract(m, test, False)[0]
    q, s, d, lut = m.lm_head.parts
    w = torch.cat(
        [
            m.lm_head.expand(i, j, d, lut, torch.bfloat16)
            for i, j in zip(q.split(8192), s.split(8192), strict=True)
        ]
    )
    differences = {}
    for k in test:
        diff = []
        for a, b in zip(first[k].split(32), second[k].split(32), strict=True):
            x, y = project(a.cuda(), w), project(b.cuda(), w)
            check(torch.equal(x.view(torch.uint8), y.view(torch.uint8)), "logit bits")
            diff.append((x.float() - y.float()).abs().max())
        differences[k] = torch.stack(diff).max().item()
    print("RAM reload", differences)
    return dict(storage="RAM", tensors=len(copied), max_logit_diff=differences)


def run(src, data, report, out, sampler):
    ref = read(out / "baseline.json")
    verify_baseline(ref)
    check(ref["sources"] == report["sources"], "source drift")
    report["quality"] = ref["quality"]
    state = train(src, data, report, out)
    release()
    report["memory_roundtrip"] = memory_roundtrip(src, data, state)
    release()
    best = report["best"]
    timed = []
    for rep in range(4):
        for arm in ("raw", best) if rep % 2 == 0 else (best, "raw"):
            prompt = F.pad(data["eval_in"][rep : rep + 1, :32], (1, 0), value=1).cuda()
            timed.append(
                trial(
                    src,
                    sampler,
                    prompt,
                    arm,
                    rep,
                    None if arm == "raw" else lambda model: restore(model, state),
                )
            )
            del prompt
            release()
    by_arm = {arm: [v for v in timed if v["arm"] == arm] for arm in ("raw", best)}
    pairs = [
        100 * (b["event_tps"] / a["event_tps"] - 1)
        for a, b in zip(by_arm["raw"], by_arm[best])
    ]
    report.update(
        timed=timed,
        by_arm={k: aggregate(v) for k, v in by_arm.items()},
        deltas_pct=pairs,
        paired_median_pct=statistics.median(pairs),
    )
    (out / "progress.json").unlink()
