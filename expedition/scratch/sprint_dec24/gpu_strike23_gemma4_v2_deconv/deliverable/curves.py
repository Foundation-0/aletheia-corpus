"""Stream one layer across all trajectories. Use the same B3 probe for each local residual."""

from engine import *
from lock import *
from test import dataset
from sweep import groups
from contextlib import ExitStack


def moments(x):
    x = x.float().flatten()
    x2 = x.square()
    return torch.stack(
        [x.new_tensor(x.numel(), dtype=torch.double)]
        + [v.sum(dtype=torch.double) for v in (x, x2, x * x2, x2.square())]
    )


def kurt(raw):
    n, s, s2, s3, s4 = raw.tolist()
    m = s / n
    v = s2 / n - m * m
    check(v > 0, "zero variance")
    return (s4 / n - 4 * m * s3 / n + 6 * m * m * s2 / n - 3 * m**4) / v**2


def run(cal, split, chunk="0"):
    sel = verify()
    windows = dataset()["eval"][split][8 * int(chunk) : 8 * int(chunk) + 8]
    tags = ["B3"] + [tag for tag in sel["tags"] if tag != "B3"]
    for tag in tags:
        check_state(sel, tag)
    states = {tag: slots(tag) for tag in tags}
    t, q = teacher().model, packed().model
    lut = torch.tensor(rt.GAUSSIAN, dtype=torch.float16, device="cuda")
    tails = {tag: [] for tag in tags}
    local = {tag: {} for tag in tags}
    drift = {tag: [] for tag in tags}
    act = {tag: {} for tag in tags + ["teacher"]}
    weight = {tag: {} for tag in act}
    kvs = []
    width = len(windows[0])
    # Bound device residency to 2,048 targets. Keep the cross-layer state on host.
    for j in range(0, len(windows), 2048 // width):
        ids, _ = batch(windows[j : j + 2048 // width])
        x, p = embed(q, ids)
        tx, tp = embed(t, ids)
        pos, pe = rope(t, x)
        kvs.append((pos, pe, KVSharingDict(), {tag: KVSharingDict() for tag in tags}))
        for core in (t, q):
            push(core.per_layer_model_projection)
            push(core.per_layer_projection_norm)
        key = "model.per_layer_model_projection"
        m = q.per_layer_model_projection
        w = t.per_layer_model_projection.weight
        target = F.linear(x, w)
        tp = t.project_per_layer_inputs(tx, tp)
        if not j:
            teacher_tails = []
        teacher_tails.append((tx.cpu(), tp.cpu()))

        def collect(tag, name, inp, wt):
            raw = moments(inp)
            act[tag][name] = act[tag].get(name, 0) + raw
            if not j:
                weight[tag][name] = kurt(moments(wt))

        def update(tag, name, mod):
            mod.scales.copy_(states[tag][name + ".scales_f16"])
            if mod.signs is not None:
                mod.levels = states[tag].get(name + ".lut", lut).cuda()

        def error(tag, name, out, ref):
            e = (out.float() - ref.float()).square().sum(dtype=torch.double)
            s, n = local[tag].get(name, (0, 0))
            local[tag][name] = (s + e, n + out.numel())

        if m.signs is not None:
            collect("teacher", key, tx, w)
        for tag in tags:
            update(tag, key, m)
            if m.signs is not None:
                collect(tag, key, x, m.rows(0, m.out_features, BF))
            error(tag, key, m(x), target)
            tails[tag].append((x.cpu(), q.project_per_layer_inputs(x, p).cpu()))
    del tx, tp, x, p, target
    for i, (tl, ql) in enumerate(zip(t.layers, q.layers, strict=True)):
        prefix = f"model.layers.{i}."
        push(tl)
        push(ql)
        names = [n for g in groups(i) for n in g]

        def forward(layer, x, p, kv, tag):
            with ExitStack() as hooks:
                ins = {}
                for name in names:
                    hooks.enter_context(
                        layer.get_submodule(name).register_forward_pre_hook(
                            lambda mod, args, n=name: ins.__setitem__(n, args[0])
                        )
                    )
                out = step(
                    layer,
                    i,
                    x.cuda(),
                    p[:, :, i : i + 1, :].cuda().expand(-1, -1, 42, -1),
                    kv,
                    pos,
                    pe,
                )
            for n in names:
                if ql.get_submodule(n).signs is not None:
                    mod = layer.get_submodule(n)
                    wt = (
                        mod.weight
                        if tag == "teacher"
                        else mod.rows(0, mod.out_features, BF)
                        if not j
                        else None
                    )
                    collect(tag, prefix + n, ins[n], wt)
            return out, ins

        for j, (pos, pe, tk, sk) in enumerate(kvs):
            tx, tp = teacher_tails[j]
            tx, _ins = forward(tl, tx, tp, tk, "teacher")
            teacher_tails[j] = (tx.cpu(), tp)
            del _ins
            den = tx.float().square().sum(dtype=torch.double)
            for tag in tags:
                for n in names:
                    update(tag, prefix + n, ql.get_submodule(n))
                x, p = tails[tag][j]
                out, ins = forward(ql, x, p, sk[tag], tag)
                if tag == "B3":
                    probe = ins
                    refs = {
                        n: F.linear(probe[n], tl.get_submodule(n).weight) for n in names
                    }
                for n in names:
                    error(tag, prefix + n, ql.get_submodule(n)(probe[n]), refs[n])
                tails[tag][j] = (out.cpu(), p)
                err = (out.float() - tx.float()).square().sum(dtype=torch.double)
                if not j:
                    drift[tag].append([0, 0])
                drift[tag][i][0] += float(err)
                drift[tag][i][1] += float(den)
            del probe, refs, ins
        pop(tl)
        pop(ql)
        print(split, i, round(torch.cuda.max_memory_allocated() / 2**20))
    result = {}
    for tag in tags + ["teacher"]:
        check(len(act[tag]) == len(weight[tag]) == 95, "kurtosis")
        row = dict(
            kurtosis={
                k: dict(activation=kurt(v), raw=v.tolist(), weight=weight[tag][k])
                for k, v in act[tag].items()
            }
        )
        if tag != "teacher":
            check(len(local[tag]) == 343, "local coverage")
            layers = []
            for i, (e, d) in enumerate(drift[tag]):
                pairs = [
                    pair
                    for n, pair in local[tag].items()
                    if n.startswith(f"model.layers.{i}.")
                ]
                check(len(pairs) == (9 if i < 24 else 7), "active")
                layers.append(
                    dict(
                        layer=i,
                        mse=float(sum(s for s, n in pairs)) / sum(n for s, n in pairs),
                        l2=e**0.5,
                        relative=(e / d) ** 0.5,
                    )
                )
            row.update(
                layers=layers,
                local_mse={k: float(v) / n for k, (v, n) in local[tag].items()},
            )
        result[tag] = row
    return result
