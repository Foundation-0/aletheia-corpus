from engine import *
import ridge
from contextlib import ExitStack


def groups(i):
    return [
        ["self_attn.q_proj"]
        + (["self_attn.k_proj", "self_attn.v_proj"] if i < 24 else []),
        ["self_attn.o_proj"],
        ["mlp.gate_proj", "mlp.up_proj"],
        ["mlp.down_proj"],
        ["per_layer_input_gate"],
        ["per_layer_projection"],
    ]


def run(cal, mode, *args):
    centroid = mode == "books"
    gs = mode.startswith("GS")
    dc = mode == "J_dc"
    parent = "B3"
    if centroid or mode.startswith("LUT"):
        from levels import source, books

        parent = source()
    state = slots(parent)
    if mode.startswith("LUT_") and mode != "LUT_fixed":
        state.update(books(mode, args[0]))
    if gs:
        settings = {mode: int(mode.split("_")[-1]) / 100}
    elif mode.startswith("LUT"):
        settings = {"_".join([mode, *args]): 1.0}
    else:
        settings = {mode + "_" + str(g): g / 100 for g in (100, 90, 80)}
    outputs = {
        k: {NORM: state[NORM], **{n: v for n, v in state.items() if n.endswith(".lut")}}
        for k in settings
    }
    ids, _ = batch(cal[:48])
    t, q = teacher().model, packed().model
    apply_root = lambda core, key: core.get_submodule(key[6:])
    for k, v in state.items():
        if k.endswith(".lut"):
            apply_root(q, k[:-4]).levels = v
        elif k != NORM:
            apply_root(q, k.removesuffix(".scales_f16")).scales.copy_(v)
    x, p = embed(q, ids)
    pos, pe = rope(t, x)
    kv, tk = KVSharingDict(), KVSharingDict()
    targets, trace, stats = {}, {}, {}
    if dc:
        tx, tp = embed(t, ids)

    def fit(names, x):
        trials = []
        for n in names:
            mod = q.get_submodule(n)
            if centroid and mod.signs is None:
                continue
            y = targets.pop(n) if dc else F.linear(x, t.get_submodule(n).weight).cpu()
            if centroid:
                from levels import normal

                stats["model." + n] = normal(mod, x, y)
            else:
                trials.append((n, mod, *ridge.fit(mod, x, y)))
        if centroid:
            return
        cost = sum(v[3] for v in trials).sum(0)
        check(len(cost) == 12 and torch.isfinite(cost).all(), "ridge")
        j = int(cost.argmin())
        for n, m, d, s, e in trials:
            key = "model." + n
            check(key not in trace, "repeated commit")
            trace[key] = dict(index=j, sse=(s.sum(0) + e.sum()).tolist())
            for tag, gamma in settings.items():
                new = (
                    m.scales.float() * (1 + gamma * d[:, :, j].clamp(-0.25, 0.25))
                ).half()
                check(torch.isfinite(new).all(), n)
                outputs[tag][key + ".scales_f16"] = new.cpu()
                if gs:
                    m.scales.copy_(new)

    name = "per_layer_model_projection"
    for core in (t, q):
        push(core.per_layer_model_projection)
        push(core.per_layer_projection_norm)
    if dc:
        targets[name] = t.per_layer_model_projection(tx).cpu()
        tp = t.project_per_layer_inputs(tx, tp)
    fit([name], x)
    p = q.project_per_layer_inputs(x, p)
    for i, (tl, ql) in enumerate(zip(t.layers, q.layers, strict=True)):
        prefix = f"layers.{i}."
        push(tl)
        if dc:
            with ExitStack() as ctx:
                for group in groups(i):
                    for n in group:
                        ctx.enter_context(
                            tl.get_submodule(n).register_forward_hook(
                                lambda m, a, y, key=prefix + n: targets.__setitem__(
                                    key, y.cpu()
                                )
                            )
                        )
                tx = step(tl, i, tx, tp, tk, pos, pe)
        push(ql)
        inputs = {}
        with ExitStack() as ctx:
            for group in groups(i):
                ctx.enter_context(
                    ql.get_submodule(group[0]).register_forward_pre_hook(
                        lambda m, a, key=group[0]: inputs.__setitem__(key, a[0])
                    )
                )
            probe = KVSharingDict() if gs and i in (22, 23) else kv
            out = step(ql, i, x, p, probe, pos, pe)
        for group in groups(i):
            fit([prefix + n for n in group], inputs.pop(group[0]))
        x = step(ql, i, x, p, kv, pos, pe) if gs else out
        check(not inputs and not targets and torch.isfinite(x).all(), "trajectory")
        pop(tl)
        pop(ql)
        print(
            mode,
            i,
            len(trace),
            len(stats),
            round(torch.cuda.max_memory_allocated() / 2**20),
        )
    if centroid:
        check(len(stats) == 95, "codebooks")
        return dict(
            parent=parent,
            stats={k: [h.tolist(), b.tolist()] for k, (h, b) in stats.items()},
        )
    check(set(trace) == set(inventory()["projections"]), "coverage")
    return dict(
        parent=parent,
        hashes={tag: store(tag, d) for tag, d in outputs.items()},
        grid=trace,
    )
