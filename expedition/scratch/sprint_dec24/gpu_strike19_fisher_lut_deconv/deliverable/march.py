"""Run the native 64-window forward. Only training slices enter the fits."""

import sys
from contextlib import ExitStack
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import torch

import ridge
from common import (
    RES,
    calibration,
    install,
    path,
    ref,
    run,
    save,
    slots,
    store,
    student,
    teacher,
    val,
)
from lut4 import NORM, check, fold_pair, groups
from preflight import sha


def rounded(a, proposal):
    gain = (proposal.double() - a.double()) / a.double().clamp_min(1.0e-30)
    return fold_pair(a, gain)[0]


def march(t, m, ids, mode="teacher", update=False, weights=None, centroid=False):
    # update=False keeps the entire previous pass frozen until the march ends.
    state = t.model.embed_tokens(ids.cpu()).cuda()
    base = slots("A")
    outputs = {NORM: base[NORM]}
    audit = {}
    targets = {}

    def block(i, kw):
        nonlocal state
        print(mode, "centroid" if centroid else "scale", i, flush=True)
        tl = t.model.layers[i].cuda()
        if mode == "teacher":
            with ExitStack() as hooks:
                for name, mod in tl.named_modules():
                    if isinstance(mod, torch.nn.Linear):

                        def save_target(m, a, y, n=name):
                            targets[n] = y[:48].cpu()

                        hooks.enter_context(mod.register_forward_hook(save_target))
                state = tl(state, **kw)
        tl.cpu()

    def fit(i, names, x):
        x = x[:48]
        results = []
        for n in names:
            k = f"model.layers.{i}.{n}"
            p = m.get_submodule(k)
            if mode == "teacher":
                y = targets.pop(n)
            else:
                w = t.get_submodule(k).weight.cuda()
                y = torch.nn.functional.linear(x, w)
            wt = weights[k] if weights else (None, None)
            if centroid:
                from centroids import normal

                outputs[k] = normal(p, x, y, *wt)
            else:
                results.append((k, p, ridge.fit(p, x, y, *wt)))
        if centroid:
            return
        score = sum(r[1] for k, p, r in results).sum(0)
        check(torch.isfinite(score).all(), "cv")
        j = int(score.argmin())
        for k, p, (d, s, b) in results:
            key = k + ".scales_f16"
            a = base[key].to(x.device)
            if update and torch.equal(p.scales, a):
                new = fold_pair(a, d[:, :, j])[0]
            else:
                new = rounded(
                    a, p.scales.double() * (1 + d[:, :, j].double().clamp(-0.25, 0.25))
                )
            outputs[key] = new.cpu()
            audit[k] = dict(
                index=j, cv=score.tolist(), changed=int((new != p.scales).sum())
            )
            if update:
                p.scales.copy_(new)

    with ExitStack() as hooks:
        for i, layer in enumerate(m.model.layers):
            hooks.enter_context(
                layer.register_forward_pre_hook(
                    lambda m, a, kw, i=i: block(i, kw), with_kwargs=True
                )
            )
            for names in groups(m.config.layer_types[i]):
                hooks.enter_context(
                    layer.get_submodule(names[0]).register_forward_pre_hook(
                        lambda m, a, i=i, n=names: fit(i, n, a[0])
                    )
                )
        m.model(ids, use_cache=False)
    check(not targets and len(outputs) == 154, "march coverage")
    return outputs, audit


def multi():
    _, ids = calibration()
    th = ref()
    t, m = teacher(), student()
    prev = slots("S1")
    records = {}
    for name in ("M2", "M3"):
        cv = {}
        for mode in ("teacher", "local"):
            install(m, prev)
            d, audit = march(t, m, ids, mode)
            install(m, d)
            cv[mode] = val(m, ids, th, 48)
            save(RES / (name + "_" + mode + ".json"), audit)
            store(name + "_" + mode, d)
            print(name, mode, cv[mode])
        choice = min(cv, key=cv.get)
        prev = slots(name + "_" + choice)
        store(name, prev)
        install(m, prev)
        records[name] = dict(
            hyper=cv,
            target=choice,
            selection=val(m, ids, th, 56),
            sha256=sha(path(name)),
        )
        print(records[name])
    return records


if __name__ == "__main__":
    run("multi", multi)
