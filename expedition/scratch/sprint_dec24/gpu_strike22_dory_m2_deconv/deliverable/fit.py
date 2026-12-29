"""One physical-layer sweep with a single scale set for all recurrent visits."""

from contextlib import ExitStack
from core import *
import ridge


def fold_pair(old, d):
    # Around a power of two the two sides can have different FP16 spacings.
    # Round the offset once on the coarser grid, inward at the 25% boundary.
    check(
        old.dtype == torch.float16 and torch.isfinite(old).all() and (old >= 0).all(),
        "base",
    )
    check(torch.isfinite(d).all(), "gain")
    a = old.double()
    target = a * d.double().clamp(-0.25, 0.25)
    _, exponent = torch.frexp(a + target.abs())
    unit = torch.exp2((exponent - 11).clamp_min(-24).double())
    # Near a binade boundary a is not necessarily on the coarser grid.
    # Round the upper endpoint, then mirror it onto the finer grid.
    hi = ((a + target.abs()) / unit).round() * unit
    hi = torch.minimum(hi, (a * 1.25 / unit).floor() * unit)
    hi = torch.maximum(hi, a).clamp_max(torch.finfo(old.dtype).max)
    shift = (hi - a) * target.sign()
    s, null = (a + shift).half(), (a - shift).half()
    check(torch.isfinite(s).all() and torch.isfinite(null).all(), "nonfinite")
    check(torch.equal(s.double() - a, a - null.double()), "inexact mirror")
    check(((s.double() - a).abs() <= a / 4).all(), "bounds")
    return s, null


def commit(a, current, d, gamma):
    raw = current.double() * (1 + gamma * d.double().clamp(-0.25, 0.25))
    return fold_pair(a, (raw - a.double()) / a.double().clamp_min(1e-30))[0]


def sweep(stage):
    sequential = stage != "jacobi"
    arms = {
        "jacobi": {"M2": 1.0, "J85": 0.85, "J90": 0.9},
        "gs90": {"G90": 0.9},
        "gs100": {"G100": 1.0},
    }[stage]
    check(not (RES / "freeze.sha256").exists(), "frozen")
    t0 = time.monotonic()
    model = rt.load_packed(V, "cuda")
    m = model.model
    base = Store(A)
    teacher_weights = Store(root)
    states = {k: {norm: m.norm_f.weight.detach().cpu()} for k in arms}
    audit = {}
    cond = m.loop_conditions(4)
    kwargs = [
        dict(cond=cond[p], loop_idx=p, num_loops=4, slot=p * 52) for p in range(4)
    ]
    prefix = m.embed_tokens(ids(train()[pins["fit"]])).cpu()

    def advance(i, visits):
        layer = m.layers[i]
        mods = {
            k: p
            for k, p in layer.mixer.named_children()
            if isinstance(p, rt.PackedLinear)
        }
        final = next(k for k in mods if k in ("out_proj", "down_proj", "o_proj"))
        groups = [[k for k in mods if k != final], [final]]
        collected = [
            torch.empty(
                (48, len(visits) * 256, mods[g[0]].in_features), dtype=torch.bfloat16
            )
            for g in groups
        ]

        def propagate():
            return [
                (torch.cat([layer(b.cuda(), **kw).cpu() for b in v.split(8)]), kw)
                for v, kw in visits
            ]

        def hook(j):
            def capture(p, args):
                n = counts[j]
                row = n % 6 * 8
                col = n // 6 * 256
                collected[j][row : row + 8, col : col + 256].copy_(args[0])
                counts[j] += 1

            return capture

        counts = [0, 0]
        with ExitStack() as stack:
            for j, g in enumerate(groups):
                stack.enter_context(mods[g[0]].register_forward_pre_hook(hook(j)))
            result = propagate()
        check(counts == [6 * len(visits)] * 2, "visits")
        pending = []
        for group, buf in zip(groups, collected):
            x = buf.cuda()
            batch = []
            for name in group:
                mod = mods[name]
                path = f"model.layers.{i}.mixer.{name}"
                check(mod.bias is None, "bias")
                # This is the only target used by the scale solver.
                target = F.linear(x, teacher_weights[path + ".weight"].cuda())
                d, sse, err = ridge.fit(mod, x, target)
                del target
                batch.append((path, mod, d, sse, err))
            loss = sum(v[3] for v in batch).sum(0)
            check(len(loss) == 12 and torch.isfinite(loss).all(), "grid")
            best = int(loss.argmin())
            for path, mod, d, sse, err in batch:
                key = path + ".scales_f16"
                a = base[key].cuda()
                audit[path] = dict(
                    index=best,
                    groups=a.shape[1],
                    visits=len(visits),
                    cv_sse=(sse.sum(0) + err.sum()).tolist(),
                    kind=m.config.layer_types[i],
                )
                for tag, gamma in arms.items():
                    new = commit(a, mod.scales, d[:, :, best], gamma)
                    states[tag][key] = new.cpu()
                    if sequential:
                        pending.append((mod, new))
            del x, batch, d
        if sequential:
            for mod, new in pending:
                mod.scales.copy_(new)
            result = propagate()
        print(
            stage,
            i,
            len(audit),
            round(time.monotonic() - t0, 2),
            round(torch.cuda.max_memory_allocated() / 2**20),
        )
        return result

    for i in range(14):
        prefix = advance(i, [(prefix, {})])[0][0]

    def cavity(collect):
        entries = [[] for _ in range(4)]
        outputs = []
        for b in prefix.split(8):
            h = state = b.cuda()
            for p in range(4):
                inp = state + h
                x = inp if p == 0 else m.loop_seam.entry(inp, h, cond[p])
                if collect:
                    entries[p].append(x.cpu())
                for layer in m.layers[14:38]:
                    x = layer(x, **kwargs[p])
                state = m.loop_seam.exit(
                    state, m.state_update(state, x, inp), cond[p], p
                )
            outputs.append(state.cpu())
        if collect:
            return [(torch.cat(v), kwargs[p]) for p, v in enumerate(entries)]
        return torch.cat(outputs)

    visits = cavity(True)
    for i in range(14, 38):
        visits = advance(i, visits)
    del visits
    tail = cavity(False)
    for i in range(38, 52):
        tail = advance(i, [(tail, dict(cond=cond[4]))])[0][0]
    if not sequential:
        actual = torch.cat(
            [
                m(input_ids=ids(b), num_loops=4)[0].cpu()
                for b in train()[pins["fit"]].split(8)
            ]
        )
        check(torch.equal(m.norm_f(tail.cuda()).cpu(), actual), "Jacobi replay")
    check(len(audit) == 231, "projections")
    hashes = {}
    for tag, state in states.items():
        f = WORK / (tag + ".safetensors")
        save_file(state, f)
        hashes[tag] = sha(f)
    return dict(grid=audit, arms=arms, hashes=hashes)
