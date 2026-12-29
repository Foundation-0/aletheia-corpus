"""Follow all four visits at physical layer 38. Evaluate only after CV selection."""

import torch
from experiment import ids, SPLITS, check, read, release, HERE
from scoring import head_weight, metrics, gaps
from lens import extract, predict
from traces import get, trace, greedy


def compute_refs(src, data):
    weight = src.base["lm_head.weight"].cuda()
    return {
        k: torch.cat(
            [
                torch.nn.functional.linear(t.cuda(), weight).cpu()
                for t in get("hidden" + k, 8).flatten(0, 1).split(32)
            ]
        )
        for k in SPLITS
    }


def cavity(model, y, k):
    totals = torch.zeros(4, 2, dtype=torch.double, device="cuda")
    refs = (
        [b for a, b in trace(37)]
        if k == "cal"
        else [get("test" + k + str(p), 8) for p in range(4)]
    )

    def capture(layer, args, kw, h):
        p = kw["loop_idx"]
        t = refs[p][start : start + 8].cuda().double()
        totals[p, 0] += (h.double() - t).square().sum()
        totals[p, 1] += t.square().sum()

    with model.model.layers[37].register_forward_hook(capture, with_kwargs=True):
        for start in range(0, len(y), 8):
            model.model(input_ids=ids(y[start : start + 8]), num_loops=4)
    return (totals[:, 0] / totals[:, 1]).sqrt().tolist()


def score(model, data, refs, y, arm, report, teacher_seq, parent=None):
    info = report.setdefault("rmse", {})
    if parent is None:
        info[arm] = {
            k: cavity(model, y if k == "cal" else data[k], k) for k in ("cal", *SPLITS)
        }
    else:
        info[arm] = info[parent]
    hidden, _ = extract(model, {k: data[k] for k in SPLITS}, False)
    weight = head_weight(model)
    for k in SPLITS:
        q = report["quality"][k]
        m = metrics(predict(hidden[k], (), weight), refs[k], data[k])
        gaps(m, q["teacher"])
        if arm in ("A", "S14"):
            old = q["A"] if arm == "A" else read(HERE / "prior.json")["quality"][k]["3"]
            for field in ("ppl", "kl", "nll", "top1_pct"):
                check(
                    m[field] == old[field],
                    f"{arm} {k} {field}: {m[field]} vs {old[field]}",
                )
        q[arm] = m
        m["wins"] = sum(a[1] < b[1] for a, b in zip(m["windows"], q["A"]["windows"]))
        print(arm, k, m["ppl"], m["kl"], m["top1_pct"], m["wins"])
    del weight
    seq = greedy(model, data)
    for k, v in seq.items():
        eq = torch.tensor(v) == torch.tensor(teacher_seq[k])
        report.setdefault("greedy", {}).setdefault(arm, {})[k] = dict(
            tokens=v,
            exact=int(eq.all(1).sum()),
            matched=int(eq.sum()),
            total=eq.numel(),
        )


def original(src, data, y, report, out):
    from cascade import trace_teacher, sweep

    teacher, _ = src.load("bf16")
    train = data["cal_split"]
    history, _ = trace_teacher(teacher.model, ids(train))
    del teacher
    release()
    model, _ = src.load("v4", True)
    refs = compute_refs(src, data)
    seq = read(out / "trace.json")["greedy"]
    report["quality"] = read(out / "teacher.json")["quality"]
    if not (out / "fit.json").exists():
        score(model, data, refs, y, "A", report, seq)
    from data import save

    fit, _, hidden = sweep(src, model, ids(train), history, "3", report)
    save(out / "fit_small.json", fit)
    del hidden, _
    score(model, data, refs, y, "S14", report, seq)
