import math
import torch
from data import check


def metrics(logits, ref, y):
    obs = []
    for z, r, t in zip(
        logits.split(64), ref.split(64), y.flatten().split(64), strict=True
    ):
        a, b = z.cuda().float(), r.cuda().float()
        p, q = b.log_softmax(1), a.log_softmax(1)
        target = t.cuda()[:, None]
        diff = (q - p).gather(1, target).flatten()
        kl = (p.exp() * (p - q)).sum(1, dtype=torch.double)
        obs.append(
            torch.stack(
                [
                    -q.gather(1, target).flatten(),
                    kl,
                    p.argmax(1) == q.argmax(1),
                    -(q.exp() * q).sum(1, dtype=torch.double),
                    a.double().square().mean(1).sqrt(),
                    a.double().std(1, correction=0),
                    -diff - kl,
                    (q.exp() * a).sum(1) - a.gather(1, target).flatten(),
                ],
                1,
            ).cpu()
        )
    v = torch.cat(obs).reshape(*y.shape, -1)
    keys = [
        "nll",
        "kl",
        "agreement",
        "entropy",
        "rms",
        "std",
        "nll_residual",
        "nll_gain_slope",
    ]
    d = dict(zip(keys, v.mean((0, 1)).tolist()))
    d["ppl"] = math.exp(d["nll"])
    d["top1_pct"] = 100 * d.pop("agreement")
    d["windows"] = v.mean(1).tolist()
    return d


def gaps(d, t):
    delta = d["ppl"] - t["ppl"]
    d.update(ppl_gap=delta, abs_ppl_gap=abs(delta))


def audit(src, data, report, prior):
    from experiment import SPLITS, extract, release

    test = {k: data[k] for k in SPLITS}
    m, _ = src.load("bf16")
    _, refs = extract(m, test, True)
    del m
    release()
    m, _ = src.load("v4", True)
    hidden, _ = extract(m, test, False)
    w = head_weight(m)
    from lens import predict

    for k, y in test.items():
        ref = refs[k]
        t = metrics(ref, ref, y)
        a = metrics(predict(hidden[k], (), w), ref, y)
        gaps(a, t)
        old = prior["quality"][k]
        for key in ("nll", "ppl", "kl", "top1_pct"):
            check(a[key] == old["raw"][key], f"{k} {key} {a[key]} vs {old['raw'][key]}")
        report.setdefault("quality", {})[k] = {"teacher": t, "A": a}
        for arm, record in old.items():
            gaps(record, t)
        report.setdefault("historical", {})[k] = old
        print(k, t, a)


def head_weight(m):
    q, s, d, lut = m.lm_head.parts
    return torch.cat(
        [
            m.lm_head.expand(i, j, d, lut, torch.bfloat16)
            for i, j in zip(q.split(8192), s.split(8192), strict=True)
        ]
    )
