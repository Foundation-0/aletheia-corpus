from engine import *
from families import *
from math import exp


def trajectory(m, ids):
    c = m.model
    x, p = embed(c, ids)
    pos, pe = rope(c, x)
    push(c.per_layer_model_projection)
    push(c.per_layer_projection_norm)
    p = c.project_per_layer_inputs(x, p)
    kv = KVSharingDict()
    for i, layer in enumerate(c.layers):
        push(layer)
        x = step(layer, i, x, p, kv, pos, pe)
        pop(layer)
    return x.cpu()


def compare(m, th, tail, labels):
    push(m.lm_head)
    push(m.model.norm)
    h = m.model.norm(tail.cuda()).flatten(0, 1)
    head = teacher().lm_head.cuda()
    sums = torch.zeros(2, 2, dtype=torch.float64, device="cuda")
    for j, (t, x, y) in enumerate(
        zip(
            th.flatten(0, 1).split(64),
            h.split(64),
            labels.flatten().split(64),
            strict=True,
        )
    ):
        lp = capped(head, t.cuda()).float().log_softmax(1)
        lq = capped(m.lm_head, x).float().log_softmax(1)
        sums[j // 16, 0] += (lp.exp() * (lp - lq)).sum(dtype=torch.float64) / 1024
        sums[j // 16, 1] -= (
            lq.gather(1, y.cuda()[:, None]).sum(dtype=torch.float64) / 1024
        )
    kl, nll = sums.mean(0).tolist()
    return dict(kl=kl, nll=nll, ppl=exp(nll), loss=kl + 0.05 * nll, folds=sums.tolist())


def run(cal, kind):
    ids, y = batch(cal)
    if kind == "norm":
        import norm

        parent = selection()[0]
        m = packed()
        apply(m, slots(parent))
        tail = trajectory(m, ids)
        store("norm_inputs", {"teacher": changes("hyper_ref")["teacher"], "tail": tail})
        del m
        return norm.refit(dict(cal=cal), parent)
    if kind == "scales":
        t = teacher()
        tx = trajectory(t, ids)
        th = t.model.norm.cuda()(tx.cuda()).cpu()
        check(
            hash_tensor(th)
            == "72dbd50b28b072ffb9b464ce8ababa0fe6fe77f11067950c62931b5fb9ac1a3e",
            "teacher trajectory",
        )
        store("hyper_ref", {"teacher": th})
        del t
    th = changes("hyper_ref")["teacher"]
    tags = {
        "scales": ["A", "B3"] + flat(SCALE),
        "tables": flat(LUT),
        "final": ["plus_R"],
    }
    if kind == "select":
        tags[kind] = ["A", "B3"] + list(choices().values())
    result = {}
    for tag in tags[kind]:
        m = packed()
        apply(m, slots(tag))
        tail = trajectory(m, ids)
        if tag == "B3":
            check(
                hash_tensor(tail)
                == "48f8c32d357381da0296c2f8e483e82dd585600599678f3a3ed163a845869abf",
                "B3 trajectory",
            )
        for name, start in [("hyper", 56), ("selection", 48)]:
            if kind != "final" and (kind == "select") != (name == "selection"):
                continue
            s = slice(start, start + 8)
            score = compare(m, th[s], tail[s], y[s])
            print(name, tag, score)
            if tag == "B3" and name == "hyper":
                check(score["kl"] == 0.04411234635470919, "B3 hyper replay")
            result.setdefault(name, {})[tag] = score
        del m
    return result
