"""Evaluate identical batches. All J80 readouts share one pre-norm trajectory."""

from reference_job import *
import math, hashlib


def scores(m, head, ref, h, y, width, stream):
    digest_all = hashlib.sha256()
    sums, entropies = [], []
    hashes = []
    for x, t, label in zip(h.split(128), ref.split(128), y.split(128), strict=True):
        z = capped(m.lm_head, x.cuda())
        check(torch.isfinite(z).all(), "nonfinite")
        raw = z.contiguous().cpu().view(torch.uint8).numpy()
        digest_all.update(raw)
        hashes.append(digest(raw))
        if stream is not None:
            stream.write(raw)
        r = capped(head, t.cuda())
        lp = r.float().log_softmax(-1)
        lq = z.float().log_softmax(-1)
        kl = (lp.exp() * (lp - lq)).sum(1, dtype=torch.float64)
        nll = -lq.gather(1, label.cuda()[:, None]).flatten()
        top = z.argmax(1) == r.argmax(1)
        entropy = -(lq.exp() * lq).sum(1, dtype=torch.float64)
        entropies.append(entropy)
        sums.append(torch.stack([kl, nll, top], 1))

    def row(s, e):
        kl, nll, top = s.mean(0).tolist()
        entropy = e.mean().item()
        return dict(
            kl=kl,
            nll=nll,
            entropy=entropy,
            ppl=math.exp(nll),
            top1_pct=100 * top,
            targets=len(s),
        )

    s = torch.cat(sums)
    e = torch.cat(entropies)
    check(torch.isfinite(s).all() and torch.isfinite(e).all(), "scores")
    return dict(
        **row(s, e),
        logit_sha256=digest_all.hexdigest(),
        windows=[
            row(w, v) for w, v in zip(s.split(width), e.split(width), strict=True)
        ],
        logit_sha256_128=hashes,
    )


def run(cal, domain):
    sel = verify()
    data = dict(eval=dataset()[domain])
    refname = "ref_" + domain
    check(sha(path(refname)) == record("reference_job")[domain], "teacher")
    refs = changes(refname)
    m = rt.load_packed(A, "cuda")
    head = teacher().lm_head.cuda()
    results = {}
    warm = {}
    tails = {}
    for tag in TAGS:
        check_state(sel, tag)
        state = slots(tag)
        if tag in sel["arms"]:
            m.model.norm.weight.copy_(state[NORM])
        else:
            apply(m, state)
        rows = {}
        for k in SPLITS:
            y = torch.tensor(data["eval"][k])
            if tag == J:
                taps = []
                hook = m.model.norm.register_forward_pre_hook(
                    lambda mod, args: taps.append(args[0].cpu())
                )
                h = hidden(m, data, k)
                hook.remove()
                tail = torch.cat([x.flatten(0, 1) for x in taps])[: len(h)]
                check(torch.equal(m.model.norm(tail.cuda()).cpu(), h), "exact tail")
                tails[k] = tail
            elif tag in sel["arms"]:
                h = m.model.norm(tails[k].cuda()).cpu()
            else:
                h = hidden(m, data, k)
            rows[k] = scores(m, head, refs[k], h, y.flatten(), y.size(1), None)
            if tag == sel["BEST"]:
                warm[k] = h
            print(domain, tag, k, rows[k]["kl"], rows[k]["ppl"])
        results[tag] = rows
    return dict(rows=results, warm=store("warm_" + domain, warm), freeze=sha(FREEZE))
