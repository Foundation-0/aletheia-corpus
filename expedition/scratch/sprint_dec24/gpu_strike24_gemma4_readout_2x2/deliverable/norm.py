"""Calibrate the final RMSNorm using the actual rounded, soft-capped head."""

from engine import *
import itertools


def proposals(g, h, m, hinge, w):
    for gamma in [0.0, 0.01, 0.05]:
        grad = g + gamma * hinge
        scalar = -grad.sum() / m.sum().clamp_min(1.0e-12)
        for step, penalty in itertools.product([0.5, 1.0, 1.5], [0.002, 0.02, 0.2]):
            s = (scalar * step).clamp(-0.1, 0.1)
            d = -(grad + s * m) / (h.clamp_min(0) + penalty)
            new = (
                w.float() * (1 + s + (d - d.mean()).clamp(-0.08, 0.08)).float()
            ).bfloat16()
            check(torch.isfinite(new).all(), "norm")
            yield dict(gamma=gamma, step=step, penalty=penalty), new


def refit(data, arm, fit):
    a = changes("norm_inputs")
    core = packed()
    norm = core.model.norm.cuda()
    head = core.lm_head
    push(head)
    norm.weight.copy_(slots(arm)[NORM])
    w0 = norm.weight
    teacher_head = teacher().lm_head.cuda()
    z = a["tail"].cuda()
    x = norm._norm(z.float()).flatten(0, 1)
    check(
        torch.equal((x * w0.float()).bfloat16(), norm(z).flatten(0, 1)), "norm rounding"
    )
    th = a["teacher"].cuda().flatten(0, 1)
    labels = torch.tensor(data["cal"], device="cuda").flatten()

    def batches(start, end):
        for i in range(256 * start, 256 * end, 64):
            sl = slice(i, i + 64)
            t = capped(teacher_head, th[sl]).float()
            yield (i - 256 * start) // 1024, x[sl], labels[sl], t, t.log_softmax(1)

    stats = torch.zeros(4, x.size(1), device="cuda", dtype=torch.float64)
    dense = torch.empty_like(teacher_head.weight)
    for j in range(0, len(dense), 4096):
        dense[j : j + 4096] = head.rows(j, j + 4096, BF)
    for _, u, y, t, lp in batches(0, 48):
        v = (u * w0.float()).bfloat16()
        raw = head(v)
        logits = (torch.tanh(raw / 30) * 30).float()
        deriv = 1 - (logits / 30).square()
        q = logits.softmax(1)
        r = (1 + fit) * q - lp.exp()
        r.scatter_add_(
            1, y[:, None], torch.full_like(y[:, None], -fit, dtype=torch.float)
        )
        r.mul_(deriv)
        tv, idx = t.topk(2, dim=1)
        d = logits.gather(1, idx)
        active = (d[:, 0] - d[:, 1] < (tv[:, 0] - tv[:, 1]).clamp(max=1)).float()
        dv = deriv.gather(1, idx)
        hinge = (
            dense[idx[:, 1]].float() * dv[:, 1:] - dense[idx[:, 0]].float() * dv[:, :1]
        ) * active[:, None]
        scale = raw.float() * deriv
        mu = q * deriv
        center = mu * (scale - (q * scale).sum(1, keepdim=True))
        g, h, b, m = [torch.zeros_like(u) for _ in range(4)]
        for j, weight in enumerate(dense.split(8192)):
            sl = slice(8192 * j, 8192 * (j + 1))
            wt = weight.float()
            g.addmm_(r[:, sl], wt)
            b.addmm_(mu[:, sl], wt)
            h.addmm_(mu[:, sl] * deriv[:, sl], wt.square())
            m.addmm_(center[:, sl], wt)
        v = v.float()
        stats += torch.stack(
            [g * v, (1 + fit) * (h - b.square()) * v.square(), (1 + fit) * m * v, hinge * v]
        ).sum(1, dtype=torch.float64) / (48 * 256)
    del dense
    candidates = list(proposals(*stats, w0))

    def score(items, start):
        sums = torch.zeros(len(items), 2, 2, dtype=torch.float64, device="cuda")
        for fold, u, y, _, lp in batches(start, start + 8):
            p = lp.exp()
            for j, (_, w) in enumerate(items):
                lq = capped(head, (u * w.float()).bfloat16()).float().log_softmax(1)
                sums[j, fold, 0] += (p * (lp - lq)).sum(dtype=torch.float64) / 1024
                sums[j, fold, 1] -= (
                    lq.gather(1, y[:, None]).sum(dtype=torch.float64) / 1024
                )
        return [
            dict(folds=folds, kl=kl, nll=nll, loss=kl + 0.05 * nll)
            for folds, (kl, nll) in zip(sums.tolist(), sums.mean(1).tolist())
        ]

    cv = score(candidates, 56)
    for entry, (params, _) in zip(cv, candidates):
        entry.update(params)
    if fit:
        check(cv == read(S23/'results/rank_norm.json')['result']['grid'], "exact grid replay")
    rows = {}
    def choose(name, metric, count):
        idx = min(range(count),key=lambda i:cv[i][metric])
        rows[name] = (idx, candidates[idx][1], cv[idx])

    if fit:
        choose('F05_R0','kl',27)
        choose('F05_R05','loss',27)
        check(rows['F05_R0'][0]==26 and rows['F05_R05'][0]==21, "ranking")
    else:
        choose('F0_R0','kl',9)
        choose('F0_R0_grid','kl',27)
        choose('F0_R05','loss',27)
        direction = -stats[0].sum() / stats[2].sum().clamp_min(1.e-12)
        scalars = []
        for step in (0.,.5,1.,1.5):
            alpha = (1+(direction*step).clamp(-.1,.1)).float()
            scalars.append((dict(alpha=alpha.item()),(w0.float()*alpha).bfloat16()))
        scalar_scores = score(scalars,56)
        for item,(params,_) in zip(scalar_scores,scalars):
            item.update(params)
        i = min(range(4),key=lambda i:scalar_scores[i]['kl'])
        rows['scalar'] = (i,scalars[i][1],scalar_scores[i])
    selection = score([(None,row[1]) for row in rows.values()],48)
    results = {}
    for (name,(idx,w,hyper)),sel in zip(rows.items(),selection,strict=True):
        state = slots(arm)
        state[NORM] = w.cpu()
        if name == 'F05_R05':
            old = slots('plus_R')
            check(all(torch.equal(v,old[k]) for k,v in state.items()),'plus_R')
            check(sel['kl']==read(S23/'results/selection.json')['selection']['plus_R']['kl'],'selection replay')
        results[name] = dict(index=idx,hyper=hyper,selection=sel,mean_kl=(hyper['kl']+sel['kl'])/2,
                             norm_sha256=hash_tensor(w),sha256=store(name,state))
        print(name,idx,hyper['kl'],sel['kl'])
    return dict(grid=cv,scalar=[] if fit else scalar_scores,arms=results)

def run(cal):
    check(hash_tensor(changes('norm_inputs')['teacher']) ==
          '72dbd50b28b072ffb9b464ce8ababa0fe6fe77f11067950c62931b5fb9ac1a3e','teacher')
    fits = [refit(dict(cal=cal), 'J_local_80',f) for f in (.05,0.)]
    arms = fits[0]['arms'] | fits[1]['arms']
    eligible = ['F0_R0','F0_R0_grid','F05_R0','scalar']
    best = min(eligible,key=lambda k:arms[k]['mean_kl'])
    print("BEST_KL",best)
    return dict(f05=fits[0]['grid'],f0=fits[1]['grid'],scalar_grid=fits[1]['scalar'],arms=arms,BEST_KL=best)
