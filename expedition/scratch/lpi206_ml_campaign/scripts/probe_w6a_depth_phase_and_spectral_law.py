"""W6-A. CPU-only paired depth and optimizer experiments derived from W5-A."""
import hashlib
import json
import math
import os
from pathlib import Path
import statistics
import sys
from concurrent.futures import ProcessPoolExecutor
import multiprocessing as mp

if (os.getenv("CUDA_VISIBLE_DEVICES") != "" or os.getenv("HF_HUB_OFFLINE") != "1"
        or os.getenv("ALETHEIA_RESOURCE_GUARD_ACTIVE") != "1"):
    raise RuntimeError("Run CPU-only and offline inside host_resource_guard.")
for key in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[key] = "1"

import torch
from torch import nn
from torch.nn import functional as F

torch.set_num_threads(1)
torch.use_deterministic_algorithms(True)
D, H, T = 64, 4, 23
STEPS, BATCH, WORKERS = 200, 16, 8
CHECKPOINTS = (0, STEPS // 5, STEPS // 2, STEPS)
BODY_LR, MU_LR, SGD_LR, AUX_LR = .003, .022, .75, .007
ANGLE, END_RMS = .055, .06


def check(ok, message):
    if not ok:
        raise ValueError(message)


def encode(ids):
    # Position tags are part of the language. Two independent bit planes.
    i = torch.arange(8)
    x = (ids[..., None] >> (2 * i)) & 3
    return torch.cat((4 * i + x, 32 + 2 * i.flip(0) + (x >> 1).flip(-1),
                      48 + 2 * i + (x & 1)), dim=-1)


def data(seed):
    deck = torch.randperm(65536, generator=torch.Generator().manual_seed(51234))
    pool = deck[512:]
    order = torch.randperm(len(pool), generator=torch.Generator().manual_seed(701 + seed))
    train = pool[order[:STEPS * BATCH]].view(STEPS, BATCH)
    val = deck[:256]
    check(not torch.isin(train, val).any(), "validation leakage")
    return encode(train), encode(val)


def rms():
    return nn.RMSNorm(D, eps=1e-6)


def linear(a=D, b=D):
    layer = nn.Linear(a, b, bias=False)
    nn.init.normal_(layer.weight, std=0.02)
    return layer


class Block(nn.Module):
    def __init__(self):
        super().__init__()
        self.pre, self.mid = rms(), rms()
        self.q, self.k, self.v, self.o = (linear() for _ in range(4))
        self.up, self.down = linear(D, 192), linear(192, D)

    def forward(self, x, rope, records=None, scale=1.):
        z = self.pre(x)
        q, k, v = (proj(z).view(len(x), T, H, 16).transpose(1, 2)
                   for proj in (self.q, self.k, self.v))

        def rotate(a):
            left, right = a.chunk(2, dim=-1)
            return a * rope[0] + torch.cat((-right, left), -1) * rope[1]

        heads = F.scaled_dot_product_attention(rotate(q), rotate(k), v, is_causal=True)
        a = self.o(heads.transpose(1, 2).reshape_as(x))
        if scale != 1.:
            a = a * scale
        y = x + a
        b = self.down(F.gelu(self.up(self.mid(y))))
        if scale != 1.:
            b = b * scale
        out = y + b
        if records is not None:
            records.append((x, a, b, out))
        return out


class Model(nn.Module):
    def __init__(self, depth):
        super().__init__()
        self.emb = nn.Embedding(64, D)
        nn.init.normal_(self.emb.weight, std=0.02)
        with torch.no_grad():
            self.emb.weight.copy_(8 * F.normalize(self.emb.weight))
        self.blocks = nn.ModuleList(Block() for _ in range(4))
        self.final, self.head = rms(), linear()
        # Draw the W5-A head in the same RNG slot at every depth.
        if depth < 4:
            self.blocks = self.blocks[:depth]
        else:
            self.blocks.extend(Block() for _ in range(depth - 4))
        phase = torch.outer(torch.arange(T), 10000.0 ** (-torch.arange(8) / 8)).repeat(1, 2)
        self.rope = phase.cos(), phase.sin()

    def forward(self, tokens, scale, records=None):
        x = self.emb(tokens)
        for block in self.blocks:
            x = block(x, self.rope, records, scale)
        return self.head(self.final(x))


def loss(logits, seq):
    return F.cross_entropy(logits.flatten(0, 1), seq[:, 1:].reshape(-1))


def digest(tensors):
    h = hashlib.sha256()
    for t in tensors:
        h.update(t.detach().contiguous().numpy().tobytes())
    return h.hexdigest()


def schedule(t):
    return min(1., t / 15, .1 + (STEPS - t) / (.35 * STEPS))


def polar(x):
    tall = x.size(-2) > x.size(-1)
    if tall:
        x = x.mT
    x = x / (x.norm(dim=(-2, -1), keepdim=True) + 1e-7)
    for _ in range(5):
        gram = x @ x.mT
        x = 3.4445 * x + (-4.775 * gram + 2.0315 * (gram @ gram)) @ x
    return x.mT if tall else x


def unit(x):
    return x / x.norm(dim=(-2, -1), keepdim=True)


class Trainer:
    def __init__(self, net, arm):
        self.arm = arm
        aux, groups = [], {}
        for name, p in net.named_parameters():
            if name.startswith("blocks.") and p.ndim == 2:
                groups.setdefault(p.shape, []).append(p)
            else:
                aux.append(p)
        check([len(g) for g in groups.values()] == [4*len(net.blocks), len(net.blocks),
                                                    len(net.blocks)], "matrix partition")
        adam = [dict(params=aux, peak=AUX_LR)]
        self.manual = []
        for params in groups.values():
            if arm == "A":
                adam.append(dict(params=params, peak=BODY_LR))
            else:
                w = torch.stack(params).detach()
                self.manual.append((params, torch.zeros_like(w), torch.zeros_like(w),
                                    w.norm(dim=(-2, -1), keepdim=True)))
        self.opt = torch.optim.AdamW(adam, betas=(.9, .95), weight_decay=.01, fused=True)
        self.ov = [p for b in net.blocks for p in (b.o.weight, b.v.weight)]
        self.steps = []

    @torch.no_grad()
    def step(self, t):
        f = schedule(t)
        old = torch.stack(self.ov)
        for group in self.opt.param_groups:
            group["lr"] = f * group["peak"]
        self.opt.step()
        for params, momentum, var, initial in self.manual:
            g = torch.stack([p.grad for p in params])
            if self.arm in ("Ac", "Ec"):
                momentum.lerp_(g, .1)
                d = momentum / (1 - .9**t)
                if self.arm == "Ac":
                    var.mul_(.95).addcmul_(g, g, value=.05)
                    d = d / ((var / (1 - .95**t)).sqrt() + 1e-8)
            else:
                momentum.mul_(.95).add_(g)
                d = g.add(momentum, alpha=.95)
                if self.arm.startswith("M"):
                    d = polar(d)
            rows, cols = g.shape[-2:]
            if self.arm.endswith("c"):
                # Identical radial schedule and geodesic angle for each body matrix.
                u = unit(torch.stack(params))
                tangent = unit(d - (u * d).sum((-2, -1), keepdim=True) * u)
                radius = initial.lerp(torch.full_like(initial, END_RMS * math.sqrt(rows*cols)),
                                      min(1., 2*t/STEPS))
                w = radius * (math.cos(f*ANGLE) * u - math.sin(f*ANGLE) * tangent)
                torch._foreach_copy_(params, w.unbind())
            else:
                mu = self.arm == "M"
                rate = MU_LR * math.sqrt(max(1, rows/cols)) if mu else SGD_LR
                torch._foreach_mul_(params, 1 - f * .01 * (MU_LR if mu else BODY_LR))
                torch._foreach_add_(params, d.unbind(), alpha=-f * rate)
        self.steps.append((torch.stack(self.ov) - old).norm(dim=(-2, -1)).tolist())


def mean_rows(rows):
    return {k: statistics.mean(r[k] for r in rows if r[k] is not None)
            if any(r[k] is not None for r in rows) else None for k in rows[0]}


def eig_stats(eig):
    re, im = eig.real.abs(), eig.imag.abs()
    r, j = float(re.max()), float(im.max())
    mr, mj = float(re.quantile(.5)), float(im.quantile(.5))
    return dict(re=r, im=j, re_im=r/j if j else None, median_re=mr, median_im=mj,
                median_ratio=mr/mj if mj else None, n_real=int((im == 0).sum()),
                real_leader=float(im[re.argmax()] == 0), lead_signed=float(eig.real[re.argmax()]))


def sv_stats(s):
    p = s / s.sum()
    return dict(r_eff=float((-p * p.log()).sum().exp()), sv_ratio=float(s[0]/s.quantile(.5)),
                top_energy=float(s[0].square()/s.square().sum()))


def ginibre():
    gen = torch.Generator().manual_seed(6209)
    x = torch.randn(1024, 16, 16, generator=gen, dtype=torch.double) / 4
    rows = [dict(**eig_stats(e), **sv_stats(s)) for e, s in
            zip(torch.linalg.eigvals(x), torch.linalg.svdvals(x))]
    return dict(mean=mean_rows(rows), draws=len(rows),
                quantiles={k: torch.tensor([r[k] for r in rows if r[k] is not None],
                                           dtype=torch.double).quantile(
                    torch.tensor([.05, .5, .95], dtype=torch.double)).tolist()
                           for k in ("re_im", "median_ratio", "r_eff", "sv_ratio")},
                undefined_medians=sum(r["median_ratio"] is None for r in rows))


def ov_factors(block):
    o = block.o.weight.double().T.reshape(H, 16, D).mT
    v = block.v.weight.double().view(H, 16, D)
    # Thin SVD of O V. Only 16 active singular values, no structural zeros.
    qo, ro = torch.linalg.qr(o)
    qv, rv = torch.linalg.qr(v.mT)
    left, s, right = torch.linalg.svd(ro @ rv.mT, full_matrices=False)
    u, vt = qo @ left, right @ qv.mT
    check(torch.allclose((u * s[:, None]) @ vt, o @ v, atol=1e-11), "OV reconstruction")
    k = vt @ u
    eig = torch.linalg.eigvals(v @ o)
    check(torch.allclose(eig.abs().sort().values,
                         torch.linalg.eigvals(s[:, :, None] * k).abs().sort().values,
                         atol=1e-8), "restricted eigenvalues")
    return o, v, s, k, eig, u


def spectrum(block, save):
    o, v, s, k, eig, _ = ov_factors(block)
    flat = torch.linalg.eigvals(k)
    removed = torch.linalg.eigvals(s[:, 1:, None] * k[:, 1:, 1:])
    heads = []
    for h in range(H):
        stats = eig_stats(eig[h])
        check(stats["re_im"] is not None, "undefined extreme ratio")
        heads.append(dict(**stats, **sv_stats(s[h]), o_norm=float(o[h].norm()),
                          v_norm=float(v[h].norm()), flat=eig_stats(flat[h])["re_im"],
                          drop_top=eig_stats(removed[h])["re_im"],
                          alignment=float(k[h, 0, 0].abs())))
    result = dict(heads=heads, mean=mean_rows(heads))
    if save:
        result.update(s=s.tolist(), k=k.tolist())
    return result


SLICES = dict(pool=slice(None), copy=slice(15, None), other=slice(0, 15))


def scores(logits, seq):
    gold = seq[:, 1:]
    ce = F.cross_entropy(logits.flatten(0, 1), gold.reshape(-1), reduction="none").view_as(gold)
    hit = logits.argmax(-1) == gold
    return {key: dict(ce=float(ce[:, sl].double().mean()), acc=float(hit[:, sl].double().mean()))
            for key, sl in dict(**SLICES, close=slice(7, 15), opens=slice(7)).items()}


def writes(record):
    x, a, b, y = record
    check(torch.equal(x+a+b, y), "residual bookkeeping")
    x, a, b = x.double(), a.double(), b.double()
    radius = x.norm(dim=-1)
    u = x / radius.unsqueeze(-1)
    ra, rb = (u*a).sum(-1), (u*b).sum(-1)
    mag = a.norm(dim=-1)*b.norm(dim=-1)
    cos = (a*b).sum(-1)/mag
    radial_cos = ra*rb/mag
    result = {}
    for key, sl in SLICES.items():
        p, q = ra[:, sl], rb[:, sl]
        pc, qc = p-p.mean(), q-q.mean()
        den = (p.square()+q.square()).mean()
        cross = 2*(p*q).mean()/den
        drift = 2*p.mean()*q.mean()/den
        cov = 2*(pc*qc).mean()/den
        check(abs((p+q).square().mean()/den - 1 - cross) < 1e-12 and
              abs(cross-drift-cov) < 1e-12, "radial decomposition")
        result[key] = dict(cos_radial=float(radial_cos[:, sl].mean()),
                           cos_tangent=float((cos[:, sl]-radial_cos[:, sl]).mean()),
                           cos=float(cos[:, sl].mean()), cross=float(cross),
                           corr=float((pc*qc).sum()/(pc.norm()*qc.norm())),
                           drift=float(drift), covariance=float(cov),
                           energy=float(den), radius=float(radius[:, sl].mean()))
    return result


def middle(depth):
    return range(depth//4, depth-depth//4)


@torch.no_grad()
def observe(net, seq, scale, t, replay=False):
    if len(net.blocks) != 4 and t < STEPS:
        seq = seq[:64]
    records = []
    logits = net(seq[:, :-1], scale, records)
    check(logits.device.type == "cpu" and logits.dtype == torch.float32, "cpu precision")
    depth = len(records)
    mid = middle(depth)
    layers = []
    for i, record in enumerate(records):
        layer = dict(index=i, fraction=i/depth, writes=writes(record))
        if t == STEPS and not replay:
            layer["lens"] = scores(net.head(net.final(record[-1])), seq)
        if not replay:
            layer["ov"] = spectrum(net.blocks[i], depth == 4 and t == STEPS and i in mid)
        layers.append(layer)
    metrics = scores(logits, seq)
    result = dict(step=t, n=len(seq), scores=metrics, layers=layers, scale=scale,
                  growth={k: layers[-1]["writes"][k]["radius"]/layers[0]["writes"][k]["radius"]
                          for k in SLICES},
                  mid={k: mean_rows([layers[i]["writes"][k] for i in mid]) for k in SLICES})
    if "ov" in layers[0]:
        heads = [h for i in mid for h in layers[i]["ov"]["heads"]]
        result["spectral"] = mean_rows(heads)
        result["undefined_medians"] = sum(h["median_ratio"] is None for h in heads)
        result["median_head_ratio"] = statistics.median(h["re_im"] for h in heads)
        result["norms"] = {key: statistics.mean(float(getattr(net.blocks[i], key).weight.norm())
                                                for i in mid) for key in ("o", "v")}
    if t == STEPS and not replay:
        check(layers[-1]["lens"] == metrics, "final readout")
        alt = seq[:8, :-1].clone()
        alt[:, 8:] ^= 1
        check(torch.equal(net(seq[:8, :-1], scale)[:, :8], net(alt, scale)[:, :8]), "causality")
    return result


@torch.no_grad()
def function_test(net, val):
    # Exercise each of 8 source bits on disjoint rows, with unchanged intervening tokens.
    ids = torch.arange(len(val))
    i = ids % 8
    alt = val[:, :-1].clone()
    alt[ids, i] ^= 1
    target = val[ids, i+16]
    hit = net(val[:, :-1], 1.)[ids, i+15].argmax(-1) == target
    flip = net(alt, 1.)[ids, i+15].argmax(-1) == (target ^ 1)
    result = dict(paired=float((hit & flip).double().mean()))
    for idx, name in ((0, "top"), (-1, "bottom")):
        saved = []
        for l in middle(4):
            b = net.blocks[l]
            o, _, _, _, _, u = ov_factors(b)
            z = u[:, :, idx].unsqueeze(-1)
            edited = o - z @ (z.mT @ o)
            saved.append((b.o.weight, b.o.weight.clone()))
            b.o.weight.copy_(edited.mT.reshape(D, D).T)
        result[name] = scores(net(val[:, :-1], 1.), val)
        for p, original in saved:
            p.copy_(original)
    return result


def run(job):
    seed, depth, arm, scaled = job
    scale = depth**-.5 if scaled else 1.
    train, val = data(seed)
    torch.random.default_generator.manual_seed(seed)
    net = Model(depth)
    check((net.emb.weight.detach().norm(dim=1)-8).abs().max() < 2e-6, "shell")
    initial = [digest(m.parameters()) for m in [net.emb, net.head, net.final, *net.blocks]]
    trainer = Trainer(net, arm)
    checkpoints = [observe(net, val, scale, 0)]
    for t, seq in enumerate(train, 1):
        net.zero_grad(set_to_none=True)
        loss(net(seq[:, :-1], scale), seq).backward()
        trainer.step(t)
        if t in CHECKPOINTS:
            checkpoints.append(observe(net, val, scale, t))
    end = checkpoints[-1]
    print(job, end["scores"]["pool"]["ce"], end["scores"]["copy"]["acc"],
          end["mid"]["pool"]["cos"], end["spectral"]["re_im"], flush=True)
    result = dict(seed=seed, depth=depth, arm=arm, scaled=scaled, init=initial,
                  train=digest([train]), validation=digest([val]), final=digest(net.parameters()),
                  checkpoints=checkpoints, ov_update_norms=trainer.steps)
    if depth == 12 and not scaled:
        result["frozen_scale_replay"] = observe(net, val, depth**-.5, STEPS, True)
    if depth == 4:
        result["function"] = function_test(net, val)
    return result


def swap(a, b):
    # Keep recipient singular vectors. Replace its ordered singular values with donor's.
    rows = []
    for i in middle(4):
        k = torch.tensor(a["layers"][i]["ov"]["k"], dtype=torch.double)
        s = torch.tensor(b["layers"][i]["ov"]["s"], dtype=torch.double)
        rows.extend(eig_stats(e) for e in torch.linalg.eigvals(s[:, :, None]*k))
    check(all(r["re_im"] is not None for r in rows), "undefined swap")
    return statistics.mean(r["re_im"] for r in rows)


def audit(runs):
    swaps, errors, matches = [], [], []
    for seed in range(2):
        subset = [r for r in runs if r["seed"] == seed]
        ref = max(subset, key=lambda r: r["depth"])
        for r in subset:
            check(r["init"] == ref["init"][:len(r["init"])], "paired initialization")
            check(r["train"] == ref["train"] and r["validation"] == ref["validation"], "data")
            check([c["step"] for c in r["checkpoints"]] == list(CHECKPOINTS), "trajectory")
        arms = {r["arm"]: r for r in subset if r["depth"] == 4}
        for pair in (("A", "M"), ("Ac", "Mc"), ("Sc", "Mc"), ("Ac", "Ec")):
            a, b = [arms[k]["checkpoints"][-1] for k in pair]
            if pair[0].endswith('c'):
                gap = abs(a["scores"]["pool"]["ce"] - b["scores"]["pool"]["ce"])
                matches.append(dict(seed=seed, arms=pair, gap=gap, pass_ce=gap <= .01))
            swaps.append(dict(seed=seed, arms=pair, first_vectors=swap(a, b),
                              second_vectors=swap(b, a)))
        controlled = [r for arm, r in arms.items() if arm.endswith("c")]
        updates = torch.tensor([r["ov_update_norms"] for r in controlled])
        error = float((updates.amax(0)-updates.amin(0)).max())
        check(error < 1e-5, "update mismatch")
        errors.append(error)
        for r in controlled:
            for c in r["checkpoints"][2:]:
                check(all(abs(n-END_RMS*D) < 1e-5 for n in c["norms"].values()), "OV norms")
    return dict(swaps=swaps, matches=matches, max_update_spread=max(errors))


def main():
    jobs = [(seed, depth, arm, scaled) for depth in (12, 8, 4, 2)
            for arm in (("M", "A", "S", "Ac", "Mc", "Sc", "Ec") if depth == 4 else ("M", "A"))
            for scaled in ((False, True) if depth == 12 else (False,)) for seed in range(2)]
    check(len(set(jobs)) == 30, "design")
    # Warm optimizer imports before forking single-threaded CPU workers.
    torch.optim.AdamW([torch.zeros(1)], fused=True)
    with ProcessPoolExecutor(max_workers=WORKERS, mp_context=mp.get_context("fork")) as pool:
        runs = list(pool.map(run, jobs))
    result = dict(runs=runs, audit=audit(runs), ginibre=ginibre(), torch=str(torch.__version__),
                  python=sys.version.split()[0],
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  config=dict(steps=STEPS, batch=BATCH, seeds=[0, 1], validation=256,
                              checkpoints=CHECKPOINTS, width=D, heads=H, threads=1, workers=WORKERS,
                              body_lr=BODY_LR, mu_lr=MU_LR, sgd_lr=SGD_LR, aux_lr=AUX_LR,
                              angle=ANGLE, end_rms=END_RMS, ce_tolerance=.01))
    path = Path(__file__).resolve().parents[1] / "w6a_results.json"
    path.write_text(json.dumps(result, sort_keys=True, allow_nan=False, separators=(",", ":"))
                    + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
