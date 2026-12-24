"""W5-A. Matched from-scratch CPU experiment. Run under host_resource_guard."""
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
STEPS, BATCH = 320, 16
CELLS = ("A_std", "A_shell", "M_std", "M_shell")
BODY_LR, MU_LR, AUX_LR = 0.003, 0.022, 0.007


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
    val = deck[:256] if seed < 3 else deck[256:384]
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

    def forward(self, x, rope, records=None, prefix=None):
        z = self.pre(x)
        q, k, v = (proj(z).view(len(x), T, H, 16).transpose(1, 2)
                   for proj in (self.q, self.k, self.v))

        def rotate(a):
            left, right = a.chunk(2, dim=-1)
            return a * rope[0] + torch.cat((-right, left), -1) * rope[1]

        if prefix is None:
            heads = F.scaled_dot_product_attention(rotate(q), rotate(k), v, is_causal=True)
        else:
            # Each query sees the original strict prefix and its own edited K,V.
            clean = self.pre(prefix)
            ck, cv = (proj(clean).view(len(x), T, H, 16).transpose(1, 2)
                      for proj in (self.k, self.v))
            mask = torch.cat((torch.ones(T, T, dtype=torch.bool).tril(-1),
                              torch.eye(T, dtype=torch.bool)), dim=1)
            heads = F.scaled_dot_product_attention(
                rotate(q), torch.cat((rotate(ck), rotate(k)), 2),
                torch.cat((cv, v), 2), attn_mask=mask)
        a = self.o(heads.transpose(1, 2).reshape_as(x))
        y = x + a
        b = self.down(F.gelu(self.up(self.mid(y))))
        out = y + b
        if records is not None:
            records.append((x, a, b, out))
        return out


class Model(nn.Module):
    def __init__(self, shell):
        super().__init__()
        self.emb = nn.Embedding(64, D)
        nn.init.normal_(self.emb.weight, std=0.02)
        if shell:
            with torch.no_grad():
                self.emb.weight.copy_(8 * F.normalize(self.emb.weight))
        self.blocks = nn.ModuleList(Block() for _ in range(4))
        self.final, self.head = rms(), linear()
        phase = torch.outer(torch.arange(T), 10000.0 ** (-torch.arange(8) / 8)).repeat(1, 2)
        self.rope = phase.cos(), phase.sin()

    def forward(self, tokens, records=None, after_first=None):
        x = self.emb(tokens) if after_first is None else after_first
        for i, block in enumerate(self.blocks):
            if i or after_first is None:
                x = block(x, self.rope, records)
        return self.head(self.final(x))


@torch.no_grad()
def muon_step(groups, lr):
    for params, momentum in groups:
        grad = torch.stack([w.grad for w in params])
        momentum.mul_(0.95).add_(grad)
        x = grad.add(momentum, alpha=0.95)
        rows, cols = x.shape[-2:]
        if rows > cols:
            x = x.mT
        x = x / (x.norm(dim=(-2, -1), keepdim=True) + 1e-7)
        for _ in range(5):
            gram = x @ x.mT
            poly = -4.775 * gram + 2.0315 * (gram @ gram)
            x = 3.4445 * x + poly @ x
        if rows > cols:
            x = x.mT
        torch._foreach_mul_(params, 1 - lr * 0.01)
        torch._foreach_add_(params, x.unbind(), alpha=-lr * math.sqrt(max(1, rows / cols)))


def loss(logits, seq):
    return F.cross_entropy(logits.flatten(0, 1), seq[:, 1:].reshape(-1))


def train_model(net, train, use_muon):
    shapes, aux = {}, []
    for name, w in net.named_parameters():
        if name.startswith("blocks.") and w.ndim == 2:
            shapes.setdefault(w.shape, []).append(w)
        else:
            aux.append(w)
    check([len(g) for g in shapes.values()] == [16, 4, 4], "matrix partition")
    groups = [dict(params=aux, lr=AUX_LR)]
    mu = []
    for params in shapes.values():
        if use_muon:
            mu.append((params, torch.zeros_like(torch.stack(params))))
        else:
            groups.append(dict(params=params, lr=BODY_LR))
    opt = torch.optim.AdamW(groups, betas=(0.9, 0.95), weight_decay=0.01, fused=True)
    body = [w for params in shapes.values() for w in params]
    before = torch.cat([w.detach().flatten() for w in body])
    for s, seq in enumerate(train, 1):
        scale = min(1, s / 15, 0.1 + (STEPS - s) / (0.35 * STEPS))
        net.zero_grad(set_to_none=True)
        ce = loss(net(seq[:, :-1]), seq)
        ce.backward()
        for g in opt.param_groups:
            g["lr"] = scale * (AUX_LR if g is opt.param_groups[0] else BODY_LR)
        opt.step()
        muon_step(mu, MU_LR * scale)
        if s == 1:
            step = torch.cat([w.detach().flatten() for w in body]) - before
            first = float(step.square().mean().sqrt())
    end = torch.cat([w.detach().flatten() for w in body])
    return dict(first_step_rms=first, body_rms=float(end.square().mean().sqrt()),
                displacement_rms=float((end - before).square().mean().sqrt()))


def average(rows):
    return {k: statistics.mean(row[k] for row in rows) for k in rows[0]}


def spectrum(block, seed):
    o = block.o.weight.double().T.reshape(H, 16, D).mT
    v = block.v.weight.double().view(H, 16, D)
    m = o @ v
    energy = m.square().sum((1, 2))
    skew = ((m - m.mT) / 2).square().sum((1, 2)) / energy
    check(torch.allclose(1 - 2 * skew, (m * m.mT).sum((1, 2)) / energy), "reciprocity")
    eig = torch.linalg.eigvals(v @ o)
    real, imag = eig.real.abs().amax(1), eig.imag.abs().amax(1)
    check(bool((imag > 0).all()), "undefined head ratio")
    top = torch.linalg.eigvalsh((m + m.mT) / 2).abs().amax(1).square()
    gen = torch.Generator().manual_seed(seed)
    shuffled = m[:, torch.randperm(D, generator=gen)]
    null = ((shuffled - shuffled.mT) / 2).square().sum((1, 2)) / energy
    fields = dict(skew=skew, re=real, im=imag, re_im=real / imag,
                  skew_minus_one=skew / (1 - top / energy), skew_perm=null)
    return [{k: float(a[i]) for k, a in fields.items()} for i in range(H)]


def writes(record):
    x, a, b, y = record
    check(torch.equal(x + a + b, y), "write reconstruction")
    u, a, b = F.normalize(x.double(), dim=-1), a.double(), b.double()
    ra, rb = (u * a).sum(-1), (u * b).sum(-1)
    denom = (ra.square() + rb.square()).mean()
    cross = 2 * (ra * rb).mean() / denom
    drift = 2 * ra.mean() * rb.mean() / denom
    check(abs((ra + rb).square().mean() / denom - 1 - cross) < 1e-12, "radial energy")
    cos = F.cosine_similarity(a, b, dim=-1)
    return dict(cos=float(cos.mean()), radial_corr=float(torch.corrcoef(
        torch.stack((ra.flatten(), rb.flatten())))[0, 1]), cross=float(cross),
        drift=float(drift), covariance=float(cross - drift),
        cross_open=float(radial_cross(ra[:, :7], rb[:, :7])),
        cross_close=float(radial_cross(ra[:, 7:15], rb[:, 7:15])),
        cross_copy=float(radial_cross(ra[:, 15:], rb[:, 15:])))


def radial_cross(a, b):
    return 2 * (a * b).sum() / (a.square() + b.square()).sum()


def geometry(x, y):
    x, y = x.double(), y.double()
    r = x.norm(dim=-1, keepdim=True)
    u = x / r
    radial = y - ((y - x) * u).sum(-1, keepdim=True) * u
    sphere = r * F.normalize(y, dim=-1)
    transverse = (radial - x).norm(dim=-1, keepdim=True) / r
    inflation = radial.norm(dim=-1, keepdim=True) / r
    error = (inflation - torch.sqrt(1 + transverse.square())).abs().max()
    check(error < 1e-10, "Pythagorean identity")
    return (dict(radius=float(r.mean()), transverse=float(transverse.mean()),
                 inflation=float(inflation.mean()), identity_error=float(error),
                 perp_norm=float((radial - x).norm(dim=-1).mean())),
            dict(sphere=sphere.float(), radial=radial.float()))


def single_site(net, records, edited):
    x = edited
    for i in range(1, 4):
        x = net.blocks[i](x, net.rope, prefix=records[i][0])
    logits = net.head(net.final(x))
    reference = literal_replay(net, records[0][-1][:4], edited[:4])
    err = float((reference - logits[:4]).abs().max())
    check(err < 0.0001, "per-site suffix mismatch")
    return logits, err


def literal_replay(net, y, edited):
    # One intervention per sequence replica. Gather the corresponding logit.
    result = []
    for start in range(0, T, 4):
        pos = torch.arange(start, min(T, start + 4))
        batch = y.expand(len(pos), *y.shape).clone()
        i = torch.arange(len(pos))
        batch[i, :, pos] = edited[:, pos].transpose(0, 1)
        logits = net(None, after_first=batch.flatten(0, 1)).view(len(pos), len(y), T, 64)
        result.append(logits[i, :, pos].transpose(0, 1))
    return torch.cat(result, 1)


def forward_kl(ref, new):
    logp = ref.double().log_softmax(-1)
    values = (logp.exp() * (logp - new.double().log_softmax(-1))).sum(-1)
    check(values.min() > -1e-12, "negative KL")
    return values


def ptq(net, seq, clean, y, modules):
    original = [m.weight.clone() for m in modules]
    err, total = 0., 0.
    try:
        for m, w in zip(modules, original):
            scale = w.abs().amax(1, keepdim=True) / 7
            q = (w / scale).round().clamp(-7, 7) * scale
            m.weight.copy_(q)
            err += float((w - q).square().sum())
            total += float(w.square().sum())
        records = []
        logits = net(seq[:, :-1], records)
    finally:
        for m, w in zip(modules, original):
            m.weight.copy_(w)
    kl = forward_kl(clean, logits)
    ref, pred, gold = clean.argmax(-1), logits.argmax(-1), seq[:, 1:]
    diff = (ref == gold).int() - (pred == gold).int()
    out = records[0][-1]
    tail = kl.flatten().topk(math.ceil(0.01 * kl.numel())).values.sum() / kl.sum()
    return dict(kl=float(kl.mean()), top_pct_share=float(tail), kl_open=float(kl[:, :7].mean()),
                kl_close=float(kl[:, 7:15].mean()), kl_copy=float(kl[:, 15:].mean()),
                drop_pp=float(100 * diff.double().mean()),
                structured_drop_pp=float(100 * diff[:, 7:].double().mean()),
                flip_pct=float(100 * (pred != ref).double().mean()),
                weight_rel=math.sqrt(err / total), l0_rel=float((out - y).norm() / y.norm()))


def bit_test(net, seq, logits):
    # Counterfactual pairs differ only in the opening bit before the target.
    data = {}
    for name, bit, offset in (("close", 2, 7), ("copy", 1, 15)):
        paired = []
        for i in range(8):
            p = offset + i
            x = seq[:, :-1].clone()
            x[:, 7 - i if bit == 2 else i] ^= bit
            alt = net(x)[:, p].argmax(-1)
            paired.append((alt == (seq[:, p + 1] ^ 1)) &
                          (logits[:, p].argmax(-1) == seq[:, p + 1]))
        data[name + "_paired"] = float(torch.stack(paired).double().mean())
    return data


def linears(module):
    return [m for m in module.modules() if isinstance(m, nn.Linear)]


@torch.no_grad()
def evaluate(net, seq, seed):
    records = []
    clean = net(seq[:, :-1], records)
    check(clean.dtype == torch.float32 and clean.device.type == "cpu", "precision")
    correct = (clean.argmax(-1) == seq[:, 1:]).double()
    metrics = dict(loss=float(loss(clean, seq)), acc=float(correct.mean()),
                   acc_open=float(correct[:, :7].mean()), acc_close=float(correct[:, 7:15].mean()),
                   acc_copy=float(correct[:, 15:].mean()), **bit_test(net, seq, clean))
    layers, heads = [], []
    for i, (block, record) in enumerate(zip(net.blocks, records)):
        heads.append(spectrum(block, seed * 100 + i))
        layers.append(dict(**average(heads[-1]), **writes(record)))
    metrics.update(average(layers[1:3]))
    metrics.update({"all_" + k: v for k, v in average(layers).items()})
    x, _, _, y = records[0]
    geo, variants = geometry(x, y)
    metrics.update(geo)
    check(torch.equal(clean, net(None, after_first=y)), "clean suffix replay")
    check(torch.equal(clean[:, :8], net(torch.cat((seq[:, :8], seq[:, 8:-1] ^ 1), 1))[:, :8]),
          "causal mask")
    for name, edit in variants.items():
        single, err = single_site(net, records, edit)
        metrics[name + "_replay_error"] = err
        metrics[name + "_kl"] = float(forward_kl(clean, single).mean())
        metrics[name + "_joint"] = float(forward_kl(clean, net(None, after_first=edit)).mean())
    for label, radius in (("small", 0.16), ("large", 8.0)):
        z = radius * F.normalize(x, dim=-1)
        metrics["force_" + label] = geometry(z, net.blocks[0](z, net.rope))[0]["inflation"]
    scopes = {f"L{i}": linears(block) for i, block in enumerate(net.blocks)}
    b = net.blocks[0]
    scopes.update(qk=[b.q, b.k], ov=[b.o, b.v], mlp=[b.up, b.down],
                  head=[net.head], body=linears(net.blocks), full=linears(net))
    scopes["spare_qk"] = [m for m in scopes["full"] if m not in scopes["qk"]]
    check(len(scopes["full"]) == 25, "linear coverage")
    quant = {name: ptq(net, seq, clean, y, mats) for name, mats in scopes.items()}
    check(torch.equal(clean, net(seq[:, :-1])), "PTQ restoration")
    for name, row in quant.items():
        metrics.update({name + "_" + k: v for k, v in row.items()})
    return dict(metrics=metrics, layers=layers, heads=heads)


def digest(tensors):
    h = hashlib.sha256()
    for t in tensors:
        h.update(t.detach().contiguous().numpy().tobytes())
    return h.hexdigest()


def run(job):
    seed, cell = job
    train, val = data(seed)
    torch.random.default_generator.manual_seed(seed)
    net = Model(cell.endswith("shell"))
    init = digest(w for name, w in net.named_parameters() if name != "emb.weight")
    initial_radius = float(net.emb.weight.detach().norm(dim=1).mean())
    training = {}
    if cell.endswith("shell"):
        check((net.emb.weight.detach().norm(dim=1) - 8).abs().max() < 2e-6, "shell radius")
    if cell != "fresh":
        training = train_model(net, train, cell.startswith("M"))
    result = evaluate(net.eval(), val, seed)
    metrics = result["metrics"]
    metrics.update(training)
    if cell != "fresh":
        check(metrics["loss"] < 1 and min(metrics["close_paired"], metrics["copy_paired"]) > .90,
              f"insufficient learning {seed} {cell} {metrics}")
    print(seed, cell, metrics["loss"], metrics["acc"], flush=True)
    return dict(seed=seed, cell=cell, init_radius=initial_radius, body_sha256=init,
                train_sha256=digest([train]), val_sha256=digest([val]),
                final_sha256=digest(net.parameters()), **result)


def summarize(rows):
    return {key: dict(mean=statistics.mean(r[key] for r in rows),
                      sd=statistics.stdev(r[key] for r in rows)) for key in rows[0]}


def contrasts(rows):
    a, b, c, d = rows
    return dict(optimizer=((c - a) + (d - b)) / 2, shell=((b - a) + (d - c)) / 2,
                interaction=(d - c) - (b - a), shell_A=b - a, shell_M=d - c,
                mu_std=c - a, mu_shell=d - b)


def main():
    labels = (*CELLS, "fresh")
    jobs = [(s, cell) for cell in ("M_std", "M_shell", "A_std", "A_shell", "fresh")
            for s in range(3)]
    with ProcessPoolExecutor(max_workers=6, mp_context=mp.get_context("fork")) as pool:
        runs = list(pool.map(run, jobs, chunksize=1))
    for seed in range(3):
        for key in ("body_sha256", "train_sha256", "val_sha256"):
            check(len({r[key] for r in runs if r["seed"] == seed}) == 1, key)
    rows = {cell: [r["metrics"] for r in runs if r["cell"] == cell] for cell in labels}
    effects = {}
    for key in rows[CELLS[0]][0]:
        paired = [contrasts([rows[cell][s][key] for cell in CELLS]) for s in range(3)]
        effects[key] = summarize(paired)
    result = dict(runs=runs, summary={k: summarize(v) for k, v in rows.items()},
                  effects=effects, torch=str(torch.__version__), python=sys.version.split()[0],
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  config=dict(steps=STEPS, batch=BATCH, body_lr=BODY_LR, mu_lr=MU_LR,
                              aux_lr=AUX_LR, seeds=[0, 1, 2], validation=256,
                              cells=CELLS, threads=1, workers=6))
    path = Path(__file__).resolve().parents[1] / "w5a_results.json"
    path.write_text(json.dumps(result, sort_keys=True, allow_nan=False, indent=2) + "\n",
                    encoding="utf-8")


if __name__ == "__main__":
    main()
