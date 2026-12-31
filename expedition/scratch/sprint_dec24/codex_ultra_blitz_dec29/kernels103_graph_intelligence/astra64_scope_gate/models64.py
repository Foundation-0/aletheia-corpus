"""GPU-only training and inference. Only text and model outputs enter feature extraction."""

import hashlib, math
import torch
from torch import nn
import torch.nn.functional as F
import engine55 as E
from fit58 import hidden
from fit_utils import optimize, supervision
from bank55 import training, development
from semantic58 import operand
from design64 import (
    ARMS,
    SRC,
    load,
    need,
    decode,
    bits,
    chain,
    prior_ledger,
    state,
    GOLD,
    pin,
)

cuda = E.cuda


def fingerprint(net):
    h = hashlib.sha256()
    for k, t in sorted(net.state_dict().items()):
        h.update(k.encode() + b"\0")
        h.update(t.detach().cpu().contiguous().view(torch.uint8).numpy())
    return h.hexdigest()


def rebuild(enc, seed):
    """Same fit58 pointer path, independent RNG reset. No temporary checkpoints."""
    data = training(seed)
    x, m = hidden(enc, data)
    torch.manual_seed(seed + 1)
    ptr = E.Pointer(enc.d).cuda()
    ptr.adapt(x, m[:, :, 2] > 0)
    k = m.size(1)
    joint, tags, intent = supervision([(a, b, s) for _, a, _, b, s in data], k)
    dst = (joint - 1) % k

    def objective(i):
        j, t, w, roles = ptr(x[i], m[i])
        candidates = (tags[i] == 1) & (joint[i, None] > 0)
        role_label = (torch.arange(k, device="cuda") == dst[i, None]).long()
        aux = F.cross_entropy(
            roles.transpose(1, 2), role_label.masked_fill(~candidates, -100)
        )
        cost = F.cross_entropy(j, joint[i], reduction="none")
        return (
            (cost * (1 + 2 * (joint[i] > 0))).mean()
            + 2 * F.cross_entropy(t.transpose(1, 2), tags[i])
            + F.cross_entropy(w, intent[i])
            + aux
        )

    optimize(ptr, len(data), 12, 0.001, objective)
    ptr.zero_grad(set_to_none=True)
    ptr.requires_grad_(False)
    del x, m
    ss = [r[-1] for r in development(seed)]
    values = E.stage1(enc, {"ptr": ptr}, E.batches(ss, enc.encode(ss)), len(ss))
    a = [t[0] for t in values[:384]]
    b = load(SRC / f"raw/dev{seed}.json")["ptr"]
    exact = sum(i == j for i, j in zip(a, b, strict=True))
    matched = sum(operand(i)[:3] == operand(j)[:3] for i, j in zip(a, b, strict=True))
    print("pointer validation", seed, matched, exact, flush=True)
    need(matched == 384, "failed archived operand parity")
    return ptr, dict(
        sha256=fingerprint(ptr),
        replay=pin(a),
        reference=pin(b),
        identical=exact,
        operands=matched,
    )


def unpack(p):
    x, r, y, b = operand(p)
    return [decode(x), chain(r), decode(y), bits(b)]


def capture(box):
    def hook(module, args, out):
        box.append(out[0] if isinstance(out, tuple) else out)

    return hook


@torch.no_grad()
def features(enc, ptr, data):
    ids, idx, meta, _ = data
    idx = cuda(idx)
    meta = cuda(meta)
    frozen = []
    ph = []
    hook = enc.net.layers[17].register_forward_hook(capture(frozen))
    hook2 = ptr.register_forward_hook(capture_pointer(ph))
    try:
        x = enc.embed(cuda(ids), idx)
        pred = E.candidates(ptr, x, meta)
    finally:
        hook.remove()
        hook2.remove()
    (joint, tags) = ph[0]
    valid = (pred[:, 2] != 0) & (pred[:, 4].int().contiguous().view(torch.float32) >= 0)
    k = meta.size(1)
    best = joint[:, 1:].topk(2, 1).indices[:, 0]
    r = best // (k * k)
    word = meta[:, :, 2] > 0
    rel = tags[:, :, 2:].gather(2, r[:, None, None].expand(-1, k, 1)).squeeze(
        -1
    ) - tags[:, :, :2].amax(2)
    sr = torch.stack(
        [best // k % k, rel.masked_fill(~word, -1.0e4).argmax(1), best % k], 1
    )
    # Span ranges come only from ASCII tokenization and predicted joint/tag scores.
    bounds = idx[:, 1:]
    positions = torch.arange(ids.shape[1], device="cuda")
    left, right = bounds.unbind(2)
    inside = (
        (positions >= left[:, :, None])
        & (positions <= right[:, :, None])
        & word[:, :, None]
    )
    pool = (
        inside.gather(1, sr[:, :, None].expand(-1, -1, ids.shape[1]))
        & valid[:, None, None]
    )
    types = (inside * (1 + tags.argmax(2))[:, :, None]).amax(1)
    return [unpack(p) for p in pred.tolist()], (
        x[:, :3],
        word,
        frozen[0],
        types,
        pool,
        idx[:, 0, 0],
        valid,
    )


def capture_pointer(box):
    def hook(module, args, out):
        box.append(out[:2])

    return hook


class Block(nn.Module):
    def __init__(self, mlp):
        super().__init__()
        self.mlp = mlp
        self.pre = nn.LayerNorm(64)
        self.mid = nn.LayerNorm(64)
        if mlp:
            self.mix = nn.Sequential(nn.Linear(64, 128), nn.GELU(), nn.Linear(128, 64))
            self.scale = nn.Parameter(torch.ones(64))
        else:
            self.qkv = nn.Linear(64, 192)
            self.out = nn.Linear(64, 64)
        self.ff = nn.Sequential(nn.Linear(64, 151), nn.GELU(), nn.Linear(151, 64))

    def forward(self, x, mask, real):
        y = self.pre(x)
        if self.mlp:
            pool = (y[:, :-1] * real[:, :, None]).sum(1) / real.sum(1, keepdim=True)
            y = torch.cat([y[:, :-1], (y[:, -1] + pool)[:, None]], 1)
            x = x + self.mix(y) * self.scale
        else:
            b, t, _ = x.shape
            q, k, v = self.qkv(y).view(b, t, 3, 4, 16).permute(2, 0, 3, 1, 4).unbind()
            h = F.scaled_dot_product_attention(q, k, v, attn_mask=mask)
            x = x + self.out(h.transpose(1, 2).reshape(b, t, 64))
        return x + self.ff(self.mid(x))


class Scope(nn.Module):
    def __init__(self, a):
        super().__init__()
        self.a = a
        self.proj = nn.Sequential(nn.Linear(1536, 24), nn.GELU(), nn.Linear(24, 64))
        self.marker = nn.Embedding(6, 64)
        self.ask = nn.Linear(195, 64, bias=False)
        self.blocks = nn.ModuleList([Block(a == 1) for _ in range(2)])
        self.norm = nn.LayerNorm(64)
        self.head = nn.Linear(64, 4)
        self.register_buffer("hist", torch.zeros(2, 4, 4, dtype=torch.long))
        theta = torch.arange(257)[:, None] * torch.exp(
            -math.log(10000) * torch.arange(32) / 32
        )
        self.register_buffer("pos", torch.cat([theta.sin(), theta.cos()], 1))
        self.register_buffer(
            "flags", torch.tensor([[0.0, 0.0, 0.0], [1.0, 1.0, 0.0], [1.0, 0.0, 1.0]])
        )
        need(sum(p.numel() for p in self.parameters()) == 124618, "budget")

    def forward(self, data, live):
        _, _, frozen, types, pool, last, valid = data
        n, t = frozen.shape[:2]
        tokens = (
            self.proj(F.layer_norm(frozen.float(), (1536,)))
            + self.marker(types)
            + self.pos[:t]
        )
        feat = pool.float() @ tokens / pool.sum(2, keepdim=True).clamp_min(1)
        flags = self.flags[live if self.a != 2 else torch.zeros_like(live)]
        q = self.ask(torch.cat([feat.flatten(1), flags], 1))
        x = torch.cat([tokens, q[:, None, :]], 1)
        col = torch.arange(t + 1, device=x.device)
        real = col[:-1] <= last[:, None]
        mask = ((col <= last[:, None]) | (col == t))[:, None, None, :] & (
            col <= col[:, None]
        )
        for block in self.blocks:
            x = block(x, mask, real)
        z = self.head(self.norm(x[:, -1]))
        aux = None
        if self.a == 4:
            # Clause-only vote excludes the appended query, including its live flags.
            with torch.no_grad():
                vote = self.head(
                    self.norm(x[torch.arange(n, device=x.device), last])
                ).argmax(1)
                joint = self.hist.float() + 0.5
                row = joint.sum(2, keepdim=True)
                offsets = (row / row.sum(1, keepdim=True)).log() + (joint / row).log()
                aux = valid.long(), vote
            z = z + offsets[aux[0], :, vote]
        return z, aux

    @torch.no_grad()
    def observe(self, aux, y):
        need(self.training and self.a == 4, "histogram frozen")
        sel, vote = aux
        self.hist.add_(F.one_hot(sel * 16 + y * 4 + vote, 32).sum(0).view(2, 4, 4))


def train(enc, ptr, seed, rows):
    texts = list(dict.fromkeys(r["text"] for r in rows))
    loc = {t: i for i, t in enumerate(texts)}
    encs = enc.encode(texts)
    k = max(2, max(len(E.spans(s)) for s in texts))
    w = max(len(e.ids) for e in encs)
    ops = []
    bufs = []
    for i in range(0, len(texts), 96):
        p, f = features(
            enc, ptr, E.prep(texts[i : i + 96], encs[i : i + 96], width=w, count=k)
        )
        ops.extend(p)
        bufs.append(tuple(x.contiguous() for x in f))
    data = tuple(torch.cat(x) for x in zip(*bufs, strict=True))
    del bufs, f
    idx = cuda([loc[t["text"]] for t in rows])
    live = cuda([state(prior_ledger(t["prior"]), ops[loc[t["text"]]]) for t in rows])
    labels = cuda([GOLD[t["cls"]] for t in rows])
    order = torch.Generator().manual_seed(seed + 760)
    steps = cuda(
        torch.cat([torch.randperm(len(rows), generator=order) for _ in range(8)])[
            : 384 * 64
        ].reshape(384, 64)
    )
    models = []
    stats = []
    for a in range(5):
        torch.manual_seed(seed + 6400)
        if a == 0:
            net = E.Gate(enc.d)
            net.cls = nn.Linear(2 * enc.d, 4)
            net = net.cuda()
            net.adapt(*data[:2])
        else:
            net = Scope(a).cuda()
        opt = torch.optim.AdamW(
            net.parameters(), lr=0.002 if not a else 0.0015, weight_decay=0.01
        )
        start = fingerprint(net)
        for b in steps:
            ii = idx[b]
            y = labels[b]
            if a == 0:
                z = net(data[0][ii], data[1][ii])
            else:
                z, aux = net((None, None, *(v[ii] for v in data[2:])), live[b])
            loss = F.cross_entropy(z, y)
            if a == 4:
                net.observe(aux, y)
            opt.zero_grad(set_to_none=True)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(net.parameters(), 1.0)
            opt.step()
        net.zero_grad(set_to_none=True)
        net.eval().requires_grad_(False)
        models.append(net)
        stats.append(
            dict(
                name=ARMS[a],
                initial=start,
                final=fingerprint(net),
                parameters=sum(p.numel() for p in net.parameters()),
                last_loss=loss.item(),
                histogram=net.hist.tolist() if a == 4 else None,
            )
        )
        print("trained", seed, ARMS[a], loss.item(), flush=True)
        del opt, loss, z
    need(len({d["initial"] for d in stats[2:]}) == 1, "matched initial states")
    return models, dict(
        models=stats,
        order=pin(steps.tolist()),
        training=pin(rows),
        proposals=sum(bool(p[2]) for p in ops),
        unique=len(ops),
    )


@torch.no_grad()
def infer(enc, ptr, models, ss):
    """Raw closed clauses only. Tabulate all causal choices. Ledger selects one online."""
    es = enc.encode(ss)
    tape = [None] * len(ss)
    for js, d in E.batches(ss, es):
        ops, f = features(enc, ptr, d)
        scores = {}
        for a, net in models.items():
            if a == 0:
                z = net(*f[:2])[:, None, :].expand(-1, 3, -1)
            else:
                z = torch.stack(
                    [
                        net(
                            f,
                            torch.full((len(ops),), k, device="cuda", dtype=torch.long),
                        )[0]
                        for k in (range(3) if a != 2 else [0])
                    ],
                    1,
                ).expand(-1, 3, -1)
            scores[a] = z[: len(js)].tolist()
        for i, j in enumerate(js):
            tape[j] = (
                len(es[j].ids),
                ops[i],
                {str(a): v[i] for a, v in scores.items()},
            )
    need(None not in tape, "complete batch")
    return tape
