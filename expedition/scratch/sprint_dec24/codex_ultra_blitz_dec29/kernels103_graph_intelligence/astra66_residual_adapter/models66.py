"""The text-only feature extractor shares the original pointer and preserves the Scope input."""

from design66 import HEADS, MODEL, need, pin, D, GOLD
from models64 import (
    E,
    torch,
    nn,
    F,
    cuda,
    Scope,
    fingerprint,
    capture,
    capture_pointer,
    unpack,
    rebuild,
)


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
        sr,
        tags.argmax(2),
    )


def probe(d):
    gate = E.Gate(d)
    gate.cls = nn.Linear(2 * d, 4)
    return gate


class Residual(nn.Module):
    def __init__(self, d, condition):
        super().__init__()
        self.base = probe(d)
        self.condition = condition
        self.reduce = nn.Linear(d, 48, bias=False)
        self.marker = nn.Embedding(5, 48)
        self.ask = nn.Linear(4 * 48 + 3, 48)
        self.attention = nn.MultiheadAttention(48, 4, dropout=0.35, batch_first=True)
        self.norm = nn.LayerNorm(48)
        self.drop = nn.Dropout(0.35)
        self.out_res = nn.Linear(48, 4)
        self.bias = nn.Linear(3, 4, bias=False)
        self.register_buffer(
            "flags", torch.tensor([[0.0, 0.0, 0.0], [1.0, 1.0, 0.0], [1.0, 0.0, 1.0]])
        )
        nn.init.zeros_(self.bias.weight)
        nn.init.zeros_(self.out_res.weight)
        nn.init.zeros_(self.out_res.bias)

    def forward(self, data, live):
        x, word, _, _, _, _, valid, sr, types = data
        g = self.base
        # Exactly Gate.forward up to the logits. Reuse these same mixed word vectors.
        mix = g.mix.softmax(0)[:, None, None]
        term = (
            (((x[:, :, 0].float() - g.mean[:, 0]) / g.scale[:, 0]) * mix[:, 0])
            .sum(1)
            .clamp(-6, 6)
        )
        h = (
            (((x[:, :, 1:].float() - g.mean[:, 1:]) / g.scale[:, 1:]) * mix)
            .sum(1)
            .clamp(-6, 6)
        )
        alpha = (g.att(h).squeeze(-1) * 0.25).masked_fill(~word, -1.0e4).softmax(1)
        pool = (h * alpha[:, :, None]).sum(1)
        base = g.cls(self.drop(torch.cat((term, pool), 1)))
        # Each pointer span is one ASCII word, potentially containing several BPEs.
        flags = self.flags[live if self.condition else torch.zeros_like(live)]
        words = self.reduce(h).tanh() + self.marker(types)
        anchors = (
            words.gather(1, sr[:, :, None].expand(-1, -1, 48)) * valid[:, None, None]
        )
        q = self.ask(
            torch.cat([anchors.flatten(1), self.reduce(term).tanh(), flags], 1)
        )
        memory = self.drop(words)
        a, _ = self.attention(
            q[:, None], memory, memory, key_padding_mask=~word, need_weights=False
        )
        delta = self.out_res(self.drop(self.norm(q + self.drop(a[:, 0])))) + self.bias(
            flags
        )
        return base + delta, base


def logits(name, net, data, live):
    if name == "probe":
        return net(*data[:2])
    if name == "scope":
        return net(data[:7], live)[0]
    return net(data, live)[0]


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
    live = cuda(
        [D.state(D.prior_ledger(t["prior"]), ops[loc[t["text"]]]) for t in rows]
    )
    labels = cuda([GOLD[t["cls"]] for t in rows])
    order = torch.Generator().manual_seed(seed + 760)
    steps = cuda(
        torch.cat([torch.randperm(len(rows), generator=order) for _ in range(8)])[
            : 384 * 64
        ].reshape(384, 64)
    )
    nets = {}
    stats = {}
    for name in HEADS:
        torch.manual_seed(seed + 6400)
        if name == "probe":
            net = probe(enc.d)
        elif name == "scope":
            net = Scope(3)
        else:
            net = Residual(enc.d, name == "full")
        net = net.cuda()
        if name != "scope":
            base = net if name == "probe" else net.base
            base.adapt(*data[:2])
        start = fingerprint(net)
        init = dict()
        if isinstance(net, Residual):
            init["base_initial"] = fingerprint(net.base)
            need(
                init["base_initial"] == stats["probe"]["initial"],
                "anchor initialization",
            )
            net.eval()
            with torch.no_grad():
                total = 0
                for batch in torch.arange(len(rows), device="cuda").split(64):
                    data0 = tuple(v[idx[batch]] for v in data)
                    z, b = net(data0, live[batch])
                    need(
                        torch.equal(z, b) and torch.equal(z, net.base(*data0[:2])),
                        "shock",
                    )
                    total += len(batch)
                init["identical_at_step_zero"] = total
                del z, b, data0
            net.train()
            params = [
                dict(params=net.base.parameters(), lr=0.002),
                dict(
                    params=[
                        v
                        for n, v in net.named_parameters()
                        if not n.startswith("base.")
                    ],
                    lr=0.0015,
                ),
            ]
        else:
            params = net.parameters()
        opt = torch.optim.AdamW(
            params, lr=0.002 if name == "probe" else 0.0015, weight_decay=0.01
        )
        for b in steps:
            ii = idx[b]
            if name == "probe":
                z = net(data[0][ii], data[1][ii])
            elif name == "scope":
                z = net((None, None, *(v[ii] for v in data[2:7])), live[b])[0]
            else:
                z = net(tuple(v[ii] for v in data), live[b])[0]
            loss = F.cross_entropy(z, labels[b])
            opt.zero_grad(set_to_none=True)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(net.parameters(), 1.0)
            opt.step()
        net.zero_grad(set_to_none=True)
        net.eval().requires_grad_(False)
        nets[name] = net
        stats[name] = dict(
            initial=start,
            final=fingerprint(net),
            parameters=sum(v.numel() for v in net.parameters()),
            last_loss=loss.item(),
            **init,
        )
        if isinstance(net, Residual):
            stats[name].update(
                mix=net.base.mix.softmax(0).tolist(),
                res_norm=net.out_res.weight.norm().item(),
                bias_norm=net.bias.weight.norm().item(),
            )
        print("trained", seed, name, stats[name], flush=True)
        del opt, loss, z
    need(stats["full"]["initial"] == stats["noledger"]["initial"], "paired init")
    return nets, dict(
        models=stats,
        training=pin(rows),
        order=pin(steps.tolist()),
        unique=len(ops),
        steps=len(steps),
        batch=steps.size(1),
    )


@torch.no_grad()
def infer(enc, ptr, nets, ss):
    tape = []
    for start in range(0, len(ss), E.WINDOW):
        sub = ss[start : start + E.WINDOW]
        es = enc.encode(sub)
        out = [None] * len(sub)
        for js, d in E.batches(sub, es):
            ops, f = features(enc, ptr, d)
            scores = {}
            for name, net in nets.items():
                # Actually call the NoLedger head on all three states.
                z = torch.stack(
                    [
                        logits(
                            name,
                            net,
                            f,
                            torch.full((len(ops),), i, device="cuda", dtype=torch.long),
                        )
                        for i in range(1 if name == "probe" else 3)
                    ],
                    1,
                )
                scores[name] = z.expand(-1, 3, -1)[: len(js)].tolist()
            for i, j in enumerate(js):
                out[j] = [len(es[j].ids), ops[i], {k: v[i] for k, v in scores.items()}]
        need(None not in out, "coverage")
        tape.extend(out)
    return tape
