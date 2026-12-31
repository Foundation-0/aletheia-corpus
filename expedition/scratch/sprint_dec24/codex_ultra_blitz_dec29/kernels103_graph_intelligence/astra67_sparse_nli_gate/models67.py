"""Offline inference. Each request uses just its clause and extracted operand."""

from calibrate67 import *
from models66 import E, torch, cuda, fingerprint, rebuild, features, probe, unpack
import torch.nn.functional as nnf
import time


def train_probe(enc, ptr, seed, rows):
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
    labels = cuda([GOLD[t["cls"]] for t in rows])
    order = torch.Generator().manual_seed(seed + 760)
    steps = cuda(
        torch.cat([torch.randperm(len(rows), generator=order) for _ in range(8)])[
            : 384 * 64
        ].reshape(384, 64)
    )
    torch.manual_seed(seed + 6400)
    net = probe(enc.d).cuda()
    net.adapt(*data[:2])
    initial = fingerprint(net)
    opt = torch.optim.AdamW(net.parameters(), lr=0.002, weight_decay=0.01)
    for b in steps:
        ii = idx[b]
        loss = nnf.cross_entropy(net(data[0][ii], data[1][ii]), labels[b])
        opt.zero_grad(set_to_none=True)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(net.parameters(), 1.0)
        opt.step()
    net.zero_grad(set_to_none=True)
    net.eval().requires_grad_(False)
    model = dict(
        initial=initial,
        final=fingerprint(net),
        last_loss=loss.item(),
        parameters=sum(v.numel() for v in net.parameters()),
    )
    return net, dict(
        training=pin(rows),
        unique=len(texts),
        steps=384,
        batch=64,
        order=pin(steps.tolist()),
        models=dict(probe=model),
    )


def initialize_nli(enc):
    need(enc.net.config.tie_word_embeddings and len(enc.net.layers) == 28, "tied head")
    enc.answer_ids = cuda(answer_ids()).flatten()
    enc.invocations = []


@torch.no_grad()
def nli(enc, ss, vals):
    selected = [j for j, (_, op, _) in enumerate(vals) if op[2]]
    if not selected:
        return
    start = time.perf_counter_ns()
    prompts = [q for j in selected for q in render(ss[j], vals[j][1])]
    es = enc.encode(prompts)
    groups = defaultdict(list)
    for i, j in enumerate(selected):
        ids = [e.ids for e in es[4 * i : 4 * i + 4]]
        width = next(w for w in (96, 128, 192, 384) if max(map(len, ids)) <= w)
        groups[width].append((j, ids))
    weight = enc.net.embed_tokens.weight.index_select(0, enc.answer_ids).float()
    batches = 0
    padded = 0
    for width, group in groups.items():
        size = {96: 6, 128: 4, 192: 3, 384: 1}[width]
        for first in range(0, len(group), size):
            sub = group[first : first + size]
            buf = np.zeros((size * 4, width), dtype=np.int64)
            last = np.zeros(size * 4, dtype=np.int64)
            for i, (j, ids) in enumerate(sub):
                for k, seq in enumerate(ids):
                    buf[i * 4 + k, : len(seq)] = seq
                    last[i * 4 + k] = len(seq) - 1
            for _, h in enc.layers(cuda(buf)):
                pass
            final = enc.net.norm(h[torch.arange(len(buf), device="cuda"), cuda(last)])
            z = (
                nnf.linear(final.float(), weight)
                .reshape(size, 4, 12)[: len(sub)]
                .tolist()
            )
            for (j, ids), raw in zip(sub, z, strict=True):
                sc = vals[j][2]
                sc.update(
                    answer=raw,
                    prompt_lengths=list(map(len, ids)),
                    zero=[zero_shot(odds(raw))] * 3,
                )
            batches += 1
            padded += size * 4 * width
    enc.invocations.append(
        dict(
            clauses=len(ss),
            proposed=len(selected),
            prompts=len(es),
            batches=batches,
            tokens=sum(len(e.ids) for e in es),
            padded=padded,
            ns=time.perf_counter_ns() - start,
            positions=pin(selected),
            inputs=pin(prompts),
        )
    )


@torch.no_grad()
def infer(enc, ptr, nets, ss, arm=None):
    tape = []
    for start in range(0, len(ss), E.WINDOW):
        sub = ss[start : start + E.WINDOW]
        es = enc.encode(sub)
        out = [None] * len(sub)
        for js, (ids, idx, meta, _) in E.batches(sub, es):
            x = enc.embed(cuda(ids), cuda(idx))
            m = cuda(meta)
            raw = E.candidates(ptr, x, m)[: len(js)].tolist()
            scores = (
                nets["probe"](x, m[:, :, 2] > 0)[: len(js)].tolist()
                if arm in (None, "0a", "Z2")
                else None
            )
            for j, v, i in zip(js, raw, range(len(js)), strict=True):
                op = unpack(v)
                sc = dict(ptr=v)
                if scores is not None:
                    sc["probe"] = [scores[i]] * 3
                out[j] = [len(es[j].ids), op, sc]
            del x, m
        need(None not in out, "coverage")
        if arm not in ("0a", "4"):
            nli(enc, sub, out)
            for _, op, sc in out:
                need(bool(op[2]) == ("answer" in sc), "sparse routing")
                if not op[2]:
                    sc["zero"] = [EMPTY] * 3
                for name in ("cal", "fusion"):
                    if name in nets and (arm is None or MODEL[ARMS.index(arm)] == name):
                        sc[name] = (
                            predict(sc, nets[name], name) if op[2] else [EMPTY] * 3
                        )
        tape.extend(out)
    return tape


def train(enc, ptr, s, rows):
    net, stats = train_probe(enc, ptr, s, rows)
    nets = dict(probe=net)
    ss = list(dict.fromkeys(t["text"] for t in rows))
    tape = dict(zip(ss, infer(enc, ptr, nets, ss), strict=True))
    archive(tape_name(s, 0), tape)
    stats["training_tape"] = sha(ROOT / tape_name(s, 0))
    stats["models"]["zero"] = dict(parameters=0, final=sha(ROOT / "prompts67.py"))
    for name in ("cal", "fusion"):
        nets[name], stats["models"][name] = fit(rows, tape, name)
    print("fit", s, stats, flush=True)
    return nets, stats
