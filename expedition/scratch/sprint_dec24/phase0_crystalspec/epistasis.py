"""WT2 validation counterfactuals and fixed-budget held-out comparisons."""

from itertools import combinations
import json

import pyarrow.parquet as pq
import torch
import torch.nn.functional as F
from safetensors import safe_open
from tokenizers import Tokenizer
import kernels_v5 as kv
import qwen_v5 as v
from bench import packed, project, capture, measure
from experiment import CKPT, WIKI, inputs, dense, clean, hidden, evaluate
from logic import ROOT, HAND, sha, compare
import search


def validation(d):
    tok = Tokenizer.from_file(str(v.MODEL / "tokenizer.json"))
    path = next(WIKI.glob("validation-*.parquet"))
    text = "\n\n".join(pq.read_table(path, columns=["text"])["text"][:512].to_pylist())
    ids = tok.encode(text, add_special_tokens=False).ids[:256]
    d["selection"] = dict(split="WT2 validation", sha=sha(path), tokens=ids)
    return torch.tensor(ids, device="cuda")


def intervene(mon, d, cache, aux, emb, ln, ids):
    H = v.hadamard("cuda")
    rope = v.rotary("cuda")
    banks = {}
    for kind in ("w4", "q2"):
        banks[kind] = []
        for layer in cache[kind]:
            mon.wait()
            banks[kind].append(dense(v.move(layer, "cuda"), kind, H))
    base = banks["w4"]
    clean()
    state = hidden(ids, base, aux, emb, ln, rope)
    ref = torch.cat([F.linear(x, emb).float().log_softmax(1) for x in state.split(64)])

    def kl(pair, mode="real"):
        mon.wait()
        overrides = {}
        for l in pair:
            if mode == "zero":
                overrides[l] = [w + 0.0 for w in base[l]]
            elif mode == "identity":
                overrides[l] = [w.clone() for w in base[l]]
            else:
                overrides[l] = banks["q2"][l]
        x = hidden(ids, base, aux, emb, ln, rope, overrides)
        vals = []
        for a, r in zip(x.split(64), ref.split(64)):
            alt = F.linear(a, emb).float().log_softmax(1)
            vals.append(((r - alt) * r.exp()).sum(1).double())
        return float(torch.cat(vals).mean())

    if kl(()) != 0.0:
        raise RuntimeError("self KL")
    unary = [kl([i]) for i in range(28)]
    candidates, shuffled = search.design(unary)
    joint = {}
    for i, p in enumerate(combinations(range(28), 2)):
        joint[p] = kl(p)
        if (i + 1) % 63 == 0:
            print("pairs", i + 1, flush=True)
    interaction = search.effects(unary, joint)
    d["unary"] = unary
    d["pairs"] = [[*p, joint[p], val] for p, val in interaction.items()]
    d["candidates"] = candidates
    d["scrambled"] = shuffled
    real = max(abs(interaction[p]) for p in candidates)
    controls = dict(scrambled=max(abs(interaction[p]) for p in shuffled))
    d["decoys"] = {}
    for mode in ("zero", "identity"):
        u = [kl([i], mode) for i in range(28)]
        j = {p: kl(p, mode) for p in candidates}
        data = [[i, h, val, val - u[i] - u[h]] for (i, h), val in j.items()]
        d["decoys"][mode] = dict(unary=u, pairs=data)
        controls[mode] = max(abs(row[3]) for row in data)
    passed = search.collapse(real, max(controls.values()))
    d["collapse"] = dict(real=real, controls=controls, passed=passed)
    print("decoy", d["collapse"], flush=True)
    d["search"] = search.select(unary, interaction)
    sets = {"hand": HAND}
    for k, result in d["search"].items():
        sets["greedy" + str(k)] = tuple(result["greedy"])
        for method in ("pinned", "first", "free"):
            sets[method + str(k)] = tuple(result[method]["layers"])
    d["sets"] = sets
    print("islands", sets, flush=True)


def rotate(x, c, s):
    return x * c + torch.cat((-x[..., 64:], x[..., :64]), -1) * s


def prefix(ids, ws, aux, emb):
    """Save causal K/V for the first 255 positions before timing position 256."""
    x = emb[ids]
    rope = v.rotary("cuda")
    history = []
    for l, layer in enumerate(ws):

        def prefill(i, a):
            y = F.linear(a, layer[i])
            if i == 0:
                _, key, val = y.split((1536, 256, 256), 1)
                k, z = [
                    (h + aux[l][2][j]).view(1, 256, 2, 128).transpose(1, 2)
                    for j, h in enumerate((key, val), 1)
                ]
                history.append([t[:, :, :255].contiguous() for t in (rotate(k, *rope), z)])
            return y

        x = v.attend(x, aux[l], rope, prefill, lambda gu: kv.route(gu, None, False)[0])
    return history


def decode(ids, ops, aux, emb, ln, H, rope, history):
    """One timed B=1 decode through the tied head, with a fixed real KV prefix."""
    x = emb[ids[-1:]]
    for l, (kind, ws) in enumerate(ops):

        def proj(i, a):
            return project(a, ws[i], kind, H)

        gu = proj(0, v.norm(x, aux[l][0])).split((1536, 256, 256), 1)
        q, k, z = [(a + b).view(1, -1, 1, 128) for a, b in zip(gu, aux[l][2])]
        q, k = rotate(q, *rope), rotate(k, *rope)
        k, z = [
            torch.cat((past, new), 2).repeat_interleave(6, dim=1)
            for past, new in zip(history[l], (k, z))
        ]
        x = x + proj(1, F.scaled_dot_product_attention(q, k, z).reshape(1, 1536).contiguous())
        h = kv.route(proj(2, v.norm(x, aux[l][1])), None, False)[0]
        x = x + proj(3, h)
    return F.linear(v.norm(x, ln), emb)


def compare_sets(mon, d, cache, splits, aux, emb, ln, ids):
    unique = {}
    aliases = {key: unique.setdefault(s, key) for key, s in d["sets"].items()}
    d["aliases"] = aliases
    H = v.hadamard("cuda")
    quality, history = {}, {}
    for islands, key in unique.items():
        ws = []
        for l in range(28):
            mon.wait()
            kind = "w4" if l in islands else "q2"
            ws.append(dense(v.move(cache[kind][l], "cuda"), kind, H))
        print("held out", key, flush=True)
        quality[key] = evaluate(mon, splits, ws, aux, emb, ln)
        history[key] = prefix(ids, ws, aux, emb)
        del ws
        clean()
    d["quality"] = quality
    bank = {
        name: [packed(v.move(row, "cuda"), name, 1) for row in rows] for name, rows in cache.items()
    }
    rope = tuple(a[-1:] for a in v.rotary("cuda"))
    H = H.half()
    graphs = {}
    for islands, key in unique.items():
        ops = []
        for l in range(28):
            kind = "w4" if l in islands else "q2"
            ops.append((kind, bank[kind][l]))
        graphs[key] = capture(lambda: decode(ids, ops, aux, emb, ln, H, rope, history[key]))
    timing = d["timing"] = measure(mon, graphs, 1, max(5, len(graphs)), 0.65)
    for graph in graphs.values():
        graph.reset()
    pairs = [
        (name, other)
        for name in aliases
        if name not in ("hand", "greedy3", "greedy5")
        for other in ("hand", "greedy" + name[-1])
    ]
    d["tests"] = compare({name: quality[key]["c4"] for name, key in aliases.items()}, pairs)
    wall = {name: timing[key]["ms"] for name, key in aliases.items()}
    d.update(search.verdict(d["tests"], wall, d["collapse"]["passed"]))
    print(d["verdict"], d["reason"], flush=True)


def gate_a(mon, d):
    b = json.loads((ROOT / "gateB.json").read_bytes())
    splits = inputs(d)
    d["checkpoint"] = sha(CKPT)
    if (
        b["checkpoint"] != d["checkpoint"]
        or b["c4"] != d["c4"]
        or b["corpus"] != d["corpus"]
        or b["allocated_exit"]
        or b["xids"]
        or b["nvml_xids"]
        or "error" in b
    ):
        raise RuntimeError("Gate B provenance")
    cache = torch.load(CKPT, map_location="cpu", weights_only=True)
    with safe_open(v.MODEL / "model.safetensors", framework="pt", device="cpu") as f:
        emb = v.weight(f, "embed_tokens", "cuda")
        ln = v.weight(f, "norm", "cuda")
        aux = [v.auxiliary(f, l) for l in range(28)]
    ids = validation(d)
    intervene(mon, d, cache, aux, emb, ln, ids)
    clean()
    compare_sets(mon, d, cache, splits, aux, emb, ln, ids)
