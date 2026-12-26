"""W6-B. W4-A native writes and paired AdamW trajectories. Optional output path."""
import gc
import hashlib
import importlib.util
import json
import math
import multiprocessing as mp
import os
from pathlib import Path
import statistics
import sys
from concurrent.futures import ProcessPoolExecutor

if (os.getenv("CUDA_VISIBLE_DEVICES") != "" or os.getenv("HF_HUB_OFFLINE") != "1"
        or os.getenv("ALETHEIA_RESOURCE_GUARD_ACTIVE") != "1"):
    raise RuntimeError("Requires CPU-only offline host_resource_guard")
os.environ.update(OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1",
                  TOKENIZERS_PARALLELISM="false", HF_DATASETS_OFFLINE="1")

import numpy as np
import torch
from torch import nn
from torch.nn import functional as F

torch.set_num_threads(1)
torch.use_deterministic_algorithms(True)
ROOT = Path(__file__).resolve().parents[1]
D, L, H, N, B, S = 32, 4, 2, 12, 16, 200
T = 2*N-1


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def digest(*ts):
    h = hashlib.sha256()
    for t in ts:
        h.update(t.detach().contiguous().numpy().tobytes())
    return h.hexdigest()


def average(rows):
    return {k: statistics.mean(r[k] for r in rows if r[k] is not None)
            if any(r[k] is not None for r in rows) else None for k in rows[0]}


def dot(a, b):
    return (a*b).sum(-1)


def cos(a, b):
    return float(dot(F.normalize(a, dim=-1), F.normalize(b, dim=-1)).mean())


def centered(a):
    return a - a.mean(0)


def norm(a):
    return a.norm(dim=-1)


def linear(d, e):
    m = nn.Linear(d, e, bias=False)
    nn.init.normal_(m.weight, std=.02)
    return m


class Block(nn.Module):
    def __init__(self):
        super().__init__()
        self.pre = nn.RMSNorm(D, eps=1e-6)
        self.qkv, self.out = linear(D, 3*D), linear(D, D)
        self.ff = nn.Sequential(nn.RMSNorm(D, eps=1e-6), linear(D, 3*D),
                                nn.GELU(), linear(3*D, D))

    def forward(self, x, rope, records):
        q, k, v = self.qkv(self.pre(x)).view(len(x), T, 3, H, D//H).permute(2, 0, 3, 1, 4)

        def rotate(t):
            u, w = t.chunk(2, -1)
            return t*rope[0] + torch.cat((-w, u), -1)*rope[1]

        z = F.scaled_dot_product_attention(rotate(q), rotate(k), v, is_causal=True)
        a = self.out(z.transpose(1, 2).reshape_as(x))
        m = self.ff(x+a)
        if records is not None:
            records.append((x, a, m))
        return x+a+m


class Tiny(nn.Module):
    def __init__(self, v, seed):
        super().__init__()
        torch.random.default_generator.manual_seed(2070+seed)
        self.blocks = nn.ModuleList(Block() for _ in range(L))
        self.final = nn.RMSNorm(D, eps=1e-6)
        self.emb = nn.Embedding(v, D)
        with torch.no_grad():
            self.emb.weight.copy_(math.sqrt(D)*F.normalize(self.emb.weight))
        torch.random.default_generator.manual_seed(3090+seed)
        self.head = linear(D, v)
        phase = torch.outer(torch.arange(T), 10000.**(-torch.arange(8)/8)).repeat(1, 2)
        self.rope = phase.cos(), phase.sin()

    def forward(self, tokens, records=None):
        h = self.emb(tokens)
        for block in self.blocks:
            h = block(h, self.rope, records)
        return self.head(self.final(h))


def language(v, count, seed):
    # Matched uniform draws across V. At each transition mix a fixed bigram with Zipf(1).
    g = torch.Generator().manual_seed(seed)
    successor = torch.randperm(v, generator=torch.Generator().manual_seed(730))
    cdf = (1./torch.arange(1, v+1, dtype=torch.float64)).cumsum(0)
    ranks = torch.searchsorted(cdf/cdf[-1], torch.rand(count, N, generator=g).double())
    use_edge = torch.rand(count, N, generator=g) < .35
    for i in range(1, N):
        ranks[:, i] = torch.where(use_edge[:, i], successor[ranks[:, i-1]], ranks[:, i])
    return ranks.repeat(1, 2), successor


@torch.no_grad()
def evaluate(net, seq, edge):
    records = []
    logits = net(seq[:, :-1], records)
    y = seq[:, 1:]
    ce = F.cross_entropy(logits.transpose(1, 2), y, reduction="none")
    hit = (logits.argmax(-1) == y).double()
    # Exclude the restart. Score copy targets even when the bigram rule fails.
    surprise = y[:, N:] != edge[seq[:, N:-1]]
    layers = []
    for block, (x, a, m) in zip(net.blocks, records):
        base = block.ff(x).double()
        swap = block.ff(x+a.roll(1, 0)).double()
        x, a, m = x.double(), a.double(), m.double()
        aa, mm = (u[:, 1:].flatten(0, 1) for u in (a, m))
        p, q = (dot(u, F.normalize(x, dim=-1)) for u in (a, m))
        au, mu = F.normalize(a, dim=-1), F.normalize(m, dim=-1)
        n_common, n_fluct = common_split(aa, mm)
        denom = norm(aa)*norm(mm)
        n_response = dot(aa, mm-rearrange(base))/denom
        n_matched = dot(aa, mm-rearrange(swap))/denom
        layers.append(dict(nonbos_common=n_common, nonbos_fluct=n_fluct,
                           nonbos_response=float(n_response.mean()), nonbos_gap=float(n_matched.mean()),
                           common=float(au.mean((0, 1)) @ mu.mean((0, 1))), raw=cos(a, m), nonbos=cos(aa, mm),
                           centered=cos(centered(aa), centered(mm)),
                           bigram=cos(a[:, :N-1], m[:, :N-1]),
                           copy=cos(a[:, N:], m[:, N:]),
                           cross=float(2*(p*q).sum()/(p.square()+q.square()).sum()),
                           response=float((dot(a, m-base)/(norm(a)*norm(m))).mean())))
    return dict(ce=float(ce.mean()), bigram_ce=float(ce[:, :N-1].mean()),
                copy_ce=float(ce[:, N:].mean()), copy_acc=float(hit[:, N:].mean()),
                surprise_copy_acc=float(hit[:, N:][surprise].mean()),
                layers=layers, **average(layers))


def train(spec):
    v, wd, seed, active = spec
    steps = 2*S
    seq, edge = language(active, steps*B, 8100+seed)
    val, _ = language(active, 256, 9200)
    overlap = len(set(map(tuple, val.tolist())) & set(map(tuple, seq.tolist())))
    check(overlap == 0, "repeated validation sequence")
    net = Tiny(v, seed)
    if active != v:
        same = Tiny(active, seed)
        with torch.no_grad():
            net.emb.weight[:active].copy_(same.emb.weight)
            net.head.weight[:active].copy_(same.head.weight)
    info = dict(v=v, active=active, wd=wd, seed=seed, ratio=v/D, body=digest(*net.blocks.parameters()),
                active_init=digest(net.emb.weight[:active], net.head.weight[:active]),
                initial=digest(*net.parameters()), data=digest(seq), validation=digest(val),
                seen=len(seq.unique()), checkpoints={})
    aux = [p for name, p in net.named_parameters() if p.ndim == 1 or not name.startswith("blocks")]
    body = [p for p in net.blocks.parameters() if p.ndim == 2]
    opt = torch.optim.AdamW([dict(params=body, peak=.003), dict(params=aux, peak=.007)],
                            weight_decay=wd, betas=(.9, .95), fused=True)
    for i in range(steps+1):
        if i in (0, S//2, S, 2*S):
            info["checkpoints"][str(i)] = evaluate(net, val, edge)
        if i == steps:
            break
        batch = seq[i*B:(i+1)*B]
        opt.zero_grad(set_to_none=True)
        loss = F.cross_entropy(net(batch[:, :-1]).transpose(1, 2), batch[:, 1:])
        loss.backward()
        for group in opt.param_groups:
            group["lr"] = group["peak"]*min(1., (i+1)/15)
        opt.step()
    return info


def sweep():
    cells = [(v, .1) for v in (16, 32, 128, 512)] + [(128, 0.), (128, .5)]
    cells = [(v, wd, v) for v, wd in cells] + [(512, .1, 16)]
    specs = [(v, wd, seed, active) for v, wd, active in cells for seed in (0, 1)]
    specs.sort(key=lambda t: -t[0])
    with ProcessPoolExecutor(max_workers=7, mp_context=mp.get_context("fork")) as pool:
        runs = list(pool.map(train, specs))
    for seed in (0, 1):
        same = [r for r in runs if r["seed"] == seed]
        check(len({r["body"] for r in same}) == 1, "body init")
        for key in ("data", "validation", "initial"):
            check(len({r[key] for r in same if r["v"] == 128}) == 1, key)
        for key in ("data", "validation", "active_init"):
            check(len({r[key] for r in same if r["active"] == 16}) == 1, "padding control")
    means = []
    for v, wd, active in cells:
        for step in (S, 2*S):
            pair = [r["checkpoints"][str(step)] for r in runs if (r["v"], r["wd"], r["active"]) == (v, wd, active)]
            check(len(pair) == 2, "seed count")
            means.append(dict(v=v, active=active, wd=wd, step=step, seeds=[r["raw"] for r in pair],
                              **average([{k:x for k,x in r.items() if k != "layers"} for r in pair])))
    return dict(d=D, depth=L, heads=H, batch=B, period=N, steps=S, runs=runs, means=means)


def basis(h, k):
    """Leading right singular vectors via the token Gram matrix."""
    _, u = np.linalg.eigh((h @ h.T).numpy())
    v = F.normalize(torch.from_numpy(u[:, :-k-1:-1].copy()).T @ h)
    check((v @ v.T - torch.eye(k)).abs().max() < 1e-7, "singular basis")
    return v


def subspaces(a, m, h):
    # All tensors flattened and FP64. Keep both energy-weighted and equal-token scores.
    v = basis(h, 16)
    prod = norm(a)*norm(m)
    total = dot(a, m)
    out = dict(dot=float(total.mean()), raw=cos(a, m))
    for k in (1, 4, 16):
        p = v[:k]
        ap, mp = a @ p.T, m @ p.T
        at, mt = a-ap @ p, m-mp @ p
        top, tail = dot(ap, mp), dot(at, mt)
        check(((top+tail-total)/prod).abs().max() < 1e-7, "projection split")
        out.update({f"k{k}_{key}": value for key, value in dict(
            h_energy=float((h @ p.T).square().sum()/h.square().sum()),
            top_dot=float(top.mean()), tail_dot=float(tail.mean()),
            top=float((top/prod).mean()), tail=float((tail/prod).mean()),
            top_cos=cos(ap, mp), tail_cos=cos(at, mt)).items()})
    return out


def compare(x, a, m, prev, nxt):
    return dict(raw=cos(a, m), incoming_a=cos(x, a), incoming_m=cos(x, m),
                prev=cos(a, prev) if prev is not None else None,
                next=cos(a, nxt) if nxt is not None else None)


def rearrange(t):
    return None if t is None else t[:, 1:].flatten(0, 1).double()


def common_split(a, m):
    # Exact additive terms of the mean cosine use row-normalized writes.
    au, mu = F.normalize(a), F.normalize(m)
    common = float(au.mean(0) @ mu.mean(0))
    fluct = float(dot(centered(au), centered(mu)).mean())
    check(abs(common+fluct-cos(a, m)) < 1e-10, "common split")
    return common, fluct


def anatomy(x, a, m, y, prev, nxt, base, swap):
    all_pos = [t.flatten(0, 1).double() if t is not None else None for t in (x, a, m, prev, nxt)]
    whole = compare(*all_pos)
    whole["pos0"] = cos(a[:, 0].double(), m[:, 0].double())
    whole.update(subspaces(all_pos[1], all_pos[2], y.flatten(0, 1).double()))
    x, a, m, prev, nxt, y, base, swap = map(rearrange, (x, a, m, prev, nxt, y, base, swap))
    non = compare(x, a, m, prev, nxt)
    non.update(subspaces(a, m, y))
    ac, mc = centered(a), centered(m)
    # One common centered PCA axis for the two write clouds.
    pc = basis(torch.cat((ac, mc)), 1)
    def drop(t):
        return t - (t @ pc.T) @ pc
    prod = norm(a)*norm(m)
    gain = dot(a, m-base)/norm(a).square()
    ma, mm = a.mean(0), m.mean(0)
    au, mu = F.normalize(a), F.normalize(m)
    common, fluct = common_split(a, m)
    check(abs(float(ma @ mm + dot(ac, mc).mean())-non["dot"]) < 1e-9*(1+abs(non["dot"])),
          "mean dot split")

    def contribution(t):
        return float((dot(a, t)/prod).mean())

    # Null averages all wrong prompts at the same position, preserving position means.
    def mismatched(u, w):
        u, w = [F.normalize(t).reshape(16, -1, t.size(-1)) for t in (u, w)]
        return float((dot(u, w.sum(0)-w)/15).mean())
    non.update(gain=float(gain.mean()), opposing_fraction=float((gain < 0).double().mean()),
               centered=cos(ac, mc), pc1_removed=cos(drop(a), drop(m)),
               centered_pc1_removed=cos(drop(ac), drop(mc)),
               mean_dot=float(ma @ mm), centered_dot=float(dot(ac, mc).mean()),
               common=common, fluct=fluct, mismatch=mismatched(a, m),
               centered_mismatch=mismatched(ac, mc), base_cos=cos(a, base),
               swap_cos=cos(a, swap), baseline=contribution(base),
               response=contribution(m-base), swap_response=contribution(swap-base),
               matched_gap=contribution(m-swap),
               radial=float((dot(au, F.normalize(x))*dot(mu, F.normalize(x))).mean()))
    check(abs(non["baseline"]+non["response"]-non["raw"]) < 1e-10, "response split")
    return dict(all=whole, nonbos=non)


def local(stem):
    spec = importlib.util.spec_from_file_location(stem, ROOT/(stem+".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@torch.inference_mode()
def live(name, old, w, b):
    hone = name == "hone"
    path = Path(old["path"])
    check(path.is_dir(), "offline snapshot")
    tok, model = w.load_hf(str(path), hone)
    check(all(p.device.type == "cpu" for p in model.parameters()), "CPU")
    ids = torch.tensor(old["tokens"])
    check(len(ids) == 16 and ids.tolist() == [tok.encode(t)[:ids.size(1)] for t in b.PROMPTS],
          "W4-A prompts")
    blocks = model.blocks if hone else model.model.layers
    writes, hooks = [], []

    def capture(mod, args, out):
        writes.append(out)

    for block in blocks:
        pair = (block.wo, block.w_down) if hone else (block.self_attn.o_proj, block.mlp.down_proj)
        hooks.extend(module.register_forward_hook(capture) for module in pair)
    try:
        states = b.trace(model, ids, hone)[0]
    finally:
        for hook in hooks:
            hook.remove()
    check(len(writes) == 2*len(states) == 2*len(old["layers"]), "write count")
    cfg, t = model.config, ids.size(1)
    angles = (model.forward.__globals__["_get_rope"](cfg.max_seq_len, cfg.d_model//cfg.n_heads,
                                                     cfg.rope_theta, ids.device) if hone else
              model.model.rotary_emb(states[0][0], torch.arange(t)[None, :]))
    mask = torch.full((1, 1, t, t), torch.finfo(torch.float32).min).triu(1)
    rows = []
    for i, (x, y) in enumerate(states):
        block = blocks[i % len(blocks)]
        a, m = writes[2*i:2*i+2]
        check(torch.equal(x+a+m, y), "native residual")

        def mlp(z):
            if hone:
                u = block.norm2(z)
                return block.w_down(F.silu(block.w_gate(u))*block.w_up(u))
            return block.mlp(block.post_attention_layernorm(z))

        check(torch.equal(mlp(x+a), m), "native MLP replay")
        base = mlp(x)
        swap = mlp(x+a.roll(1, 0))
        row = anatomy(x, a, m, y, writes[2*i-1] if i else None,
                      writes[2*i+3] if i+1 < len(states) else None, base, swap)
        # Mute one value only, keeping all Q/K scores and the upstream stream fixed.
        vproj, oproj = (block.wv, block.wo) if hone else (block.self_attn.v_proj, block.self_attn.o_proj)
        for pos in (0, 1):
            def mute(mod, args, out):
                z = out.clone()
                z[:, pos] = 0
                return z
            altered = []
            hv = vproj.register_forward_hook(mute)
            ho = oproj.register_forward_hook(lambda mod, args, out: altered.append(out))
            try:
                edited = (block(x, *angles) if hone else
                          block(x, position_embeddings=angles, attention_mask=mask))
            finally:
                hv.remove()
                ho.remove()
            changed = altered[0]
            edited_m = mlp(x+changed)
            check(torch.equal(edited, x+changed+edited_m), "edited block")
            if pos == 0:
                check(float(norm(changed[:, 0]).max()) < 1e-6, "value mute")
            else:
                check(torch.allclose(changed[:, 0], a[:, 0], atol=1e-5), "future value leakage")
            row["nonbos"][f"mute_v{pos}"] = cos(rearrange(changed), rearrange(edited_m))
        ref = old["layers"][i]["trained"]
        error = max(abs(row["all"]["raw"]-ref["cos"]), abs(row["nonbos"]["raw"]-ref["cos_no_first"]))
        check(error < 1e-6, "W4-A mismatch")
        rows.append(dict(layer=i, replay_error=error, **row))
    cut = old["mid_cut"]
    def summarize(part):
        return {scope: average([r[scope] for r in part]) for scope in ("all", "nonbos")}
    return dict(path=str(path), tokens=ids.tolist(), bos_id=tok.bos_token_id,
                bos_count=int((ids[:, 0] == tok.bos_token_id).sum()) if tok.bos_token_id is not None else 0,
                d=old["d"], mid_cut=cut, layers=rows, mid=summarize(rows[cut:-cut]),
                full=summarize(rows), w4a_nulls={k:old["mid"][k]["cos"] for k in ("fresh", "perm")})


def main():
    prior = ROOT/"w4a_results.json"
    check(sha(prior) == "86c444b79c74857fff942efa20a247f7ba5d6e020e4279933ea214661d82da90", "W4-A hash")
    synthetic = sweep()
    print("Synthetic complete", flush=True)
    b = local("probe_w3b_causal_cathedral_surgery")
    w = local("probe_w2c_universal_cathedral")
    import transformers
    torch.set_num_threads(4)
    models = {}
    for name, old in json.loads(prior.read_text())["models"].items():
        models[name] = live(name, old, w, b)
        print(name, models[name]["mid"]["all"]["raw"], flush=True)
        gc.collect()
    files = [prior, Path(b.__file__), Path(w.__file__), Path(__file__)]
    result = dict(inputs={p.name:sha(p) for p in files}, models=models, synthetic=synthetic,
                  versions=[sys.version.split()[0], torch.__version__, np.__version__, transformers.__version__])
    dest = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT/"w6b_results.json"
    dest.write_text(json.dumps(result, sort_keys=True, indent=1, allow_nan=False)+"\n")


if __name__ == "__main__":
    main()
