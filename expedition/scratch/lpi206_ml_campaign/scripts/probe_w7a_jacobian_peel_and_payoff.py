"""W7-A. CPU-only, offline. Optional argument overrides JSON destination."""
import ast
import gc
import importlib.util
import json
import math
import multiprocessing as mp
import os
from pathlib import Path
import sys
import time
from concurrent.futures import ProcessPoolExecutor

start = time.perf_counter()
ROOT = Path(__file__).resolve().parents[1]
if any(os.getenv(k) != v for k, v in dict(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1",
       PYTHONDONTWRITEBYTECODE="1", ALETHEIA_RESOURCE_GUARD_ACTIVE="1").items()):
    raise RuntimeError("Run offline under host_resource_guard")
spec = importlib.util.spec_from_file_location("w6", ROOT/"scripts/probe_w6b_negative_homeostasis_origin.py")
w6 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w6)
import numpy as np
import torch
from torch import nn
from torch.nn import functional as F

check, avg, dot, norm = w6.check, w6.average, w6.dot, w6.norm
D = w6.D = 64
H = w6.H = 4
V, S, B = 512, w6.S, w6.B
SEEDS = [7101, 7102, 7103, 7104]
CELLS = ["AdamW_std", "AdamW_shell", "Muon_std", "Muon_shell"]
PRIOR = ROOT/"w6b_results.json"


def status(msg):
    print(f"{time.perf_counter()-start:.3f}s {msg}", flush=True)


def rng(seed):
    return torch.Generator().manual_seed(seed)


def kl(base, new):
    # Chunk the vocabulary-heavy live outputs.
    parts = []
    for p, q in zip(base.split(2), new.split(2)):
        lp, lq = p.double().log_softmax(-1), q.double().log_softmax(-1)
        parts.append((lp.exp()*(lp-lq)).sum(-1))
    z = torch.cat(parts)
    check(z.min() > -1e-10 and torch.isfinite(z).all(), "KL")
    return z


def energy(h, basis):
    e = (h @ basis.T).square().sum(0)/h.square().sum()
    return dict(top1=float(e[0]), top16=float(e.sum()))


def scale(z, a):
    return F.normalize(z, dim=-1)*norm(a).unsqueeze(-1)


def invr(x, eps):
    return (x.square().mean(-1, keepdim=True)+eps).rsqrt()


def gain(v, r):
    return dot(v, r)/dot(v, v)


class Tiny(w6.Tiny):
    def __init__(self, seed, shell):
        # W6-B init order and RNG streams, with access to the pre-shell draw.
        nn.Module.__init__(self)
        torch.random.default_generator.manual_seed(2070+seed)
        self.blocks = nn.ModuleList(w6.Block() for _ in range(w6.L))
        self.final = nn.RMSNorm(D, eps=1e-6)
        self.emb = nn.Embedding(V, D)
        with torch.no_grad():
            if shell:
                self.emb.weight.copy_(math.sqrt(D)*F.normalize(self.emb.weight))
            else:
                self.emb.weight.mul_(.02)
        torch.random.default_generator.manual_seed(3090+seed)
        self.head = w6.linear(D, V)
        phase = torch.outer(torch.arange(w6.T), 10000.**(-torch.arange(8)/8)).repeat(1, 2)
        self.rope = phase.cos(), phase.sin()


@torch.no_grad()
def muon(groups, lr):
    # W5-A update with W6-B's decay, acting on the actual packed QKV matrix.
    for params, momentum in groups:
        grad = torch.stack([p.grad for p in params])
        momentum.mul_(.95).add_(grad)
        x = grad.add(momentum, alpha=.95)
        r, c = x.shape[-2:]
        if r > c:
            x = x.mT
        x = x/(x.norm(dim=(-2, -1), keepdim=True)+1e-7)
        for _ in range(5):
            g = x @ x.mT
            x = 3.4445*x + (-4.775*g + 2.0315*(g @ g)) @ x
        torch._foreach_mul_(params, 1-lr*.1)
        torch._foreach_add_(params, (x.mT if r > c else x).unbind(),
                            alpha=-lr*math.sqrt(max(1, r/c)))


def tiny_layer(block, rec, i):
    x, a, m = rec
    raw = w6.cos(a.double(), m.double())
    h = (x+a+m).flatten(0, 1).double()

    def axes(y):
        return torch.linalg.eigh(y.T @ y).eigenvectors[:, -16:].flip(1).T

    whole = energy(h, axes(h))
    x, a, m = [t[:, 1:].flatten(0, 1) for t in rec]
    h = (x+a+m).double()
    p = axes(h)
    ff = block.ff
    base = ff(x).double()
    inv = invr(x, ff[0].eps)
    a, m = a.double(), m.double()

    def frozen(v):
        out = ff[1:](((x+v.float())*inv)*ff[0].weight)
        return float(gain(v, out.double()-base).mean())

    iso, tail = [], []
    for seed in SEEDS:
        z = torch.randn(a.shape, generator=rng(seed+100*i), dtype=torch.float64)
        iso.append(frozen(scale(z, a)))
        tail.append(frozen(scale(z-(z @ p.T) @ p, a)))
    o = block.out.weight.double().T.reshape(H, 16, D).mT
    v = block.qkv.weight[2*D:].double().view(H, 16, D)
    ov = o @ v
    skew = ((ov-ov.mT)/2).square().sum((1, 2))/ov.square().sum((1, 2))
    eig = torch.linalg.eigvals(v @ o)
    re, im = eig.real.abs().amax(1), eig.imag.abs().amax(1)
    check(im.min() > 0, "undefined head ratio")
    return dict(raw=raw, noninitial=w6.cos(a, m), centered=w6.cos(w6.centered(a), w6.centered(m)),
                nat=float(gain(a, m-base).mean()), frz=frozen(a), iso=sum(iso)/4, tail=sum(tail)/4,
                all_top1=whole["top1"], all_top16=whole["top16"], **energy(h, p),
                skew=float(skew.mean()), re_im=float((re/im).mean()))


@torch.no_grad()
def evaluate(net, val):
    rec = []
    tokens, gold = val[:, :-1], val[:, 1:]
    clean = net(tokens, rec)
    hit = (clean.argmax(-1) == gold).double()
    layers = [tiny_layer(b, r, i) for i, (b, r) in enumerate(zip(net.blocks, rec))]
    metrics = dict(ce=float(F.cross_entropy(clean.transpose(1, 2), gold)), acc=float(hit.mean()),
                   copy_acc=float(hit[:, w6.N:].mean()), **avg(layers))
    # W5-A full = every linear including the vocabulary head.
    mats = {m:m.weight.clone() for m in net.modules() if isinstance(m, nn.Linear)}
    check(len(mats) == 17, "PTQ scope")
    edges = set(net.blocks[0].modules()) | set(net.blocks[3].modules())
    for mode in ("full4", "qk8", "cathedral5"):
        for mod, w in mats.items():
            qmax = torch.full_like(w[:, :1], 15 if mode == "cathedral5" and mod in edges else 7)
            if mode == "qk8" and mod is net.blocks[0].qkv:
                qmax[:2*D] = 127
            unit = w.abs().amax(1, keepdim=True)/qmax
            mod.weight.copy_((w/unit).round().clamp(-qmax, qmax)*unit)
        logits = net(tokens)
        metrics[mode] = float(kl(clean, logits).mean())
        metrics[mode+"_acc"] = float((logits.argmax(-1) == gold).double().mean())
    for mod, w in mats.items():
        mod.weight.copy_(w)
    check(torch.equal(net(tokens), clean), "PTQ restore")
    return metrics, layers


def train(task):
    cell, seed = task
    seq, _ = w6.language(V, 2*S*B, 8100+seed)
    val, _ = w6.language(V, 256, 9200)
    check(not set(map(tuple, val.tolist())).intersection(map(tuple, seq.tolist())), "overlap")
    net = Tiny(seed, cell.endswith("shell"))
    run = dict(cell=cell, seed=seed, data=w6.digest(seq), val=w6.digest(val),
               init=w6.digest(*net.parameters()), body=w6.digest(*net.blocks.parameters(), net.head.weight),
               radius=float(norm(net.emb.weight.detach()).mean()))
    shapes, aux = {}, []
    for name, p in net.named_parameters():
        if name.startswith("blocks.") and p.ndim == 2:
            shapes.setdefault(p.shape, []).append(p)
        else:
            aux.append(p)
    groups = [dict(params=aux, peak=.007)]
    mu = []
    for params in shapes.values():
        if cell.startswith("Muon"):
            mu.append((params, torch.zeros_like(torch.stack(params))))
        else:
            groups.append(dict(params=params, peak=.003))
    opt = torch.optim.AdamW(groups, weight_decay=.1, betas=(.9, .95), fused=True)
    for step, batch in enumerate(seq[:S*B].split(B), 1):
        net.zero_grad(set_to_none=True)
        loss = F.cross_entropy(net(batch[:, :-1]).transpose(1, 2), batch[:, 1:])
        loss.backward()
        warm = min(1., step/15)
        for group in opt.param_groups:
            group["lr"] = group["peak"]*warm
        opt.step()
        muon(mu, .022*warm)
    run["metrics"], run["layers"] = evaluate(net, val)
    return run


def sweep(old):
    jobs = [(cell, seed) for cell in reversed(CELLS) for seed in (0, 1)]
    with ProcessPoolExecutor(max_workers=8, mp_context=mp.get_context("fork")) as pool:
        runs = list(pool.map(train, jobs))
    for run in runs:
        ref = next(t for t in old["runs"] if t["v"] == t["active"] == V and t["seed"] == run["seed"])
        check(run["data"] == ref["data"] and run["val"] == ref["validation"], "W6-B data")
    for seed in (0, 1):
        rows = [r for r in runs if r["seed"] == seed]
        check(len({r["body"] for r in rows}) == 1, "body pairing")
        for emb in ("std", "shell"):
            check(len({r["init"] for r in rows if r["cell"].endswith(emb)}) == 1, "optimizer pairing")
    return dict(runs=runs, means={c:avg([r["metrics"] for r in runs if r["cell"] == c]) for c in CELLS},
                d=D, heads=H, v=V, steps=S, batch=B, depth=w6.L, wd=.1)


def parts(block, hone):
    if hone:
        return block.norm2, block.w_gate, block.w_up, block.w_down, block.wo
    m = block.mlp
    return block.post_attention_layernorm, m.gate_proj, m.up_proj, m.down_proj, block.self_attn.o_proj


def mlp(block, x, hone):
    n, gate, up, down, _ = parts(block, hone)
    u = n(x)
    return down(F.silu(gate(u))*up(u))


def score(t):
    return dict(mean=float(t.mean()), neg=float((t < 0).double().mean()))


def directions(x, a, h, i):
    p = w6.basis(h, 16)
    rot = a.view(16, -1, a.size(-1)).roll(1, 0).reshape_as(a)
    z = [torch.randn(a.shape, dtype=a.dtype, generator=rng(seed+100*i)) for seed in SEEDS]
    top = (z[0] @ p.T) @ p
    vs = torch.stack([a]+[scale(t, a) for t in [rot, z[0]-top, top, *z]])
    check((norm(vs)/norm(a)-1).abs().max() < 1e-10, "direction norm")
    check(((F.normalize(vs[2]) @ p.T).abs().max() < 1e-8), "tail projection")
    return vs, energy(h, p)


def peel(block, hone, i, physical, rec, ref):
    x, a, m, h = rec
    check(torch.equal(x+a+m, h) and torch.equal(mlp(block, x+a, hone), m), "live replay")
    n, gate, up, down, _ = parts(block, hone)
    eps = n.eps if hone else n.variance_epsilon
    base = mlp(block, x, hone)
    ix, iy = invr(x, eps), invr(x+a, eps)
    check(torch.equal(n(x), (x*ix)*n.weight), "normalization")
    def fixed(u, r):
        z = (u*r)*n.weight
        return down(F.silu(gate(z))*up(z))
    frozen, radial = fixed(x+a, ix), fixed(x, iy)
    flat = w6.rearrange
    x, a, m, h, base, frozen, radial = map(flat, (x, a, m, h, base, frozen, radial))
    nat, frz, rms = [gain(a, out-base) for out in (m, frozen, radial)]
    direct = dict(nat=score(nat), frz=score(frz), rms=score(rms), interaction=score(nat-frz-rms))
    check(abs(float(nat.mean())-ref["gain"]) < 1e-6 and
          abs(direct["nat"]["neg"]-ref["opposing_fraction"]) < 1e-10, "W6-B gain")
    # A negative longitudinal gain alone need not shorten the residual difference.
    stretch = norm(a+(m-base))/norm(a)
    vs, shares = directions(x, a, h, i)
    check(abs(shares["top16"]-ref["k16_h_energy"]) < 1e-7, "W6-B basis")
    # Project through W_down^T once per direction. W_down[:,perm]^T v indexes
    # those same coordinates by perm. All paths share the two input projections.
    inv = invr(x, eps)
    inputs = (torch.cat([x[None], vs])*inv*n.weight.double()).float().flatten(0, 1)
    check(all(getattr(mod, "bias", None) is None for mod in (up, gate, down)), "bias")
    g, dg = gate(inputs).view(9, len(a), -1).split([1, 8])
    u, du = up(inputs).view(9, len(a), -1).split([1, 8])
    weight = down.dequant_weight(torch.float32) if hone else down.weight
    proj = (vs.flatten(0, 1).float() @ weight).view_as(dg)
    perm = torch.randperm(weight.size(1), generator=rng(72000+physical))
    proj_perm = proj.index_select(-1, perm)
    den = dot(vs, vs)
    origin = F.silu(g)*u
    out = {}

    def record(key, diff, step=1.):
        for suffix, w in (("", proj), ("_perm", proj_perm)):
            gains = (diff*w).sum(-1, dtype=torch.float64)/(step*den)
            row = {k:score(t) for k, t in zip(("a", "rot", "tail", "top"), gains[:4])}
            row["iso"] = score(gains[4:])
            row["iso_draws"] = gains[4:].mean(1).tolist()
            out[key+suffix] = row
        return (diff[0]*proj[0]).sum(-1, dtype=torch.float64)/(step*den[0])

    # Exact differential of SwiGLU, alongside the requested forward differences.
    sig = g.sigmoid()
    record("J_frz", (sig*(1+g*(1-sig))*u)*dg + F.silu(g)*du)
    errors = {}
    for step, size in [(1., "finite"), (.01, "small")]:
        ratio = (invr(x+step*vs, eps)/inv).float()
        gs, us = g+step*dg, u+step*du
        for kind, diff, target in (("frz", F.silu(gs)*us-origin, frz),
                                    ("nat", F.silu(gs*ratio)*(us*ratio)-origin, nat)):
            key = size+"_"+kind
            actual = record(key, diff, step)
            if step == 1.:
                errors[kind] = float((actual-target).abs().max())
                check(errors[kind] < 2e-4, "factored vs direct")
                out[key]["a"] = score(target)
    return dict(call=i, eps=eps, direct=direct, basis=shares, probes=out,
                stretch=float(stretch.mean()), expanding=float((stretch > 1).double().mean()),
                max_abs_error=errors)


def summarize(rows):
    probes = {}
    for key in rows[0]["probes"]:
        data = [r["probes"][key] for r in rows]
        row = {k:avg([d[k] for d in data]) for k in ("a", "rot", "iso", "tail", "top")}
        row["iso_draws"] = np.mean([d["iso_draws"] for d in data], axis=0).tolist()
        for l, r in (("a", "rot"), ("a", "tail"), ("rot", "tail"), ("a", "iso")):
            row[l+"_lt_"+r] = sum(d[l]["mean"] < d[r]["mean"] for d in data)
        probes[key] = row
    return dict(probes=probes, direct={k:avg([r["direct"][k] for r in rows]) for k in rows[0]["direct"]},
                basis=avg([r["basis"] for r in rows]),
                **avg([{k:r[k] for k in ("stretch", "expanding")} for r in rows]))


@torch.inference_mode()
def live(name, old, w, prompts):
    hone = name == "hone"
    tok, model = w.load_hf(old["path"], hone)
    ids = torch.tensor(old["tokens"])
    check(len(ids) == 16 and ids.tolist() == [tok.encode(t)[:ids.size(1)] for t in prompts], "tokens")
    check(all(p.device.type == "cpu" for p in model.parameters()), "device")
    if hone:
        for mod in model.modules():
            if hasattr(mod, "dequant_weight"):
                matrix = mod.dequant_weight(torch.float32)
                mod.dequant_weight = lambda dtype, w=matrix: w.to(dtype)
    blocks = model.blocks if hone else model.model.layers
    count, cut = len(old["layers"]), old["mid_cut"]
    middle = range(cut, count-cut)
    hooks, recs, lengths = [], [], []
    # Hooks count invocations, including both Hone traversals. Compute f(x)
    # after the native down hook has returned, avoiding recursive edits.
    def attention(mod, args, out):
        state["a"] = out

    def write(mod, args, out):
        state["m"] = out

    def finish(block, args, out):
        x, a, m = args[0], state["a"], state["m"]
        i = state["i"]
        state["i"] += 1
        if i in middle:
            if state["mode"] == "base":
                recs.append((x, a, m, out))
            else:
                aa, xx = a[:, 1:].double(), x[:, 1:].double()
                if state["mode"] == "cancel_off":
                    r = m[:, 1:].double()-mlp(block, x, hone)[:, 1:].double()
                    delta = -gain(aa, r).clamp_max(0).unsqueeze(-1)*aa
                    lengths.append(norm(delta))
                else:
                    u = F.normalize(aa, dim=-1)
                    v = F.normalize(xx-dot(xx, u).unsqueeze(-1)*u, dim=-1)
                    z = torch.randn(u.shape, generator=rng(73000+i), dtype=u.dtype)
                    z = z-dot(z, u).unsqueeze(-1)*u-dot(z, v).unsqueeze(-1)*v
                    z = F.normalize(z, dim=-1)
                    check(max(dot(z, q).abs().max() for q in (u, F.normalize(xx, dim=-1))) < 1e-10,
                          "orthogonality")
                    target = lengths[i-cut]
                    delta = z*target.unsqueeze(-1)
                    check(torch.allclose(norm(delta), target, atol=1e-12, rtol=1e-12), "matched length")
                edited = m.clone()
                edited[:, 1:] += delta.float()
                out = x+a+edited
        state["last"] = out
        return out

    for block in blocks:
        _, _, _, d, o = parts(block, hone)
        hooks.extend([o.register_forward_hook(attention), d.register_forward_hook(write),
                      block.register_forward_hook(finish)])
    behavior = {}
    try:
        for mode in ("base", "cancel_off", "matched_orth_null"):
            state = dict(i=0, mode=mode)
            logits = model(ids, use_cache=True).logits
            check(state["i"] == count and logits.size(1) == ids.size(1), "forward coverage")
            residual = norm(state["last"].double())
            if mode == "base":
                clean, initial = logits, residual
            else:
                check(torch.equal(logits[:, 0], clean[:, 0]), "position zero changed")
                div = kl(clean[:, 1:], logits[:, 1:])
                ratio = residual[:, 1:]/initial[:, 1:]
                behavior[mode] = dict(kl=float(div.mean()), norm_ratio=float(ratio.mean()),
                                      last_kl=float(div[:, -1].mean()), last_ratio=float(ratio[:, -1].mean()),
                                      prompt_kl=div.mean(1).tolist(), max_ratio=float(ratio.max()))
    finally:
        for hook in hooks:
            hook.remove()
    check(len(recs) == len(lengths) == len(middle), "middle coverage")
    status(name+" forwards")
    del clean, logits
    rows = [peel(blocks[i % len(blocks)], hone, i, i % len(blocks), rec,
                 old["layers"][i]["nonbos"]) for i, rec in zip(middle, recs)]
    status(name+" probes")
    return dict(path=old["path"], tokens=old["tokens"], mid_cut=cut, d=old["d"], layers=rows,
                mid=summarize(rows), behavior=behavior, n=len(rows)*len(ids)*(ids.size(1)-1))


def main():
    check(w6.sha(PRIOR) == "6f3da968bc22db8c94d071b700ca89dbc1ab695165710a7b27ae20ebc307a1da", "prior")
    old = json.loads(PRIOR.read_text())
    files = [Path(__file__), PRIOR, Path(w6.__file__), ROOT/"probe_w2c_universal_cathedral.py",
             ROOT/"probe_w3b_causal_cathedral_surgery.py"]
    hashes = {p.name:w6.sha(p) for p in files}
    for p in files[2:]:
        check(hashes[p.name] == old["inputs"][p.name], "helper provenance")
    check(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(files[0].read_text()))), "assert")
    torch.random.default_generator.manual_seed(7100)
    synthetic = sweep(old["synthetic"])
    status("training complete")
    b = w6.local("probe_w3b_causal_cathedral_surgery")
    w = w6.local("probe_w2c_universal_cathedral")
    import transformers
    torch.set_num_threads(6)
    models = {}
    for name in ("qwen05", "smollm2", "hone"):
        models[name] = live(name, old["models"][name], w, b.PROMPTS)
        gc.collect()
    result = dict(inputs=hashes, models=models, synthetic=synthetic, probe_seeds=SEEDS,
                  versions=[sys.version.split()[0], torch.__version__, np.__version__, transformers.__version__])
    dest = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT/"w7a_results.json"
    dest.write_text(json.dumps(result, sort_keys=True, indent=1, allow_nan=False)+"\n")
    status("saved")


if __name__ == "__main__":
    main()
