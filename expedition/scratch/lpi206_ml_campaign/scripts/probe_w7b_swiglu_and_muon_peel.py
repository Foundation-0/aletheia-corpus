"""Offline W7-B. Optional argument selects the JSON destination."""
import ast
import gc
import importlib.util
import json
import math
import multiprocessing as mp
import os
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import sys
import time

START = time.perf_counter()
ROOT = Path(__file__).resolve().parents[1]
if any(os.getenv(k) != v for k, v in dict(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1",
       PYTHONDONTWRITEBYTECODE="1", ALETHEIA_RESOURCE_GUARD_ACTIVE="1").items()):
    raise RuntimeError("Requires offline CPU host_resource_guard")
spec = importlib.util.spec_from_file_location("w7a", ROOT/"scripts/probe_w7a_jacobian_peel_and_payoff.py")
a7 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(a7)
import torch
import torch.nn.functional as F

w6, check, avg = a7.w6, a7.check, a7.avg
D, V, S, B = a7.D, a7.V, a7.S, a7.B
RATES = dict.fromkeys(a7.CELLS, .022) | {"Muon_shell_half": .011, "Muon_shell_75pct": .0165}
BLOCKS = ["L0", "L1", "L2", "L3"]
FULL = BLOCKS + ["lm_head"]
FRACTIONS = (1, 5, 10)
STEP = 1e-5


def status(msg):
    print(f"{time.perf_counter()-START:.3f}s {msg}", flush=True)


def train(job):
    cell, seed, reference = job
    shell = "shell" in cell
    seq, _ = w6.language(V, 2*S*B, 8100+seed)
    val, _ = w6.language(V, 256, 9200)
    net = a7.Tiny(seed, shell)
    metadata = dict(data=w6.digest(seq), val=w6.digest(val), init=w6.digest(*net.parameters()),
                    body=w6.digest(*net.blocks.parameters(), net.head.weight))
    check(all(v == reference[k] for k, v in metadata.items()), "W7-A inputs")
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
        a7.muon(mu, RATES[cell]*warm)
    metrics = evaluate(net, val, cell)
    if cell in a7.CELLS:
        for k in ("ce", "acc", "full4", "full4_acc", "cathedral5"):
            check(abs(metrics[k]-reference["metrics"][k]) < 1e-12, f"W7-A {cell} {seed} {k}")
    return dict(cell=cell, seed=seed, muon_lr=RATES[cell] if mu else None, **metadata,
                trained=w6.digest(*net.parameters()), metrics=metrics)


def quant(w, bits=4):
    q = 2**(bits-1)-1
    step = w.abs().amax(-1, keepdim=True)/q
    check(step.min() > 0, "empty group")
    return (w/step).round().clamp(-q, q)*step


def variants(w, idx):
    h = torch.ones(1, 1)
    while len(h) < D:
        h = torch.kron(h, torch.tensor([[1., 1.], [1., -1.]]))
    h = h/8
    sign = torch.randint(2, (w.size(1),), generator=a7.rng(77000+idx))*2-1
    r = torch.block_diag(*([h]*(w.size(1)//D)))*sign[:, None]
    check(torch.equal(r.T @ r, torch.eye(len(r))), "orthogonal")
    power = w.abs().amax(0).log2()
    scale = (power.mean()-power).round().exp2()
    check(torch.equal(w*scale/scale, w), "dyadic")
    return dict(full4=quant(w), hadamard=quant(w @ r) @ r.T,
                group16=quant(w.view(-1, 16)).view_as(w), dyadic=quant(w*scale)/scale)


def spectrum(w, q):
    s = torch.linalg.svdvals(w.double())
    p = s/s.sum()
    x = w.double()
    return dict(rank=float((-torch.special.xlogy(p, p).sum()).exp()),
                fro=float(x.norm()), crest=float(x.abs().max()/x.square().mean().sqrt()),
                noise=float((x-q.double()).square().sum()))


def summary(z, y):
    lp = z.double().log_softmax(-1)
    return dict(ce=float(F.cross_entropy(z.transpose(1, 2), y)),
                acc=float((z.argmax(-1) == y).double().mean()),
                entropy=float(-(lp.exp()*lp).sum(-1).mean()),
                logit_norm=float(z.double().norm(dim=-1).mean()))


def compare(z, q, y):
    # E||delta||^2 and local softmax Fisher energy, in chunks for cache locality.
    parts = []
    for u, v in zip(z.split(8), q.split(8)):
        u, v = u.double(), v.double()
        lp, lq = u.log_softmax(-1), v.log_softmax(-1)
        p, e = lp.exp(), v-u
        fish = (p*e.square()).sum(-1)-(p*e).sum(-1).square()
        parts.append(torch.stack(((p*(lp-lq)).sum(-1), e.square().sum(-1), fish/2), -1))
    out = torch.cat(parts).flatten(0, 1)
    check(out.min() >= -1e-10, "KL or variance")
    kl, mse, fisher = out.mean(0).tolist()
    return dict(kl=kl, mse=mse, fisher=fisher, acc=float((q.argmax(-1) == y).double().mean()))


def calibrated(z, q, y, scale):
    u = scale*z.double()
    ce = F.cross_entropy(u.flatten(0, 1), y.flatten())
    return dict(scale=scale, ce=float(ce), logit_norm=float(u.norm(dim=-1).mean()),
                **compare(u, scale*q.double(), y))


def ce_match(z, q, y, target):
    # Find the softened solution by safeguarded Newton steps. Same scale on clean and PTQ.
    u = z.flatten(0, 1).double()
    true = u.gather(1, y.reshape(-1, 1)).mean()
    lo, hi, s = 0., 1., .6
    for _ in range(20):
        lp = (s*u).log_softmax(-1)
        err = float(-lp.gather(1, y.reshape(-1, 1)).mean())-target
        if abs(err) < 1e-10:
            break
        if err > 0:
            lo = s
        else:
            hi = s
        slope = float((lp.exp()*u).sum(-1).mean()-true)
        guess = s-err/slope if slope else lo
        s = guess if lo < guess < hi else (lo+hi)/2
    result = calibrated(z, q, y, s)
    check(abs(result["ce"]-target) < 1e-9, "CE match")
    return result


@torch.no_grad()
def evaluate(net, val, cell):
    x, y = val[:, :-1], val[:, 1:]
    z = net(x)
    result = summary(z, y)
    mats = {f"L{i}.{k}":m.weight for i, b in enumerate(net.blocks) for k, m in
            zip(("qkv", "out", "ff_in", "ff_out"), (b.qkv, b.out, b.ff[1], b.ff[3]))}
    mats.update(lm_head=net.head.weight, embed=net.emb.weight)
    orig = {k:w.clone() for k, w in mats.items()}
    group = {k:k.split(".")[0] for k in mats}
    qs = {k:variants(w, i) for i, (k, w) in enumerate(orig.items())}

    def forward(include, mode="full4", single=None, part=None):
        for k, w in orig.items():
            v = w
            if group[k] in include or k == single:
                if mode == "cathedral5":
                    v = quant(w, 5) if group[k] in ("L0", "L3") else qs[k]["full4"]
                else:
                    v = qs[k][mode]
                if part is not None:
                    rows = slice(part*D, (part+1)*D)
                    v = w.clone()
                    v[rows] = qs[k][mode][rows]
            mats[k].copy_(v)
        return net(x)

    q = forward(FULL)
    full = compare(z, q, y)
    result.update(full4=full["kl"], full4_acc=full["acc"], mse=full["mse"], fisher=full["fisher"])
    # Two separate controls applied to both members of each logit pair.
    result["match_norm"] = calibrated(z, q, y, 40./result["logit_norm"])
    check(abs(result["match_norm"]["logit_norm"]-40) < 1e-9, "norm match")
    result["match_ce"] = ce_match(z, q, y, 4.1)
    if cell in a7.CELLS:
        result["methods"] = {m:compare(z, forward(FULL, m), y)
                             for m in ("hadamard", "group16", "dyadic", "cathedral5")}
        result["cathedral5"] = result["methods"]["cathedral5"]["kl"]
        result["only"] = {k:compare(z, forward([k]), y) for k in FULL+["embed"]}
        result["except"] = {k:compare(z, forward([j for j in FULL if j != k]), y) for k in FULL}
        result["tensor_only"] = {k:float(a7.kl(z, forward([], single=k)).mean())
                                 for k in mats if group[k] in BLOCKS}
        result["qkv_only"] = {f"{l}.{p}":float(a7.kl(z, forward([], single=l+".qkv", part=i)).mean())
                              for l in ("L2", "L3") for i, p in enumerate("qkv")}
        spec = {k:spectrum(w, qs[k]["full4"]) for k, w in orig.items()}
        result["weights"] = spec
        result["layers"] = {}
        for name in FULL+["embed"]:
            keys = [k for k in mats if group[k] == name]
            vals = [spec[k] for k in keys]
            size = sum(orig[k].numel() for k in keys)
            fro = math.sqrt(sum(v["fro"]**2 for v in vals))
            result["layers"][name] = dict(rank=avg(vals)["rank"], fro=fro,
                crest=max(float(orig[k].abs().max()) for k in keys)*math.sqrt(size)/fro,
                noise=sum(v["noise"] for v in vals))
            if name in BLOCKS:
                length = math.sqrt(result["layers"][name]["noise"])
                for k in keys:
                    qs[k]["unit"] = orig[k]+(qs[k]["full4"]-orig[k])/length
                check(abs(sum(float((qs[k]["unit"]-orig[k]).double().square().sum())
                              for k in keys)-1) < 1e-6, "unit block noise")
        result["unit_blocks"] = compare(z, forward(BLOCKS, "unit"), y)
    check(torch.equal(forward([]), z), "restore")
    return result


def means(rows):
    if isinstance(rows[0], dict):
        return {k:means([r[k] for r in rows]) for k in rows[0]}
    return sum(rows)/len(rows)


def sweep(old):
    refs = {(r["cell"], r["seed"]):r for r in old["runs"]}
    jobs = [(c, s, refs[c if c in a7.CELLS else "Muon_shell", s]) for c in RATES for s in (0, 1)]
    with ProcessPoolExecutor(max_workers=8, mp_context=mp.get_context("fork")) as pool:
        runs = list(pool.map(train, jobs))
    return dict(runs=runs, means={c:means([r["metrics"] for r in runs if r["cell"] == c]) for c in RATES},
                d=D, v=V, steps=S, batch=B, depth=w6.L, heads=a7.H, rotation_seed=77000)


def localization(c):
    # c is the signed per-token gain contribution. Keep positive offsets visible.
    width = c.size(-1)
    ks = [math.ceil(width*p/100) for p in FRACTIONS]
    negative = (-c).clamp_min(0)
    mass = negative.sum(-1)
    fixed = (-c.mean(0)).topk(ks[-1])
    routed = negative.topk(ks[-1], dim=-1).values.cumsum(-1)
    fixed_mass = negative.index_select(1, fixed.indices).sum(0).cumsum(0)
    signed = fixed.values.clamp_min(0).cumsum(0)
    check(mass.min() > 0, "no negative channels")
    row = dict(gross=float(mass.mean()), net=float(-c.sum(-1).mean()),
               static_negative=float((-c.mean(0)).clamp_min(0).sum()))
    # Rank on eight prompts, score on the other eight and swap folds.
    left, right = c.chunk(2)
    cross = sum((-test.index_select(1, (-fit.mean(0)).topk(ks[-1]).indices))
                .clamp_min(0).sum(0) for fit, test in ((left, right), (right, left))).cumsum(0)
    for p, k in zip(FRACTIONS, ks):
        row[f"token{p}"] = float((routed[:, k-1]/mass).mean())
        row[f"heldout_gross{p}"] = float(cross[k-1]/mass.sum())
        row[f"static{p}"] = float(signed[k-1])/row["static_negative"]
        row[f"fixed_gross{p}"] = float(fixed_mass[k-1]/mass.sum())
        row[f"routed_gross{p}"] = float(routed[:, k-1].sum()/mass.sum())
        row[f"fixed_net{p}"] = float(signed[k-1])
        row[f"routed_net{p}"] = float(routed[:, k-1].mean())
    return row, fixed.indices[:ks[0]].tolist()


def weight(m):
    return m.dequant_weight(torch.float32) if hasattr(m, "dequant_weight") else m.weight


def traces(blocks, hone, i, gamma, inv, alpha, beta):
    # Average the two diagonals WITH the token inverse RMS before forming J.
    j = i % len(blocks)
    _, gate, up, down, _ = a7.parts(blocks[j], hone)
    d = weight(down)
    factors = ((alpha*inv).mean(0).float()[:, None]*weight(up)
               + (beta*inv).mean(0).float()[:, None]*weight(gate))*gamma
    jac = d @ factors
    perm = torch.randperm(d.size(1), generator=a7.rng(72000+j))
    shuffled = d.index_select(1, perm) @ factors
    out = dict(iso=float(jac.diag().double().mean()))
    for lag, name in [(-1, "prev"), (0, "same"), (1, "next")]:
        o = weight(a7.parts(blocks[(i+lag) % len(blocks)], hone)[-1])
        gram = o @ o.T
        den = o.double().square().sum()
        out[name] = float((jac*gram).sum(dtype=torch.float64)/den)
        if lag == 0:
            out["permuted_Wdown"] = float((shuffled*gram).sum(dtype=torch.float64)/den)
            direct = float(((jac @ o)*o).sum(dtype=torch.float64)/den)
            check(abs(direct-out[name]) < 2e-6, "column trace")
    return out


def peel(blocks, hone, old, rec):
    i = old["call"]
    j = i % len(blocks)
    n, gate, up, down, _ = a7.parts(blocks[j], hone)
    check(all(getattr(m, "bias", None) is None for m in (gate, up, down)), "bias")
    x, a = map(w6.rearrange, rec)
    eps = n.eps if hone else n.variance_epsilon
    inv = a7.invr(x, eps)
    u, du = [(v*inv)*n.weight for v in (x, a)]
    gmat, umat, dmat = [weight(m).double() for m in (gate, up, down)]
    g, dg = (torch.cat((u, du)) @ gmat.T).chunk(2)
    v, dv = (torch.cat((u, du)) @ umat.T).chunk(2)
    sig = g.sigmoid()
    alpha = F.silu(g)
    beta = sig*(1+g*(1-sig))*v
    val, switch = alpha*dv, beta*dg
    yv, yg = (torch.cat((val, switch)) @ dmat.T).chunk(2)
    total = yv+yg
    gains = dict(value=a7.gain(a, yv), gate=a7.gain(a, yg), jac=a7.gain(a, total))
    # Direct MLP endpoints, independent of dg and dv.
    ends = torch.cat((u, u+STEP*du, u+du))
    base, small, unit = (F.silu(ends @ gmat.T)*(ends @ umat.T) @ dmat.T).chunk(3)
    gains.update(frz=a7.gain(a, unit-base), fd=a7.gain(a, (small-base)/STEP))
    err = (small-base)/STEP-total
    errors = dict(fd_rel=float(err.norm()/total.norm()),
                  fd_max_token_rel=float((a7.norm(err)/a7.norm(total)).max()),
                  fd_max_gain=float((gains["jac"]-gains["fd"]).abs().max()),
                  w7a_unit=float(abs(gains["frz"].mean()-old["direct"]["frz"]["mean"])),
                  w7a_jac=float(abs(gains["jac"].mean()-old["probes"]["J_frz"]["a"]["mean"])))
    check(errors["fd_max_token_rel"] < 1e-3 and max(errors["w7a_unit"], errors["w7a_jac"]) < 1e-5,
          f"forward difference / W7-A {i} {errors}")
    den = a.square().sum(-1, keepdim=True)
    proj = (a @ dmat)/den
    # Average the two possible endpoint replacement orders, splitting the interaction.
    end_gate = F.silu(g+dg)
    gains["finite_value"] = (proj*(alpha+end_gate)*dv/2).sum(-1)
    gains["finite_gate"] = (proj*(end_gate-alpha)*(v+dv/2)).sum(-1)
    errors["finite_closure"] = float((gains["finite_value"]+gains["finite_gate"]-gains["frz"]).abs().max())
    check(errors["finite_closure"] < 1e-10, "finite attribution")
    loc, ids = {}, {}
    for k, term in [("value", val), ("gate", switch), ("jac", val+switch)]:
        c = proj*term
        errors[k+"_closure"] = float((c.sum(-1)-gains[k]).abs().max())
        check(errors[k+"_closure"] < 1e-10, "channel closure")
        loc[k], ids[k] = localization(c)
        raw = -(c*den).mean(0)
        raw_neg = raw.clamp_min(0)
        for p in FRACTIONS:
            size = math.ceil(len(raw)*p/100)
            loc[k][f"raw_static{p}"] = float(raw_neg.topk(size).values.sum()/raw_neg.sum())
    tau = traces(blocks, hone, i, n.weight, inv, alpha, beta)
    return dict(call=i, physical=j, eps=eps, width=g.size(1), n=len(x), errors=errors,
                gains={k:float(t.mean()) for k, t in gains.items()}, top1_ids=ids,
                localization=loc, tau=tau)


@torch.inference_mode()
def live(name, old, loader, prompts):
    hone = name == "hone"
    tok, model = loader.load_hf(old["path"], hone)
    ids = torch.tensor(old["tokens"])
    check(len(ids) == 16 and ids.tolist() == [tok.encode(t)[:ids.size(1)] for t in prompts], "tokens")
    check(all(p.device.type == "cpu" for p in model.parameters()), "device")
    if hone:
        for m in model.modules():
            if hasattr(m, "dequant_weight"):
                m.dequant_weight = lambda dtype, w=m.dequant_weight(torch.float32): w.to(dtype)
    blocks = model.blocks if hone else model.model.layers
    hooks, recs, state = [], [], {}

    def attention(mod, args, out):
        state["a"] = out

    def down(mod, args, out):
        state["m"] = out

    def finish(mod, args, out):
        check(mod is blocks[len(recs) % len(blocks)], "call order")
        check(torch.equal(args[0]+state["a"]+state["m"], out), "residual")
        recs.append((args[0], state["a"]))

    for block in blocks:
        _, _, _, d, o = a7.parts(block, hone)
        hooks.extend([o.register_forward_hook(attention), d.register_forward_hook(down),
                      block.register_forward_hook(finish)])
    try:
        model(ids, use_cache=True)
    finally:
        for h in hooks:
            h.remove()
    status(name+" forward")
    cut = old["mid_cut"]
    check([r["call"] for r in old["layers"]] == list(range(cut, len(recs)-cut)), "coverage")
    rows = [peel(blocks, hone, r, recs[r["call"]]) for r in old["layers"]]
    check(sum(r["n"] for r in rows) == old["n"], "token count")
    mid = {k:means([r[k] for r in rows]) for k in ("gains", "tau", "localization")}
    for loc in mid["localization"].values():
        for p in FRACTIONS:
            for kind in ("fixed", "routed"):
                loc[f"{kind}_net_fraction{p}"] = loc[f"{kind}_net{p}"]/loc["net"]
    mid["max_errors"] = {k:max(r["errors"][k] for r in rows) for k in rows[0]["errors"]}
    mid["counts"] = {"same_lt_"+k:sum(r["tau"]["same"] < r["tau"][k] for r in rows)
                     for k in ("prev", "next", "iso", "permuted_Wdown")}
    mid["counts"].update({k+"_neg":sum(r["gains"][k] < 0 for r in rows) for k in ("value","gate","jac")})
    status(name+" complete")
    return dict(path=old["path"], tokens=old["tokens"], n=old["n"], layers=rows, mid=mid)


def main():
    prior = ROOT/"w7a_results.json"
    check(w6.sha(prior) == "052949916174305c0dafde0fb139f9cb821110e3e39f7cc1c85502ded52b756e", "prior")
    old = json.loads(prior.read_text())
    files = [Path(__file__), prior, Path(a7.__file__), Path(w6.__file__),
             ROOT/"probe_w2c_universal_cathedral.py", ROOT/"probe_w3b_causal_cathedral_surgery.py"]
    hashes = {p.name:w6.sha(p) for p in files}
    for p in files[2:]:
        check(hashes[p.name] == old["inputs"][p.name], "helper provenance")
    count = sum(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(files[0].read_text())))
    check(count == 0, "bare assert")
    torch.random.default_generator.manual_seed(7700)
    syn = sweep(old["synthetic"])
    status("training + PTQ")
    b = w6.local("probe_w3b_causal_cathedral_surgery")
    loader = w6.local("probe_w2c_universal_cathedral")
    import transformers
    torch.set_num_threads(6)
    models = {}
    for name in ("qwen05", "smollm2", "hone"):
        models[name] = live(name, old["models"][name], loader, b.PROMPTS)
        gc.collect()
    result = dict(inputs=hashes, bare_asserts=count, models=models, synthetic=syn, step=STEP,
                  versions=[sys.version.split()[0], torch.__version__, a7.np.__version__, transformers.__version__])
    dest = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT/"w7b_results.json"
    dest.write_text(json.dumps(result, sort_keys=True, indent=1, allow_nan=False)+"\n")
    status("saved")


if __name__ == "__main__":
    main()
