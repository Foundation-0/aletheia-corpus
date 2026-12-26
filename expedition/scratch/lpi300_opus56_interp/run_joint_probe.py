"""Joint functional substitutions chosen by the instruments, against matched random layer sets.
Usage: run_joint_probe.py MODEL_KEY  -> joint_<key>.json . Forward pass only; weights untouched."""
import json, sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_multi_model_lab as R
import torch

key = sys.argv[1]
_, repo, kind, _ = next(m for m in R.MODELS if m[0] == key)
rec = json.loads((R.ROOT / "multi_model_findings.json").read_text())["models"][key]
fit = [p for p in rec["prompts"] if p["split"] == "fit" and p["condition"] == "natural"]
model, tok, _ = R.load(repo, kind)
net, t0 = R.Net(model, kind), time.time()
mean = lambda f: [sum(f(p["layers"][i]) for p in fit) / len(fit) for i in range(net.L)]
gen = torch.Generator().manual_seed(301)
tests = [tok(t, return_tensors="pt").input_ids for _, s, t in R.PROMPTS if s == "test"]


def forward(ids, par=(), cut=(), side="backward"):
    h = net.begin(ids); full = net.mask; T = h.shape[1]
    ones = torch.ones(T, T, dtype=torch.bool)
    block = torch.triu(ones, 1) if side == "backward" else torch.tril(ones, -1)
    for i in range(net.L):
        net.mask = full.masked_fill(block, torch.finfo(torch.float32).min) if i in cut else full
        a = net.FA(i, h)
        h = a + net.FM(i, h) - h if i in par else net.FM(i, a)
    net.mask = full
    return model.lm_head(net.finish(h))[0, 1:-1].log_softmax(-1)


base = [forward(x) for x in tests]


def score(**kw):
    kl = agree = 0.0
    for x, b in zip(tests, base):
        q = forward(x, **kw)
        kl += float((b.exp() * (b - q)).sum(-1).mean()) / len(tests)
        agree += float((b.argmax(-1) == q.argmax(-1)).float().mean()) / len(tests)
    return [kl, agree]


pool = list(range(1, net.L))          # layer 0 excluded from every arm
out = dict(model=key, n_test=len(tests), excluded_layer=0, columns=["KL nats", "top1 agreement"], parallel={}, cut={})
err = mean(lambda l: l["parallel_error"])
rank = sorted(pool, key=lambda i: err[i])
for k in (net.L // 4, net.L // 2, net.L - 1):
    rnd = [[pool[j] for j in torch.randperm(len(pool), generator=gen)[:k].tolist()] for _ in range(5)] if k < net.L - 1 else []
    out["parallel"][k] = dict(low=score(par=rank[:k]), high=score(par=rank[-k:]), random=[score(par=r) for r in rnd], low_layers=sorted(rank[:k]))
if kind == "diffusion":
    bw = mean(lambda l: l["cone_content"]["backward"])
    rank = sorted(pool, key=lambda i: bw[i])
    for k in (net.L // 4, net.L // 2, net.L - 1):
        rnd = [[pool[j] for j in torch.randperm(len(pool), generator=gen)[:k].tolist()] for _ in range(5)] if k < net.L - 1 else []
        out["cut"][k] = dict(low_backward=score(cut=rank[:k]), high_backward=score(cut=rank[-k:]), random_backward=[score(cut=r) for r in rnd],
                             same_low_layers_forward_cut=score(cut=rank[:k], side="forward"), low_layers=sorted(rank[:k]))
out["wall_s"] = time.time() - t0
(R.ROOT / f"joint_{key}.json").write_text(json.dumps(out))
r = lambda v: [round(x, 4) for x in v]
for part in ("parallel", "cut"):
    for k, d in out[part].items():
        print(key, part, k, {a: (r(v) if not a.startswith("random") else ("mean", r([sum(c) / max(len(v), 1) for c in zip(*v)]))) for a, v in d.items() if not a.endswith("layers")})
