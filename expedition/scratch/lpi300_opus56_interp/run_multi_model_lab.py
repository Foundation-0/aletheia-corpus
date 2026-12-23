"""LPI-300 lab: one model at a time, CPU, offline, read-only."""
import base64, gc, hashlib, json, os, resource, sys, time
from pathlib import Path
os.environ.update(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", TRANSFORMERS_OFFLINE="1")
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import torch
import torch.nn.functional as F
from transformers import AutoTokenizer, AutoModel, AutoModelForCausalLM, Qwen3Config, Qwen3ForCausalLM
import interp_instruments as I

torch.set_num_threads(8)
torch.set_grad_enabled(False)
HUB = Path("[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub")
MODELS = [  # key, repo, kind, run tangent cone
    ("smollm2-360m", "HuggingFaceTB--SmolLM2-360M", "causal", True),
    ("qwen2.5-0.5b", "Qwen--Qwen2.5-0.5B", "causal", True),
    ("qwen3-0.6b-bd3lm", "dllm-hub--Qwen3-0.6B-diffusion-bd3lm-v0.1", "diffusion", True),
    ("me5-small", "intfloat--multilingual-e5-small", "encoder", True),
    ("qwen2.5-1.5b", "Qwen--Qwen2.5-1.5B", "causal", False),
    ("qwen2.5-1.5b-instruct", "Qwen--Qwen2.5-1.5B-Instruct", "causal", False),
]
# split "fit" estimates static writes, "test" is held out
PROMPTS = [
    ("factual", "fit", "The capital of France is the city of Paris, and the capital of Japan is"),
    ("arithmetic", "fit", "If x + 3 = 8 then x = 5, so 2 * x + 1 ="),
    ("gardenpath", "fit", "The horse raced past the barn fell because the old man the boat"),
    ("negation", "fit", "It is not true that no birds can fly, therefore some birds are"),
    ("factual", "test", "Water is made of hydrogen and oxygen, while table salt is made of sodium and"),
    ("arithmetic", "test", "Tom has 4 bags with 6 apples each and eats 5, leaving a total of"),
    ("gardenpath", "test", "While the woman dressed the baby spat up on the bed and then"),
    ("negation", "test", "The door is not open and it is not closed, which is a contradiction because"),
]


class Net:
    def __init__(s, model, kind):
        c = model.config
        s.kind, s.model, s.L, s.H = kind, model, c.num_hidden_layers, c.num_attention_heads
        kv = getattr(c, "num_key_value_heads", None) or s.H
        s.kv = kv
        # encoder has no KV sharing: contiguous pseudo-groups of 3 are a negative control
        s.groups = [h // (s.H // kv) for h in range(s.H)] if kv < s.H else [h // 3 for h in range(s.H)]
        s.layers = model.encoder.layer if kind == "encoder" else model.model.layers

    def begin(s, ids):
        T = ids.shape[1]
        if s.kind == "encoder":
            h = s.model.embeddings(input_ids=ids)
            s.mask = None
        else:
            h = s.model.model.embed_tokens(ids)
            s.pe = s.model.model.rotary_emb(h, torch.arange(T)[None])
            m = torch.zeros(1, 1, T, T)
            if s.kind == "causal":
                m = m.masked_fill(torch.triu(torch.ones(T, T, dtype=torch.bool), 1), torch.finfo(torch.float32).min)
            s.mask = m
        return h

    def FA(s, i, h):
        b = s.layers[i]
        if s.kind == "encoder":
            return b.attention(h)[0]
        return h + b.self_attn(hidden_states=b.input_layernorm(h), position_embeddings=s.pe, attention_mask=s.mask)[0]

    def FM(s, i, h):
        b = s.layers[i]
        if s.kind == "encoder":
            return b.output(b.intermediate(h), h)
        return h + b.mlp(b.post_attention_layernorm(h))

    def heads(s, i, h):
        """Per-head writes and patterns through read-only hooks."""
        b, got = s.layers[i], {}
        core = b.attention.self if s.kind == "encoder" else b.self_attn
        out = b.attention.output.dense if s.kind == "encoder" else b.self_attn.o_proj
        hs = [core.register_forward_hook(lambda m, x, y: got.__setitem__("p", y[1])),
              out.register_forward_pre_hook(lambda m, x: got.__setitem__("z", x[0]))]
        s.FA(i, h)
        for q in hs:
            q.remove()
        z = got["z"][0].unflatten(-1, (s.H, -1))
        w = out.weight.unflatten(-1, (s.H, -1))
        return torch.einsum("thk,dhk->htd", z, w), got["p"][0]

    def reference(s, ids):
        if s.kind == "encoder":
            return s.model(input_ids=ids).last_hidden_state
        if s.kind == "diffusion":
            return s.model.model(input_ids=ids, attention_mask={"full_attention": s.mask}, use_cache=False).last_hidden_state
        return s.model.model(input_ids=ids, use_cache=False).last_hidden_state

    def finish(s, h):
        return h if s.kind == "encoder" else s.model.model.norm(h)


def load(repo, kind):
    p = next((HUB / f"models--{repo}/snapshots").glob("*/model.safetensors")).parent
    kw = dict(local_files_only=True, dtype=torch.float32, attn_implementation="eager")
    tok = AutoTokenizer.from_pretrained(p, local_files_only=True)
    if kind == "encoder":
        m = AutoModel.from_pretrained(p, **kw)
    elif kind == "diffusion":  # native class + explicit bidirectional mask; no remote code run
        raw = json.loads((p / "config.json").read_text())
        for k in ("auto_map", "architectures", "model_type"):
            raw.pop(k, None)
        m = Qwen3ForCausalLM.from_pretrained(p, config=Qwen3Config(**raw), **kw)
    else:
        m = AutoModelForCausalLM.from_pretrained(p, **kw)
    return m.eval(), tok, p.name


def scramble(ids, special, gen):
    x = ids.clone()
    free = [i for i, t in enumerate(ids[0].tolist()) if t not in special]
    perm = torch.randperm(len(free), generator=gen).tolist()
    x[0, free] = ids[0, [free[j] for j in perm]]
    return x


def spearman(a, b):
    r = lambda v: torch.tensor(v).argsort().argsort().double()
    return float(torch.corrcoef(torch.stack([r(a), r(b)]))[0, 1])


def digest(model):
    h = hashlib.sha256()
    for n, p in list(model.named_parameters())[::9]:
        h.update(n.encode()); h.update(p.detach().numpy().tobytes())
    return h.hexdigest()


def b64(x):
    q, s = I.quantize(x)
    return dict(shape=list(q.shape), scale=s, dtype="int8", b64=base64.b64encode(q.numpy().tobytes()).decode())


def run(key, repo, kind, cone):
    t0 = time.time()
    model, tok, rev = load(repo, kind)
    net, before = Net(model, kind), digest(model)
    gen = torch.Generator().manual_seed(300)
    rec = dict(repo=repo, revision=rev, kind=kind, L=net.L, H=net.H, kv=net.kv, d=model.config.hidden_size,
               load_s=time.time() - t0, prompts=[])
    writes, showcase = {}, None
    items = []
    for cat, split, text in PROMPTS:
        ids = tok(text, return_tensors="pt").input_ids
        items += [(cat, split, "natural", ids), (cat, split, "scrambled", scramble(ids, set(tok.all_special_ids), gen))]
    for n, (cat, split, cond, ids) in enumerate(items):
        h = net.begin(ids)
        T = h.shape[1]
        W, row = [h[0]], dict(category=cat, split=split, condition=cond, T=T, ids=ids[0].tolist(), layers=[])
        show = key == "smollm2-360m" and n == 0
        frames = []
        for i in range(net.L):
            m, nxt = I.bracket(net, i, h, gen)
            lay = {k: float(v[0, 1:].mean()) if k == "identity_error" else float(v[0, 1:].median()) for k, v in m.items()}
            if i + 1 < net.L:
                lay |= {k: float(v[0, 1:].median()) for k, v in I.pair_bracket(net, i, h).items()}
            O, P = net.heads(i, h)
            c, C, S = I.coupling(O, P, net.groups, gen)
            lay |= c
            Fc = None
            if cone and split == "fit":
                Fc = I.light_cone(net, i, h, I.content_tangent(h))
                Fr = I.light_cone(net, i, h, I.same_norm_random(h, gen))
                lay["cone_content"], lay["cone_random"] = I.cone_summary(Fc), I.cone_summary(Fr)
                lay["causal_leak"] = float(torch.triu(Fc, 1).max())
            a = net.FA(i, h)
            W += [(a - h)[0], (nxt - a)[0]]
            if show:
                frames.append(dict(layer=i, bracket=b64(m["bracket"][0]), mlp_vs_random=b64(m["mlp_vs_random"][0]),
                                   flux=b64(Fc.sqrt()), head_coupling=b64(C)))
            h = nxt
            row["layers"].append(lay)
        ref = net.reference(ids)
        row["replay_error"] = float((net.finish(h) - ref).norm() / ref.norm())
        W = torch.stack(W)
        energy_dim = W.cumsum(0)[:, 1:].pow(2).mean((0, 1))
        big = energy_dim.topk(8).indices
        keep = torch.ones(W.shape[-1], dtype=torch.bool); keep[big] = False
        row["top8_dim_energy"] = float(energy_dim[big].sum() / energy_dim.sum())
        for name, k in (("ledger", None), ("ledger_no_top8", keep)):
            g = I.ledger(W[:, 1:], k)
            row[name] = dict(survival=(g["survival"] * g["energy"]).sum(1).div(g["energy"].sum(1)).tolist(),
                             survival_swapped=(g["survival_swapped"] * g["energy"]).sum(1).div(g["energy"].sum(1)).tolist(),
                             interference=float(g["interference"].median()),
                             energy=g["energy"].mean(1).tolist(), final_energy=float(g["final_energy"].mean()))
            if name == "ledger" and cond == "natural" and n < 2:
                row["gram_mean"] = g["gram"].mean(-1).tolist()
        writes[(split, cond, cat)] = (W, h, ids)
        if show:
            basis = torch.linalg.svd(W[1:, 1:].flatten(0, 1), full_matrices=False)[2][:3]
            g = I.ledger(W)["gram"]
            e = g.diagonal(dim1=0, dim2=1).T.sqrt()
            cosg = g / (e[:, None] * e[None]).clamp_min(1e-9)
            showcase = dict(tokens=[tok.decode([t]) for t in ids[0]], frames=frames,
                            ledger_cos=b64(cosg.permute(2, 0, 1).float()), write_energy=b64(e.log1p().float()),
                            ribbons_xyz=b64((W @ basis.T)), rev=rev, T=T, L=net.L)
        rec["prompts"].append(row)
    # held-out static writes (position 0 dropped)
    cats = [p[0] for p in PROMPTS[:4]]
    tr = torch.cat([writes[("fit", "natural", c)][0][1:, 1:] for c in cats], 1)
    te = torch.cat([writes[("test", "natural", c)][0][1:, 1:] for c in cats], 1)
    ts = torch.cat([writes[("test", "scrambled", c)][0][1:, 1:] for c in cats], 1)
    mu = I.static_fit(tr)
    wrong = torch.roll(mu, 2, 0)
    wrong = wrong * (rmsr := I.rms(mu) / I.rms(wrong).clamp_min(1e-12))[:, None]
    M = torch.cat([torch.zeros_like(mu[:1]), mu]).double()
    fut = M.sum(0) - M.cumsum(0)
    rec["static"] = dict(r2=I.static_r2(te, mu).tolist(), r2_scrambled=I.static_r2(ts, mu).tolist(),
                         r2_wrong_layer=I.static_r2(te, wrong).tolist(), n_fit=tr.shape[1], n_test=te.shape[1],
                         static_survival=[float(1 + M[i] @ fut[i] / (M[i] @ M[i])) for i in range(1, len(M))],
                         total_energy_share=float((te.pow(2).sum() - (te - mu[:, None]).pow(2).sum()) / te.pow(2).sum()))
    # causal readout: functional substitution in the forward pass, weights untouched
    acc = {k: torch.zeros(net.L) for k in ("parallel", "static_attn", "static_mlp", "zero_attn", "zero_mlp")}
    use = ["factual", "negation"]
    for c in use:
        _, hL, ids = writes[("test", "natural", c)]
        h0 = net.begin(ids)
        base = net.finish(hL)
        lp = None if kind == "encoder" else model.lm_head(base).log_softmax(-1)
        for mode in acc:
            X = h0.expand(net.L, -1, -1).clone()
            for i in range(net.L):
                x = X[i:i + 1]
                A = net.FA(i, X); Y = net.FM(i, A)
                a, y = A[i:i + 1], Y[i:i + 1].clone()
                pos0 = y[:, :1].clone()
                if mode == "parallel": y = a + net.FM(i, x) - x
                elif mode == "static_attn": y = net.FM(i, x + mu[2 * i])
                elif mode == "zero_attn": y = net.FM(i, x)
                elif mode == "static_mlp": y = a + mu[2 * i + 1]
                else: y = a
                y = y.clone(); y[:, :1] = pos0      # sink token kept intact in every mode
                Y[i] = y[0]; X = Y
            Z = net.finish(X)
            if lp is None:
                acc[mode] += (1 - F.cosine_similarity(Z[:, 1:], base[:, 1:], dim=-1)).mean(1) / len(use)
            else:
                for i in range(net.L):
                    q = model.lm_head(Z[i, 1:]).log_softmax(-1)
                    acc[mode][i] += (lp[0, 1:].exp() * (lp[0, 1:] - q)).sum(-1).mean() / len(use)
    rec["causal"] = {k: v.tolist() for k, v in acc.items()}
    rec["causal_metric"] = "1-cos(final state)" if kind == "encoder" else "KL nats, positions>=1"
    nat = [p for p in rec["prompts"] if p["condition"] == "natural"]
    pe = [sum(p["layers"][i]["parallel_error"] for p in nat) / len(nat) for i in range(net.L)]
    rec["spearman_parallel_error_vs_KL"] = spearman(pe, rec["causal"]["parallel"])
    rec["weights_unchanged"] = digest(model) == before
    rec["wall_s"], rec["peak_rss_gib"] = time.time() - t0, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2**20
    print(key, "wall %.1f rss %.2f replay %.1e weights_ok %s" % (rec["wall_s"], rec["peak_rss_gib"],
          max(p["replay_error"] for p in rec["prompts"]), rec["weights_unchanged"]), flush=True)
    del model, net; gc.collect()
    return rec, showcase


def main():
    only = sys.argv[1:]
    out, t0 = dict(schema="lpi300.findings.v1", prompts=[list(p) for p in PROMPTS], models={}), time.time()
    for m in MODELS:
        if only and m[0] not in only:
            continue
        rec, show = run(*m)
        out["models"][m[0]] = rec
        if show:
            raw = sum(len(base64.b64decode(f[k]["b64"])) for f in show["frames"] for k in ("bracket", "mlp_vs_random", "flux", "head_coupling"))
            raw += sum(len(base64.b64decode(show[k]["b64"])) for k in ("ledger_cos", "write_energy", "ribbons_xyz"))
            pay = dict(schema="lpi300.showcase.v1", model=m[0], revision=show["rev"], prompt=PROMPTS[0][2], T=show["T"], L=show["L"],
                       decode="value = int8 * scale; row-major; shape as given",
                       fields=dict(bracket="[T] |seq-swap|/|block displacement|", mlp_vs_random="[T] MLP reaction to real / same-norm random attention write",
                                   flux="[target,source] amplitude transported by exact JVP of a content tangent", head_coupling="[H,H] mean cosine of head writes",
                                   ledger_cos="[T,2L+1,2L+1] cosine of write i and write j; row 0 embedding, then attn,mlp per layer",
                                   write_energy="[2L+1,T] log1p of write norm", ribbons_xyz="[2L+1,T,3] write vectors in a prompt-global 3-SVD basis; cumsum over axis 0 gives the path"),
                       tokens=show["tokens"], frames=show["frames"], ledger_cos=show["ledger_cos"], write_energy=show["write_energy"], ribbons_xyz=show["ribbons_xyz"],
                       budget=dict(payload_bytes_raw_int8=raw, bytes_per_token=raw / show["T"], layer_frames=show["L"],
                                   sweep_fps_60hz_seconds=show["L"] / 60, MB_per_s_at_10_tokens_per_s=raw / show["T"] * 10 / 1e6))
            pay["sha256_body"] = hashlib.sha256(json.dumps({k: v for k, v in pay.items()}, sort_keys=True).encode()).hexdigest()
            (ROOT / "showcase_gui_stream.json").write_text(json.dumps(pay))
        out["wall_s"] = time.time() - t0
        body = {k: v for k, v in out.items() if k != "sha256_body"}
        out["sha256_body"] = hashlib.sha256(json.dumps(body, sort_keys=True).encode()).hexdigest()
        (ROOT / ("multi_model_findings.json" if not only else "partial_findings.json")).write_text(json.dumps(out))


if __name__ == "__main__":
    main()
