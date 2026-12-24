"""LPI-210. Offline FP32 prefix-trie decoder, FP64 observation geometry."""
import ast
import hashlib
import itertools
import json
import os
from pathlib import Path
import sys
import time

START = time.monotonic()
ROOT = Path(__file__).resolve().parents[1]
SEED = 2100801
ENV = dict(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", PYTHONDONTWRITEBYTECODE="1",
           ALETHEIA_RESOURCE_GUARD_ACTIVE="1")


def check(test, detail):
    if not test:
        raise RuntimeError(detail)


check(all(os.environ.get(k) == v for k, v in ENV.items()) and sys.flags.isolated
      and sys.dont_write_bytecode, "requires guarded -I -B offline CPU")
os.environ.update(OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="6", MKL_NUM_THREADS="6",
                  TOKENIZERS_PARALLELISM="false")
import numpy as np
import torch
import torch.nn.functional as F
import safetensors
import tokenizers

torch.set_num_threads(6)
torch.use_deterministic_algorithms(True)
torch.random.default_generator.manual_seed(SEED)
np.random.seed(SEED)
HUB = Path.home()/".cache/huggingface/hub"
PATHS = {
    "Q": HUB/"models--Qwen--Qwen2.5-0.5B/snapshots/060db6499f32faf8b98477b0a26969ef7d8b9987",
    "B": HUB/"models--Qwen--Qwen2.5-1.5B/snapshots/8faed761d45a263340a0528343f099c05c9a4323",
    "I": HUB/"models--Qwen--Qwen2.5-1.5B-Instruct/snapshots/989aa7980e4cf806f80c7fef2b1adb7bc71aa306",
    "S": HUB/"models--HuggingFaceTB--SmolLM2-360M/snapshots/f8027fd0eaeea54caa13c31d31b9fdc459c38b49",
    "H": Path.home()/"hf-releases/Hone-0-v2-600Cell-Muon-125M",
}
GROUPS = dict(
    integers="0 1 2 3 4 5 6 7 8 9 10 13 17 42 100 256",
    true_formulae="1+1=2 2+2=4 2+3=5 3+4=7 5+5=10 3*4=12 2*3=6 8/2=4 7-3=4 0+1=1",
    false_formulae="1+1=3 2+2=5 2+3=6 3*4=13 8/2=5 7-3=5",
    monosemous="hydrogen helium oxygen nitrogen calcium triangle square pentagon hexagon octagon "
               "february october november thursday wednesday glacier volcano peninsula archipelago tundra",
    polysemous="bank bark bat crane light match spring watch plant seal ring pitcher")
ITEMS = " ".join(GROUPS.values()).split()
MODES = dict(bare="", framed="Input: ")
check(len(set(ITEMS)) == len(ITEMS) == 64, "battery")
SUB = {"all": np.arange(64)}
for group, words in GROUPS.items():
    SUB[group] = np.array([ITEMS.index(w) for w in words.split()])
MATCH = np.array([16, 17, 18, 21, 23, 24])
check(all(ITEMS[i].split("=")[0] == ITEMS[j].split("=")[0]
          for i, j in zip(MATCH, SUB["false_formulae"])), "matched formulae")


def status(s):
    print(f"{time.monotonic()-START:.3f}s {s}", flush=True)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def hone_table(p):
    # Reuse only the local audited geometric codebook builder, without HF imports.
    source = p/"modeling_hone_v2.py"
    check(sha(source) == "ebaa34b2247c02e48959f146ef22cdb8b8c0aab27ae6fcc6fb5028ce30bb60ba", "Hone source")
    tree = ast.parse(source.read_text())
    fn = next(x for x in tree.body if getattr(x, "name", "") == "_build_cb600_cpu")
    scope = dict(np=np, torch=torch, math=__import__("math"), itertools=itertools, _CB600_CPU=None)
    exec(compile(ast.Module([fn], []), str(source), "exec"), scope)
    codes = torch.arange(256)
    scale = torch.where(codes < 128, 1.356056, 2.430043)*torch.where(codes & 64 == 0, 1., -1.)
    return scope["_build_cb600_cpu"]()[codes % 64]*scale[:, None]


def trie(path):
    tok = tokenizers.Tokenizer.from_file(str(path/"tokenizer.json"))
    nodes, ends, rows = {}, [], {}
    for mode, frame in MODES.items():
        rows[mode] = []
        for word in ITEMS:
            e = tok.encode(frame+word, add_special_tokens=False)
            ids = tuple(e.ids)
            target = sum(b > len(frame) for a, b in e.offsets)
            check(target and (not frame or len(ids) > target), (mode, word))
            rows[mode].append(dict(ids=e.ids, pieces=e.tokens, count=len(ids),
                                   target_count=target, single=target == 1, offsets=e.offsets))
            for t in range(1, len(ids)+1):
                nodes.setdefault(ids[:t], len(nodes))
            ends.append(nodes[ids])
    check(len(set(ends)) == 128, "tokenizer collision")
    pos = torch.tensor([len(key)-1 for key in nodes])
    paths = torch.zeros(len(nodes), int(pos.max())+1, dtype=torch.long)
    for key, row in nodes.items():
        for t in range(len(key)):
            paths[row, t] = nodes[key[:t+1]]
    return rows, torch.tensor([key[-1] for key in nodes]), torch.tensor(ends), pos, paths


@torch.inference_mode()
def capture(name):
    p = PATHS[name]
    cfg = json.loads((p/"config.json").read_text())
    hone = name == "H"
    layers, heads, width = (cfg[k] for k in ("num_hidden_layers", "num_attention_heads", "hidden_size"))
    kv = cfg["n_kv_heads" if hone else "num_key_value_heads"]
    dim = width//heads
    eps = cfg.get("rms_norm_eps", 1e-6)
    rows, ids, end, pos, paths = trie(p)
    angle = torch.outer(pos.float(), 1/(cfg["rope_theta"]**(torch.arange(0, dim, 2).float()/dim)))
    c, s = angle.cos()[:, None], angle.sin()[:, None]
    seq = paths[end]
    owner = torch.full_like(ids, -1)
    for row, last in enumerate(end.tolist()):
        owner[paths[last, :pos[last]+1]] = row
    check((owner >= 0).all() and torch.equal(seq[owner, pos], torch.arange(len(ids))), "prefix owner")
    causal = torch.ones(seq.shape[1], seq.shape[1], dtype=torch.bool).tril()
    table = hone_table(p) if hone else None
    data = []
    weights = p/"model.safetensors"
    blob = sha(weights) if hone else weights.resolve().name
    check(len(blob) == 64, "missing weight pin")
    meta = dict(path=str(p), snapshot=None if hone else p.name, weight_sha256_or_cache_blob=blob,
                tokenizer_sha256=sha(p/"tokenizer.json"), tokenizer_config_sha256=sha(p/"tokenizer_config.json"),
                config_sha256=sha(p/"config.json"), config=cfg, tokens=rows, prefix_count=len(ids),
                middle=list(range(layers//6, layers-layers//6)),
                samples=[min(layers-1, j*layers//8) for j in range(9)])

    def rotate(z):
        z = z.view(len(ids), -1, dim)
        u, v = (z[..., ::2], z[..., 1::2]) if hone else z.chunk(2, -1)
        left, right = u*c-v*s, u*s+v*c
        return torch.stack((left, right), -1).flatten(-2) if hone else torch.cat((left, right), -1)

    def norm(x, w, ref=None):
        denom = x if ref is None else ref
        return x*torch.rsqrt(denom.square().mean(-1, keepdim=True)+eps)*w

    with safetensors.safe_open(weights, framework="pt", device="cpu") as f:
        get = f.get_tensor
        x = get("tok_emb.weight" if hone else "model.embed_tokens.weight")[ids].float()
        if hone:
            x = norm(x, get("in_norm.weight").float())
        for i in range(layers):
            if hone and i % 6 == 0:
                x = x+get("step_mod")[i//6, 0, 0].float()
            prefix = f"blocks.{i%6}." if hone else f"model.layers.{i}."

            def linear(z, part, short):
                if hone:
                    code = get(prefix+short+".codes_u8")
                    w = table[code.long()].flatten(1)*get(prefix+short+".row_scale").float()[:, None]
                    return F.linear(z, w)
                key = prefix+("self_attn." if len(part) == 1 else "mlp.")+part+"_proj."
                bias = get(key+"bias").float() if name != "S" and part in ("q", "k", "v") else None
                if bias is not None:
                    # Match the native padded batch FP32 GEMM regime for Qwen Q/K/V.
                    check(len(z) <= 512, "QKV pad")
                    padded = F.pad(z, (0, 0, 0, 512-len(z)))
                    return F.linear(padded, get(key+"weight").float(), bias)[:len(z)]
                return F.linear(z, get(key+"weight").float(), bias)

            z = norm(x, get(prefix+("norm1.weight" if hone else "input_layernorm.weight")).float())
            q = rotate(linear(z, "q", "wq")).view(len(ids), kv, heads//kv, dim)
            k = rotate(linear(z, "k", "wk"))
            if hone:
                kb = get(prefix+"k_bias").float()[0, :, 0]
                k = k+rotate((kb-kb.mean(-1, keepdim=True)).expand(len(ids), -1, -1))
            v = linear(z, "v", "wv").view(len(ids), kv, dim)
            # Each query sees exactly its own prefix, including itself.
            # Expand only Q/K/V to padded sequences, then gather one output per prefix.
            qfull = q.reshape(len(ids), heads, dim)[seq].transpose(1, 2)
            kfull, vfull = [t[seq].transpose(1, 2).repeat_interleave(heads//kv, 1) for t in (k, v)]
            if hone:
                full = F.scaled_dot_product_attention(qfull, kfull, vfull, is_causal=True)
            else:
                score = (qfull @ kfull.transpose(2, 3))*(dim**-.5)
                full = score.masked_fill(~causal, -torch.inf).softmax(-1) @ vfull
            out = full.transpose(1, 2)[owner, pos].reshape_as(x)
            a = linear(out, "o", "wo")
            y = x+a
            w = get(prefix+("norm2.weight" if hone else "post_attention_layernorm.weight")).float()
            # Native, without attention, and with the denominator frozen at x.
            z = torch.cat((norm(y, w), norm(x[end], w), norm(y[end], w, x[end])))
            u = F.silu(linear(z, "gate", "w_gate"))*linear(z, "up", "w_up")
            m, b, frozen = linear(u, "down", "w_down").split([len(ids), len(end), len(end)])
            h = y+m
            data.append(torch.stack((x[end], a[end], y[end], m[end], b, h[end], frozen)))
            x = h
    states = torch.stack(data)
    check(states.dtype == torch.float32 and torch.isfinite(states).all(), name)
    meta["fp32_sha256"] = hashlib.sha256(states.numpy()).hexdigest()
    status(f"{name} prefixes {len(ids)}")
    return meta, states.numpy()

REPS = ("x", "a", "x_plus_a", "m", "b", "h", "m_minus_b", "h_centered", "h_tail4",
        "x_tail16", "x_plus_a_tail16", "h_tail16", "x_plus_a_plus_b", "h_minus_frozen_projection")
HIDS = [5, 7, 8, 11]
PROBES = ["rho_euclidean_abs", "rho_euclidean_log", "rho_cos_abs", "rho_cos_log",
          "cluster_cos_gap", "truth_centroid_gap", "matched_holdout_cos_margin"]
METRICS = ["CKA", "rho", "mKNN5", "partial_rho"]
PAIRS = ["".join(p) for p in itertools.combinations(PATHS, 2)]
CROSS = [p for p in PAIRS if "S" in p or "H" in p]


def dot(a, b):
    return np.einsum("...i,...i->...", a, b)


def unit(x):
    norm = np.sqrt(dot(x, x))
    check(np.all(norm > 0), "undefined unit vector")
    return x/norm[..., None]


def ranks(x):
    """Vectorized average ranks along final axis, including exact ties."""
    shape = x.shape
    v = x.reshape(-1, shape[-1])
    order = v.argsort(axis=1, kind="stable")
    z = np.take_along_axis(v, order, axis=1)
    start = np.column_stack((np.ones(len(z), bool), z[:, 1:] != z[:, :-1]))
    edge = np.r_[np.flatnonzero(start), z.size]
    out = np.empty_like(v, dtype=float)
    np.put_along_axis(out, order, np.repeat((edge[1:]+edge[:-1]-1)*.5, np.diff(edge)).reshape(v.shape), 1)
    return (out-out.mean(-1, keepdims=True)).reshape(shape)


def rankunit(x):
    return unit(ranks(x))


def rankcorr(x, y):
    return dot(rankunit(x), rankunit(y))


def center(g):
    m = g.mean(-1, keepdims=True)
    return g-m-m.swapaxes(-1, -2)+m.mean(-2, keepdims=True)


def cosine(g):
    r = np.sqrt(g.diagonal(axis1=-2, axis2=-1))
    return g/(r[..., :, None]*r[..., None, :])


def intrinsic(g):
    # L x 4 variants x 64 x 64
    c = cosine(g)
    i, j = np.triu_indices(16, 1)
    n = np.array(ITEMS[:16], float)
    d = np.stack([abs(v[i]-v[j]) for v in (n, np.log1p(n))])
    dist2 = g[..., i, i]+g[..., j, j]-2*g[..., i, j]
    measures = [rankcorr(v, z) for v in (dist2, c[..., i, j]) for z in d]
    i, j = np.triu_indices(20, 1)
    same = i//5 == j//5
    vals = c[..., i+32, j+32]
    measures.append(vals[..., same].mean(-1)-vals[..., ~same].mean(-1))
    t, f = SUB["true_formulae"], SUB["false_formulae"]
    # Inner products of group means of unit-normalized features.
    def inner(a, b):
        return c[..., a[:, None], b].mean((-2, -1))
    measures.append(1-inner(t, f)/np.sqrt(inner(t, t)*inner(f, f)))
    margins = []
    for k, (yes, no) in enumerate(zip(MATCH, f)):
        def contrast(a):
            rest = np.delete(a, k)
            return (c[..., yes, rest]-c[..., no, rest]).mean(-1)/np.sqrt(inner(rest, rest))
        margins.append((contrast(MATCH)-contrast(f))/2)
    measures.append(np.mean(margins, 0))
    return np.stack(measures, -1)


def geometry(states, mid):
    # FP64 Gram eigenvectors give exactly the uncentered left SVD subspaces.
    x, a, y, m, b, h, frozen = states.transpose(1, 0, 2, 3).astype(float)
    check(np.array_equal((x+a).astype("f"), y) and np.array_equal((y+m).astype("f"), h), "residual")
    gain = dot(a, frozen-b)/dot(a, a)
    opposition = np.stack((dot(unit(a), unit(m)), gain, dot(a, m-b)/dot(a, a)), -1)
    gram = lambda v: v @ v.swapaxes(-1, -2)
    gs = [gram(v) for v in (x, a, y, m, b, h, m-b)]
    energies = []
    tails = {}
    for idx in (0, 2, 5):
        lam, u = np.linalg.eigh(gs[idx])
        for k in ((4, 16) if idx == 5 else (16,)):
            low = u[..., :-k]
            tails[idx, k] = (low*lam[:, None, :-k]) @ low.swapaxes(-1, -2)
            energies.append(lam[:, -k:].sum(-1)/lam.sum(-1))
    gs += [center(gs[5]), tails[5, 4], tails[0, 16], tails[2, 16], tails[5, 16],
           gram(y+b), gram(h-gain[..., None]*a)]
    g = np.stack(gs, 1)
    g = (g+g.swapaxes(-1, -2))*.5
    probes = intrinsic(g[:, HIDS])
    cats = {k: opposition[:, ix].mean(1) for k, ix in SUB.items()}
    fields = dict(energy=np.stack(energies, -1), probes=probes, opposition=opposition, **cats)
    result = {k: v.tolist() for k, v in fields.items()}
    result["middle"] = {k: v[mid].mean(0).tolist() for k, v in fields.items()}
    return g, result


def edit(a, b):
    row = list(range(len(b)+1))
    for i, u in enumerate(a, 1):
        nxt = [i]
        for j, v in enumerate(b, 1):
            nxt.append(min(nxt[-1]+1, row[j]+1, row[j-1]+(u != v)))
        row = nxt
    return 1-row[-1]/max(len(a), len(b))


def surface():
    grams = [{s[i:i+k] for k in (1, 2, 3) for i in range(len(s)-k+1)} for s in ITEMS]
    vals = np.array([[(len(u & v)/len(u | v), edit(a, b), abs(len(a)-len(b)), len(a)+len(b))
                      for b, v in zip(ITEMS, grams)] for a, u in zip(ITEMS, grams)])
    return vals


def features(g, ix):
    k = g[..., ix[:, None], ix]
    n = len(ix)
    c = cosine(k)
    i, j = np.triu_indices(n, 1)
    r = rankunit(c[..., i, j])
    c[..., np.arange(n), np.arange(n)] = -np.inf
    nn = (-c).argsort(-1, kind="stable")[..., :5]
    adj = np.zeros(c.shape, bool)
    np.put_along_axis(adj, nn, True, -1)
    return unit(center(k).reshape(*r.shape[:2], n*n)), r, adj


def partial(a, b, controls):
    design = ranks(controls).T
    u, sv, _ = np.linalg.svd(design, full_matrices=False)
    basis = u[:, sv > sv[0]*1e-12]
    def residual(v):
        return unit(v-(v @ basis) @ basis.T)
    return dot(residual(a), residual(b)), basis.shape[1]


def alignment(meta1, meta2):
    # Integral of piecewise-constant layer scores on the common middle quantile.
    x, y = meta1["middle"], meta2["middle"]
    nx, ny = len(x), len(y)
    edges = sorted({i*ny for i in range(nx+1)} | {j*nx for j in range(ny+1)})
    cells = [[x[t//ny], y[t//nx], (s-t)/(nx*ny)] for t, s in zip(edges, edges[1:])]
    pairs = list(zip(meta1["samples"], meta2["samples"])) + [(i, j) for i, j, _ in cells]
    a, b = np.array(pairs).T
    w = np.array([p[-1] for p in cells])
    check(abs(w.sum()-1) < 1e-14, "middle weights")
    return a, b, w, cells


def permutations(n):
    rng = np.random.default_rng(SEED+n)
    p = np.array([rng.permutation(n) for _ in range(200)])
    i, j = np.triu_indices(n, 1)
    ids = np.zeros((n, n), int)
    ids[i, j] = ids[j, i] = np.arange(len(i))
    return (p[:, :, None]*n+p[:, None, :]).reshape(len(p), -1), ids[p[:, i], p[:, j]]


def null_test(fa, fb, ia, ib, w, perms, obs):
    # Apply the SAME item permutation at every depth of the right model.
    # Contract depth first on the left when multiple cells share a right call.
    calls, rev = np.unique(ib, return_inverse=True)
    mat = np.zeros((len(calls), max(ia)+1))
    np.add.at(mat, (rev, ia), w)
    picks = HIDS + [0, 2, 9, 10]
    scores = []
    for j, (va, vb) in enumerate(zip(fa, fb)):
        idx = perms[int(j == 1)]
        n = va.shape[-1]
        va, vb = [v.reshape(*v.shape[:2], -1) for v in (va, vb)]
        left = mat @ va[:mat.shape[1], picks].transpose(1, 0, 2)
        right = vb[calls][:, picks].transpose(1, 0, 2)
        if j == 2:
            left /= n*5
        null = np.zeros((200, len(picks)))
        for r, (a, b) in enumerate(zip(left, right)):
            for l, z in zip(a, b):
                null[:, r] += np.einsum("ij,j->i", z[idx], l)
        scores.append(null)
    sims = np.stack(scores, -1)

    def stats(null, actual):
        hits = (null >= actual-1e-12).sum(0)
        below = (null <= actual+1e-12).sum(0)
        return dict(mean=null.mean(0).tolist(), sd=null.std(0).tolist(), ge=hits.tolist(),
                    p=((hits+1)/201).tolist(), p_two=np.minimum(1, 2*(np.minimum(hits, below)+1)/201).tolist())
    out = stats(sims[:, :4], obs[HIDS, :3])
    changes = sims[:, [5, 0, 7, 3]]-sims[:, [4, 5, 6, 7]]
    out["deltas"] = stats(changes, obs[[2, 5, 10, 11], :3]-obs[[0, 2, 9, 10], :3])
    return out


def weighted(v, w):
    return np.einsum("i,i...->...", w, v[-len(w):])


def compare(fa, fb, controls, alignment_data, perms, save_cells):
    ia, ib, w, cells = alignment_data
    ka, ra, na = fa
    kb, rb, nb = fb
    ck = dot(ka[ia], kb[ib])
    rho = dot(ra[ia], rb[ib])
    neighbors = (na[ia] & nb[ib]).sum(-1)/5
    pr, rank = partial(ra[ia], rb[ib], controls)
    scores = np.stack((ck, rho, neighbors.mean(-1), pr), -1)
    mid = weighted(scores, w)
    check(np.max(abs(ck[:, 5]-ck[:, 7])) < 1e-8, "CKA centering")
    change = scores[:, [2, 5, 10, 11, 5, 5]]-scores[:, [0, 2, 9, 10, 12, 13]]
    result = dict(samples=scores[:9].tolist(), middle=mid.tolist(), control_rank=rank,
                  deltas=change[:9].tolist(), middle_deltas=weighted(change, w).tolist(),
                  permutation=null_test(fa, fb, ia[9:], ib[9:], w, perms, mid))
    if save_cells:
        result.update(cells=scores[9:].tolist(), cell_deltas=change[9:].tolist(),
                      item_knn_middle=weighted(neighbors[:, HIDS], w).tolist())
    return result


def bridge(pairs, models, names):
    use = [k for k in PATHS if any(k in p for p in names)]
    knn = np.mean([pairs[p]["all"]["item_knn_middle"] for p in names], 0)
    strengths = -np.mean([models[k]["middle"]["opposition"] for k in use], 0).T
    rs = rankcorr(knn[:, None, :], strengths[None, :, :])
    return dict(item_knn=knn.tolist(), strengths=strengths.tolist(), rho=rs.tolist())


def study(meta, grams, models, mode):
    pairs = {}
    al = {}
    for pair in PAIRS:
        a, b = pair
        al[pair] = alignment(meta[a], meta[b])
        ia, ib, w, cells = al[pair]
        va, vb = [np.array(models[k]["probes"]) for k in pair]
        def curve(v, ids):
            return v[ids].transpose(1, 2, 0)
        pairs[pair] = dict(middle_cells=cells,
                           probe_depth_rho=rankcorr(curve(va, ia[:9]), curve(vb, ib[:9])).tolist())
    surf = surface()
    for group, ix in SUB.items():
        fs = {k: features(g, ix) for k, g in grams.items()}
        i, j = ix[np.array(np.triu_indices(len(ix), 1))]
        perms = permutations(len(ix))
        counts = {k: np.array([r["count"] for r in v["tokens"][mode]]) for k, v in meta.items()}
        for pair in PAIRS:
            a, b = pair
            controls = np.vstack([surf[i, j].T]+[abs(counts[k][i]-counts[k][j]) for k in pair])
            pairs[pair][group] = compare(fs[a], fs[b], controls, al[pair], perms, group == "all")
            if group == "all":
                # Add unordered category-pair fixed effects and literal last-ID matches.
                tags = np.repeat(np.arange(5), [len(SUB[k]) for k in GROUPS])
                code = tags[i]*5+tags[j]
                last = np.array([[r["ids"][-1] for r in meta[k]["tokens"][mode]] for k in pair])
                extra = np.vstack([controls, last[:, i] == last[:, j], np.unique(code)[:, None] == code])
                pa, pb, wt, _ = al[pair]
                res, rank = partial(fs[a][1][pa], fs[b][1][pb], extra)
                pairs[pair][group]["strict_partial"] = dict(rank=rank, samples=res[:9].tolist(),
                                                           middle=weighted(res, wt).tolist())
        status(f"{mode} {group}")
    bridges = {p: bridge(pairs, models, [p]) for p in PAIRS}
    bridges.update(all=bridge(pairs, models, PAIRS), cross=bridge(pairs, models, CROSS))
    return dict(models=models, pairs=pairs, bridge=bridges)


def main():
    script = Path(__file__)
    check(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(script.read_text()))), "AST")
    meta = {}
    grams, models = ({mode: {} for mode in MODES} for _ in range(2))
    for name in PATHS:
        info, states = capture(name)
        meta[name] = info
        for j, mode in enumerate(MODES):
            grams[mode][name], models[mode][name] = geometry(states[:, :, j*64:j*64+64], info["middle"])
        del states
    results = {mode: study(meta, grams.pop(mode), models[mode], mode) for mode in MODES}
    schema = dict(representations=REPS, h_variants=[REPS[i] for i in HIDS], metrics=METRICS,
                  deltas=["attn", "mlp", "attn_tail16", "mlp_tail16", "h_minus_no_fresh", "h_minus_projection_ablated"],
                  probes=PROBES, energy=["x_top16", "x_plus_a_top16", "h_top4", "h_top16"],
                  opposition=["cos_a_m", "g_frz", "g_native"], samples=[i/8 for i in range(9)],
                  captures=["x", "a", "x_plus_a", "m", "b", "h", "frozen"],
                  controls=["Jaccard_char_1_3", "normalized_edit_similarity", "abs_length_diff",
                            "length_sum", "abs_token_count_diff_A", "abs_token_count_diff_B"],
                  permutation="200 PCG64(seed+n) common right relabelings across middle cells within subset, h_variants x first 3 metrics, upper tail +1, ties 1e-12, p_two doubled smaller tail capped at 1. permutation.deltas covers first 4 deltas",
                  layout="pair/group samples, middle and cells end in [representation, metric], deltas end in [delta, metric]. middle_cells = [callA,callB,weight]. Per-model arrays begin with call unless middle. probes and probe_depth_rho end in [h_variant,probe]. bridge rho [h_variant,negative opposition statistic].",
                  cross=CROSS)
    obj = dict(seed=SEED, script_sha256=sha(script), versions=dict(python=sys.version, numpy=np.__version__,
               torch=torch.__version__, tokenizers=tokenizers.__version__, safetensors=safetensors.__version__),
               items=ITEMS, groups={k: v.tolist() for k, v in SUB.items()}, matched_true=MATCH.tolist(),
               frames=MODES, models=meta, schema=schema, **results)
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT/"w8a_results.json"
    raw = (json.dumps(obj, sort_keys=True, allow_nan=False, separators=(",", ":"))+"\n").encode()
    out.write_bytes(raw)
    status(f"{len(raw)} bytes {hashlib.sha256(raw).hexdigest()}")


if __name__ == "__main__":
    main()
