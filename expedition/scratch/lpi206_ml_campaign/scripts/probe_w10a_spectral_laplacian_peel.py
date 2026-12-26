"""W10-A. Frozen ordered clouds. See SOP27_WHY_PEEL_W10A_SPECTRAL_LAPLACIAN.md."""
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import sys

SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parents[1]
SOURCE = SCRIPT.with_name("probe_w9a_causal_opposition_and_numberline.py")
REF = ROOT/"w9a_results.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


if (sha(SOURCE) != "f73fb0330fbcc8c920e9d00815e73dabf3609419ec24a4e58ff8d090f69f4cc9"
        or sha(REF) != "d1de4bc5307049102870d1433b8b531db4d073add9f434528337f7ac7c7d9cde"):
    raise RuntimeError("W9-A provenance")
spec = importlib.util.spec_from_file_location("w9", SOURCE)
w9 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w9)
w8 = w9.w8
np, torch, check, status = w8.np, w8.torch, w8.check, w8.status
F, safetensors, PATHS, hone_table = w8.F, w8.safetensors, w8.PATHS, w8.hone_table
reference = json.loads(REF.read_text())
SEED = 2101001
torch.random.default_generator.manual_seed(SEED)
np.random.seed(SEED)
FRAMES = {"Input": "Input: ", "Item": "Item: "}
PANELS = dict(D1=list("0123456789"), A10=list("abcdefghij"), U10=list("ABCDEFGHIJ"),
              DAYS="Monday Tuesday Wednesday Thursday Friday Saturday Sunday".split(),
              MONTHS="January February March April May June July August September October November December".split())
for key in ("DAYS", "MONTHS"):
    PANELS[key+"3"] = [word[:3] for word in PANELS[key]]
SETS = {frame+key: (prefix, words) for frame, prefix in FRAMES.items() for key, words in PANELS.items()}
STAGES = ["x", "x+a", "x+a+m", "cancel_off"]
TEMPLATES = ["L1", "L_log", "P3", "C2", "C3"]
METRICS = ["pc3_R2", "full_R2", "full_rho", "pc3_rho", "U3_R2"]
N = 500


def trie(path, name):
    tok = w8.tokenizers.Tokenizer.from_file(str(path/"tokenizer.json"))
    nodes, ends, rows, bare = {}, [], {}, []
    for label, (frame, words) in {**SETS, **{"Bare"+k: ("", v) for k,v in PANELS.items()}}.items():
        rows[label] = []
        for word in words:
            e = tok.encode(frame+word, add_special_tokens=False)
            ids = tuple(e.ids)
            target = sum(b > len(frame) for a, b in e.offsets)
            check(target and e.offsets[-1][1] == len(frame+word), word)
            rows[label].append(dict(ids=e.ids, pieces=e.tokens, count=len(ids),
                                    target_count=target, single=target == 1, offsets=e.offsets))
            if not frame:
                bare.append(ids[-1])
                continue
            for t in range(1, len(ids)+1):
                nodes.setdefault(ids[:t], len(nodes))
            ends.append(nodes[ids])
    check(json.loads(json.dumps(rows["InputD1"])) == reference["models"][name]["tokens"]["InputD1"], name)
    for key in PANELS:
        check([r["ids"][-1] for r in rows["Input"+key]] == [r["ids"][-1] for r in rows["Item"+key]], key)
    pos = torch.tensor([len(key)-1 for key in nodes])
    paths = torch.zeros(len(nodes), int(pos.max())+1, dtype=torch.long)
    for key, row in nodes.items():
        for t in range(len(key)):
            paths[row, t] = nodes[key[:t+1]]
    return rows, torch.tensor([key[-1] for key in nodes]), torch.tensor(ends), pos, paths, torch.tensor(bare)


def hone_exit(x, get, cfg):
    # Product-key memory, as in the pinned modeling_hone_v2.py.
    k = cfg["memory_top_k"]
    q = F.linear(x, get("mem.q_proj.weight").float()).view(-1, 2, 64)
    def lookup(i):
        keys = get("mem.k"+str(i+1)).float()
        return (F.normalize(q[:, i], dim=-1) @ F.normalize(keys, dim=-1).T).topk(k)
    v1, i1 = lookup(0)
    v2, i2 = lookup(1)
    score, idx = (v1.unsqueeze(-1)+v2.unsqueeze(-2)).flatten(1).topk(k)
    slots = (i1.unsqueeze(-1)*cfg["memory_subkeys"]+i2.unsqueeze(-2)).flatten(1).gather(1, idx)
    vals = get("mem.values_i8")[slots].float()*get("mem.values_scale")[slots].float()
    memory = F.linear(((score*8).softmax(-1).unsqueeze(-1)*vals).sum(1), get("mem.out_proj.weight").float())
    rw = get("route_logits").float().softmax(0)
    return rw[0]*x+rw[1]*memory


# W9-A FP32 decoder, compact batch without W8 replay padding. Include raw input and actual head input.
@torch.inference_mode()
def capture(name):
    p = PATHS[name]
    cfg = json.loads((p/"config.json").read_text())
    hone = name == "H"
    layers, heads, width = (cfg[k] for k in ("num_hidden_layers", "num_attention_heads", "hidden_size"))
    kv = cfg["n_kv_heads" if hone else "num_key_value_heads"]
    dim = width//heads
    eps = cfg.get("rms_norm_eps", 1e-6)
    rows, ids, end, pos, paths, bare = trie(p, name)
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

    def norm(x, w):

        return x*torch.rsqrt(x.square().mean(-1, keepdim=True)+eps)*w

    with safetensors.safe_open(weights, framework="pt", device="cpu") as f:
        get = f.get_tensor
        embedding = get("tok_emb.weight" if hone else "model.embed_tokens.weight")
        x = embedding[ids].float()
        raw, raw_bare = x[end], embedding[bare].float()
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
            z = torch.cat((norm(y, w), norm(x[end], w)))
            u = F.silu(linear(z, "gate", "w_gate"))*linear(z, "up", "w_up")
            out_m = linear(u, "down", "w_down")
            m, b = out_m.split((len(ids), len(end)))
            h = y+m
            data.append(torch.stack((x[end], a[end], y[end], m[end], b, h[end])))
            x = h
        last = hone_exit(x[end], get, cfg) if hone else x[end]
        final = norm(last, get("out_norm.weight" if hone else "model.norm.weight").float())
    states = torch.stack(data)
    for field in ("path", "snapshot", "weight_sha256_or_cache_blob", "config_sha256", "tokenizer_sha256",
                  "tokenizer_config_sha256", "middle", "samples"):
        check(meta[field] == reference["models"][name][field], (name,field))
    for field, tensor in zip(("states", "raw", "bare", "exit"), (states, raw, raw_bare, final)):
        check(tensor.dtype == torch.float32 and torch.isfinite(tensor).all(), field)
        meta[field+"_fp32_sha256"] = hashlib.sha256(tensor.contiguous().numpy()).hexdigest()
    status(f"{name} prefixes {len(ids)}")
    return meta, states.numpy(), raw.numpy(), raw_bare.numpy(), final.numpy()


def normalize(x):
    return x/np.sqrt((x*x).sum((-1,-2), keepdims=True))


def distances(g):
    d = g.diagonal(axis1=-2, axis2=-1)
    return np.sqrt(np.maximum(0, d[...,None]+d[...,None,:]-2*g))


def setup(n):
    k = np.arange(n)
    t = 2*np.pi*k/n
    bases = [k[:,None], np.log1p(k)[:,None], np.cos(np.pi*(k[:,None]+.5)*np.arange(1,4)/n),
             np.stack((np.cos(t), np.sin(t)), 1), np.stack((np.cos(t), np.sin(t), np.cos(2*t)), 1)]
    bases = [normalize(b-b.mean(0)) for b in bases]
    rng = np.random.default_rng(SEED+n)
    p = np.stack([k]+[rng.permutation(n) for _ in range(N)])
    i,j = np.triu_indices(n,1)
    ranks, wraps, residual = [], [], {}
    for key,b in zip(TEMPLATES,bases):
        d = distances(b@b.T)
        ranks.append(w8.rankunit(d[i,j].round(12)))
        wraps.append(d[0,-1]/d[0,n//2])
        if key in ("P3","C2","C3"):
            edges = np.diff(np.eye(n),axis=0)
            if key != "P3":
                edges = np.vstack((edges, np.eye(n)[0]-np.eye(n)[-1]))
            freq = np.arange(1,4) if key=="P3" else [2,2,4][:b.shape[1]]
            err = abs((edges.T@edges)@b-b*(2-2*np.cos(np.pi*np.array(freq)/n))).max()
            check(err < 1e-13, key)
            residual[key] = err
    r = np.stack(ranks)
    info = dict(permutations=p, coordinates=bases, wrap=wraps, eigen_max_error=residual)
    return info, [b[p] for b in bases], r[:,w9.edge_index(p)].reshape(-1,len(i)).T.copy()


def features(x):
    x = x-x.mean(1,keepdims=True)
    g = w9.gram(x)
    lam, v = np.linalg.eigh(g)
    lam = lam[:,::-1]
    lam = np.where(lam > lam[:,:1]*1e-13, lam, 0.)
    check((lam[:,0]>0).all(), "zero cloud")
    full = normalize(v[:,:,::-1]*np.sqrt(lam[:,None,:]))
    pc = normalize(full[:,:,:3])
    return g, full, pc, lam/lam.sum(1,keepdims=True)


def collect(name):
    info, states, raw, bare, final = capture(name)
    mid = info["middle"]
    layers = len(states)
    info["depth"] = ["W_embed"] + ["h"+str(i) for i in range(layers)] + ["Exit"] + [
        f"{stage}@{i}" for stage in STAGES for i in mid]
    out, offset, gains = {}, 0, {}
    for label, (_,words) in SETS.items():
        ix = slice(offset,offset+len(words))
        x,a,y,m,b,h = states[:,:,ix].transpose(1,0,2,3).astype(float)
        check(np.array_equal((x+a).astype("f"),y) and np.array_equal((y+m).astype("f"),h), label)
        gain = w8.dot(m-b,a)/w8.dot(a,a)
        gains[label] = gain[mid]
        off = h[mid]-np.minimum(gain[mid],0)[...,None]*a[mid]
        out[label] = features(np.concatenate((raw[None,ix], h, final[None,ix], x[mid], y[mid], h[mid], off)))
        offset += len(words)
    check(offset == states.shape[2], "coverage")
    info["middle_gain"] = gains
    offset = 0
    for key,words in PANELS.items():
        out["Bare"+key] = features(bare[None,offset:offset+len(words)].astype(float))
        offset += len(words)
    return info, out


def stats(z):
    """Final axis is identity then draws. Store exact rational p via numerator."""
    obs = z[...,0]
    ge = 1+(z[...,1:] >= obs[...,None]-1e-12).sum(-1)
    le = 1+(z[...,1:] <= obs[...,None]+1e-12).sum(-1)
    return dict(value=obs, upper=ge, lower=le, two=np.minimum(N+1,2*np.minimum(ge,le)))


def contrasts(z):
    # Stage axis first. All changes use the same permutation on both sides.
    return stats(np.stack((z[1]-z[0],z[2]-z[1],z[3]-z[1],z[3]-z[2])))


def trajectory(raw, first, mid, last, exit_state):
    return stats(np.stack((first-raw,mid-raw,exit_state-mid,exit_state-last)))


def competition(z):
    # Re-select the better cycle on every draw, after any requested depth averaging.
    return stats(np.stack((z[...,2,:]-z[...,3,:], z[...,2,:]-z[...,4,:],
                           z[...,2,:]-z[...,3:5,:].max(-2)),axis=-2))


def proc(a, b):
    # Orthonormal rotation after implicit zero-padding. Zero singular values contribute nothing.
    c = a.swapaxes(-1,-2)[:,None] @ b
    if c.shape[-1] == 1:
        return 2*np.sqrt((c*c).sum((-1,-2)))-1
    return 2*np.linalg.svd(c,compute_uv=False).sum(-1)-1


def evaluate(args):
    label, name = args
    g, full, pc, share = clouds[name][label]
    n = g.shape[1]
    info, bp, rp = templates[n]
    p = info["permutations"]
    i,j = np.triu_indices(n,1)
    df = distances(g)
    dp = distances(w9.gram(pc))
    # Preserve duplicate rows under the eigenbasis change.
    dp[df==0] = 0
    dr = w8.rankunit(np.stack((df[:,i,j]/np.sqrt(g.trace(axis1=1,axis2=2))[:,None],
                               dp[:,i,j]),1).round(12))
    rho = (dr @ rp).reshape(len(g),2,5,N+1)
    # U3 supplies an equal-axis check in addition to W9 score coordinates.
    u = normalize(pc/np.sqrt(np.where(share[:,:3]>0, share[:,:3], 1.))[:,None,:])
    fits = [np.stack([proc(x,b) for b in bp],1) for x in (pc,full,u)]
    z = np.concatenate((fits[0][:,None],fits[1][:,None],rho,fits[2][:,None]),1)
    check(abs(z).max() < 1+1e-10, label)
    check((df[:,0,n//2]>0).all(), "wrap denominator")
    wrap = df[:,0,-1]/df[:,0,n//2]
    gap = df[:,p[:,0],p[:,-1]]-df[:,p[:,0],p[:,n//2]]
    result = dict(depth=stats(z), difference=competition(z), spectrum=share, wrap=wrap,
                  endpoint_gap=stats(gap), distances=df[:,i,j], pc3=pc)
    if not label.startswith("Bare"):
        m = len(models[name]["middle"])
        mid = z[-4*m:].reshape(4,m,len(METRICS),5,N+1).mean(1)
        result.update(trajectory=trajectory(z[0],z[1],mid[2],z[-4*m-2],z[-4*m-1]),
                      middle=stats(mid), middle_difference=competition(mid), delta=contrasts(mid),
                      middle_wrap=wrap[-4*m:].reshape(4,m).mean(1),
                      middle_gap=stats(gap[-4*m:].reshape(4,m,N+1).mean(1)))
    return result


def pair(args):
    label, key = args
    a,b = key
    cross = label.endswith("D1_A10")
    left, right = (label[:-4],label[:-6]+"A10") if cross else (label,label)
    x, y = clouds[a][left][2], clouds[b][right][2]
    p = templates[x.shape[1]][0]["permutations"]
    if label.startswith("Bare"):
        return dict(depth=stats(proc(x,y[0,p])))
    ia, ib, weights, cells = align[key]
    def indices(name, calls):
        meta = models[name]
        levels = meta["middle"]
        start = len(meta["depth"])-4*len(levels)
        return np.concatenate(([0],1+calls[:9],[start-1],
                               *[start+t*len(levels)+calls[9:]-levels[0] for t in range(4)]))
    s = proc(x[indices(a,ia)],y[indices(b,ib)][:,p])
    mid = s[11:].reshape(4,len(cells),N+1)
    mean = np.einsum("tcp,c->tp",mid,weights)
    return dict(trajectory=trajectory(s[0],s[1],mean[2],s[9],s[10]),
                depth=stats(s[:11]), cells=stats(mid), middle=stats(mean), delta=contrasts(mean))


def replay(panels):
    old = reference["number"]["InputD1"]
    new = panels["InputD1"]
    pair_err = {k:new["pairs"][k]["middle"]["value"][2]-old["pairs"][k]["middle"]["value"][2]
                for k in w8.CROSS}
    rho_err = {k:new["models"][k]["middle"]["value"][2,2,1]-
               old["models"][k]["matched"]["stage"]["middle"]["value"][1][0][1][1] for k in models}
    return dict(pc3_R2_delta=pair_err, log1p_rho_delta=rho_err)


def main():
    global models, clouds, templates, align
    for path in (SCRIPT,SOURCE,w9.SOURCE):
        check(not any(isinstance(node,ast.Assert) for node in ast.walk(ast.parse(path.read_text()))),path)
    models, clouds = {}, {}
    for name in PATHS:
        models[name], clouds[name] = collect(name)
    templates = {n:setup(n) for n in (7,10,12)}
    keys = ["".join(k) for k in itertools.combinations(PATHS,2)]
    ordered = ["".join(k) for k in itertools.product(PATHS, repeat=2)]
    align = {k:w8.alignment(models[k[0]],models[k[1]]) for k in ordered}
    labels = list(clouds["Q"])
    panels = {label:dict(models={}, pairs={}) for label in labels}
    cross = {f+"D1_A10":{} for f in (*FRAMES,"Bare")}
    tasks = list(itertools.product(labels, PATHS))
    pairs = list(itertools.product(labels, keys))+list(itertools.product(cross, ordered))
    with ThreadPoolExecutor(max_workers=6) as pool:
        for (label,k), result in zip(tasks, pool.map(evaluate,tasks)):
            panels[label]["models"][k] = result
        status("templates")
        for (label,k), result in zip(pairs, pool.map(pair,pairs)):
            (cross[label] if label in cross else panels[label]["pairs"])[k] = result
    errors = replay(panels)
    check(max(abs(x) for row in errors.values() for x in row.values()) < 1e-4,errors)
    status(str(errors))
    schema = dict(
        capture="FP32 states: call x [x,a,x+a,m,f(x),h] x concatenated set_order x width. Raw/Exit: framed rows. Bare: panel_order.",
        readout="Last actual token, no special tokens. Bare is additional unprefixed static lookup only.",
        scores="value, upper, lower, two. All p fields are integer numerators over 501, inclusive ties within 1e-12, +1, two=min(501,2*min(upper,lower)).",
        null="PCG64(seed+n) 500 right/template relabelings following identity. Shared across calls, stages and tests. Endpoint gap relabels items.",
        trajectory=["h0-W_embed","middle_native-W_embed","Exit-middle_native","Exit-last_block"],
        metrics=METRICS, templates=TEMPLATES, stages=STAGES, delta=["attention","MLP","off-preMLP","off-native"],
        model="depth x metric x template. Depth labels in models[k].depth, Bare only W_embed. Middle replaces depth by stages, delta by contrasts.",
        difference=["P3-C2","P3-C3","P3-max(C2,C3)"], difference_axis="replaces template, max after aggregation",
        geometry="distances upper triangle row order full Euclidean, wrap first-last / first-floor(n/2), gap numerator minus denominator. Spectrum variance fractions, pc3 unit Frobenius PCA scores.",
        pair="PC3 R2. depth W_embed, 9 native samples, Exit (Bare W_embed alone). cells stage x [left call,right call,weight] index. middle weighted by common interval, delta as models. Cross-domain left digit, right letter.",
        tokenization="models[k].tokens[frame+panel] rows in panels_words order, count includes prefix, target_count counts pieces overlapping item.",
        middle_gain="middle call x item, dot(m-f(x),a)/dot(a,a). cancel_off=h-min(0,gain)*a.")
    obj = dict(script_sha256=sha(SCRIPT),w9_script_sha256=sha(SOURCE),w9_results_sha256=sha(REF),
               w8_script_sha256=sha(w9.SOURCE),w8_results_sha256=sha(w9.REF),w9_replay=errors,
               versions=dict(python=sys.version,torch=torch.__version__,numpy=np.__version__,
                             safetensors=safetensors.__version__,tokenizers=w8.tokenizers.__version__),
               seed=SEED,permutations=N,templates={n:t[0] for n,t in templates.items()},schema=schema,
               frames=FRAMES,panels_words=PANELS,panel_order=list(PANELS),set_order=list(SETS),
               models=models,middle_cells={k:v[3] for k,v in align.items()},cross_family=w8.CROSS,
               panels=panels,cross_domain=cross)
    raw = (json.dumps(obj,default=w9.json_value,allow_nan=False,sort_keys=True,separators=(",",":"))+"\n").encode()
    out = Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/"w10a_results.json"
    out.write_bytes(raw)
    status(f"{len(raw)} bytes {hashlib.sha256(raw).hexdigest()}")


if __name__ == "__main__":
    main()
