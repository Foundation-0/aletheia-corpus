"""W9-A. Local edits at observed calls, plus fixed-width number geometry."""
import ast
from collections import Counter
from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parents[1]
SOURCE = SCRIPT.with_name("probe_w8a_minimal_input_fingerprints.py")
REF = ROOT/"w8a_results.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


if sha(SOURCE) != "f44fbd12d341340010d4ae4cf60614621605e251a7587f3bd6d639eee4f094cb" or sha(REF) != "c8da2ba31f0485462675cb65e6c68c11fd21d8b8ee603542fe824a89c77030d1":
    raise RuntimeError("W8-A provenance")
spec = importlib.util.spec_from_file_location("w8", SOURCE)
w8 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w8)
np, torch, check, status = w8.np, w8.torch, w8.check, w8.status
dot, unit, ranks, center = w8.dot, w8.unit, w8.ranks, w8.center
SEED = 2100901
N = 500
torch.random.default_generator.manual_seed(SEED)
np.random.seed(SEED)
PANELS = dict(D1=list(range(10)), D2=[12,17,23,29,34,41,47,53,58,64,71,78,83,89,94,97],
              D3=[113,197,283,367,457,541,631,719,809,893,977])
FRAMES = ["Input: ", "Number: ", "Value: "]
SETS = {"W8": ("Input: ", w8.ITEMS)}
for frame in FRAMES:
    for label, nums in PANELS.items():
        SETS[frame[:-2]+label] = (frame, list(map(str, nums)))

# Extra checks on the largest strata with fixed counts in all five tokenizers.
# Subset the existing captures without changing the forward batch.
STRICT = {"D2":[41,47,53,58,64,71,78,83,89,94,97],
          "D3":[113,283,367,457,631,719,809,977]}


def trie(path, name):
    tok = w8.tokenizers.Tokenizer.from_file(str(path/"tokenizer.json"))
    nodes, ends, rows = {}, [], {}
    for label, (frame, words) in SETS.items():
        rows[label] = []
        for word in words:
            e = tok.encode(frame+word, add_special_tokens=False)
            ids = tuple(e.ids)
            target = sum(b > len(frame) for a, b in e.offsets)
            check(target and len(ids) > target, word)
            check(not label.endswith("D1") or target == 1, (label, word, e.tokens))
            rows[label].append(dict(ids=e.ids, pieces=e.tokens, count=len(ids),
                                    target_count=target, single=target == 1, offsets=e.offsets))
            for t in range(1, len(ids)+1):
                nodes.setdefault(ids[:t], len(nodes))
            ends.append(ids)
        check(len(set(ends[-len(words):])) == len(words), label)
        if label == "W8":
            old_size = len(nodes)
    # Preserve W8 framed row positions, reusing unused bare slots for numbers.
    if name != "H":
        offset = ref[name]["prefix_count"] - old_size
        keys = list(nodes)
        nodes = {k: i for i, k in enumerate(keys[old_size:old_size+offset]+keys[:old_size]+keys[old_size+offset:])}
    ends = [nodes[k] for k in ends]
    pos = torch.tensor([len(key)-1 for key in nodes])
    paths = torch.zeros(len(nodes), int(pos.max())+1, dtype=torch.long)
    for key, row in nodes.items():
        for t in range(len(key)):
            paths[row, t] = nodes[key[:t+1]]
    return rows, torch.tensor([key[-1] for key in nodes]), torch.tensor(ends), pos, paths


F, safetensors, PATHS, hone_table = w8.F, w8.safetensors, w8.PATHS, w8.hone_table
reference = json.loads(REF.read_text())
ref = reference["models"]


# Adapted from W8-A with a joint trie and no frozen-denominator readout.
@torch.inference_mode()
def capture(name):
    p = PATHS[name]
    cfg = json.loads((p/"config.json").read_text())
    hone = name == "H"
    layers, heads, width = (cfg[k] for k in ("num_hidden_layers", "num_attention_heads", "hidden_size"))
    kv = cfg["n_kv_heads" if hone else "num_key_value_heads"]
    dim = width//heads
    eps = cfg.get("rms_norm_eps", 1e-6)
    rows, ids, end, pos, paths = trie(p, name)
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
            chunks = out.split(ref[name]["prefix_count"])
            a = torch.cat([linear(chunk, "o", "wo") for chunk in chunks])
            y = x+a
            w = get(prefix+("norm2.weight" if hone else "post_attention_layernorm.weight")).float()
            # Match W8-A's MLP GEMM row count and b offset with zero padding.
            base = ref[name]["prefix_count"]
            z = F.pad(norm(y,w), (0,0,0,base+64-len(y)))
            z = torch.cat((z, F.pad(norm(x[end],w), (0,0,0,192-len(end)))))
            u = F.silu(linear(z, "gate", "w_gate"))*linear(z, "up", "w_up")
            out_m = linear(u, "down", "w_down")
            m, b = out_m[:len(ids)], out_m[base+64:base+64+len(end)]
            h = y+m
            data.append(torch.stack((x[end], a[end], y[end], m[end], b, h[end])))
            x = h
    states = torch.stack(data)
    check(states.dtype == torch.float32 and torch.isfinite(states).all(), name)
    meta["fp32_sha256"] = hashlib.sha256(states.numpy()).hexdigest()
    status(f"{name} prefixes {len(ids)}")
    return meta, states.numpy()


def gram(x):
    return x @ x.swapaxes(-1, -2)


def safe_unit(v):
    d = np.sqrt(dot(v,v))
    return v / np.where(d == 0, 1, d)[..., None]


def permutations(n, counts=None):
    rng = np.random.default_rng(SEED+n)
    idx = np.arange(n)
    groups = [idx] if counts is None else [idx[counts == t] for t in np.unique(counts)]
    p = np.tile(idx, (N+1,1))
    for row in p[1:]:
        for group in groups:
            row[group] = rng.permutation(group)
    return p


def stats(v):
    # Identity first. Count ties in both tails.
    obs, null = v[0], v[1:]
    ge = (null >= obs-1e-12).sum(0)
    le = (null <= obs+1e-12).sum(0)
    return dict(value=obs, ge=ge, le=le, p=(1+ge)/(N+1),
                p_two=np.minimum(1, 2*(1+np.minimum(ge,le))/(N+1)), null_mean=null.mean(0))


def surgery(name, data):
    x,a,y,m,b,h = data[:,:,:64].transpose(1,0,2,3).astype(float)
    check(np.array_equal((x+a).astype("f"),y) and np.array_equal((y+m).astype("f"),h), "residual")
    r = m-b
    gains = dot(r,a)/dot(a,a)
    old = np.array(reference["framed"]["models"][name]["opposition"])[:,:,2]
    check(np.array_equal(gains,old), (name,"native gain",abs(gains-old).max()))
    neg = np.minimum(gains,0)[...,None]*a
    seed = SEED+1000+list(PATHS).index(name)
    noise = np.random.default_rng(seed).standard_normal(a.shape)
    e = unit(a)
    f = unit(x-dot(x,e)[...,None]*e)
    for vec in (e,f,e,f):
        noise -= dot(noise,vec)[...,None]*vec
    u = unit(noise)
    length = np.sqrt(dot(neg,neg))
    ctrl = u*length[...,None]
    errors = [abs(dot(u,v)).max() for v in (unit(x),e)]
    errors.append((abs(np.sqrt(dot(ctrl,ctrl))-length)/np.where(length>0,length,1)).max())
    check(max(errors)<1e-12,errors)
    gs = [gram(z) for z in (y,h,y+b,h-neg,h-ctrl,r,neg,r-neg)]
    for g in gs[:5]:
        lam,v = np.linalg.eigh(g)
        lo = v[:,:,:-16]
        gs.append((lo*lam[:,None,:-16]) @ lo.swapaxes(1,2))
    # Right singular vectors for an external, W8-calibrated number tail.
    lam,v = np.linalg.eigh(gs[1])
    basis = (v[:,:,-16:].transpose(0,2,1) @ h)/np.sqrt(lam[:,-16:,None])
    mid = ref[name]["middle"]
    audit = dict(seed=seed, errors=errors, gains=gains, deleted_norm=length,
                 nonnegative_middle=int((gains[mid]>=0).sum()), total_middle=gains[mid].size)
    return np.stack(gs,1), basis, audit


def neighbors(g):
    norms = np.sqrt(g.diagonal(axis1=-2,axis2=-1))
    den = norms[...,None]*norms[...,None,:]
    cos = g/np.where(den>0,den,1)
    cos[den==0] = -np.inf
    idx = np.arange(g.shape[-1])
    cos[...,idx,idx] = -np.inf
    top = (-cos).argsort(-1,kind="stable")[...,:5]
    out = np.zeros_like(g,dtype=bool)
    np.put_along_axis(out,top,True,-1)
    return out & np.isfinite(cos)


def features(g):
    n = 64
    i,j = np.triu_indices(n,1)
    k = center(g)
    k = np.concatenate((k[...,i,j]*np.sqrt(2),k.diagonal(axis1=-2,axis2=-1)),axis=-1)
    return (safe_unit(k), neighbors(g[:,:8]).reshape(len(g),8,-1).astype(float)/np.sqrt(5*n),
            w8.rankunit(w8.cosine(g[:,:5])[...,i,j]))


def edge_index(p):
    n = p.shape[-1]
    i,j = np.triu_indices(n,1)
    edge = np.zeros((n,n),int)
    edge[i,j] = edge[j,i] = np.arange(len(i))
    return edge[p[:,i],p[:,j]]


def pair_summary(scores):
    # Permutation x representation x metric
    stage = scores[:,:5]
    return dict(stage=stats(stage), delta=stats(stage[:,1:]-stage[:,:1]),
                edit_minus_native=stats(stage[:,2:]-stage[:,1:2]),
                cancel_minus_matched=stats(stage[:,3]-stage[:,4]),
                response=stats(scores[:,5:,:2]))


def surgery_study(gs, align):
    p = permutations(64)
    edges = edge_index(p)
    indices = [np.column_stack((edges,p+edges.shape[1])),
               (p[:,:,None]*64+p[:,None,:]).reshape(N+1,-1),edges]
    feats = {k:features(g) for k,g in gs.items()}
    pairs, all_scores = {}, []
    for key in w8.CROSS:
        a,b = key
        ia,ib,w,cells = align[key]
        ia,ib = ia[9:],ib[9:]
        calls,inv = np.unique(ib,return_inverse=True)
        mat = np.zeros((len(calls),len(gs[a])))
        np.add.at(mat,(inv,ia),w)
        results,raw = [],[]
        for left,right,idx in zip(feats[a],feats[b],indices):
            raw.append(dot(left[ia],right[ib]))
            L = mat @ left.transpose(1,0,2)
            R = right[calls].transpose(1,0,2)
            null = np.zeros((N+1,len(L)))
            for j,(lset,rset) in enumerate(zip(L,R)):
                for l,r in zip(lset,rset):
                    null[:,j] += np.einsum("ij,j->i",r[idx],l)
            check(abs(null[0]-w@raw[-1]).max()<1e-12,"weighted null")
            results.append(null)

        def unpack(k,nn,rho):
            s = np.zeros((len(k),8,4))
            s[:,:,0],s[:,:,1] = k[:,:8],nn
            s[:,:5,2],s[:,:5,3] = rho,k[:,8:]
            return s

        scores = unpack(*results)
        all_scores.append(scores)
        record = pair_summary(scores)
        old = np.array(reference["framed"]["pairs"][key]["all"]["middle_deltas"])
        err = abs(record["delta"]["value"][0]-np.r_[old[1,[0,2,1]],old[3,0]])
        check(err.max()<1e-12,(key,err))
        check(cells == reference["framed"]["pairs"][key]["middle_cells"],"intervals")
        s = unpack(*raw)
        # Sensitivity on the common nonzero support, with explicit coverage.
        conditional,used = [],[]
        for i,j in zip(ia,ib):
            ca,cb = gs[a][i,6],gs[b][j,6]
            ok = (ca.diagonal()>0)&(cb.diagonal()>0)
            used.append(int(ok.sum()))
            if ok.sum() < 6:
                conditional.append([0.,0.])
                continue
            ga,gb = [g[ok][:,ok] for g in (ca,cb)]
            conditional.append([dot(unit(center(ga).ravel()),unit(center(gb).ravel())),
                                (neighbors(ga)&neighbors(gb)).sum()/(5*ok.sum())])
        mass = w@(np.array(used)>=6)
        record.update(w8_abs_error=err, middle_cells=cells, cell_stage=s[:,:5],
                      cell_response=s[:,5:,:2], common_nonzero=used,
                      negative_common_mass=mass, negative_common_middle=w@np.array(conditional)/mass)
        pairs[key] = record
        status(key+" surgery")
    return dict(pairs=pairs, mean=pair_summary(np.mean(all_scores,0)))


def reduce_depth(scores, info):
    return dict(middle=stats(scores[:,info["middle"]].mean(1)), samples=stats(scores[:,info["samples"]]))


def tests_order(dist, numbers, rows, info, restricted):
    n = len(numbers)
    i,j = np.triu_indices(n,1)
    words = list(map(str,numbers))
    counts = np.array([[r["target_count"],r["count"]] for r in rows])
    equal = (counts[i] == counts[j]).all(1)
    check(np.array_equal(equal, counts[i,0]==counts[j,0]), "count strata")
    mask = equal if restricted else np.ones_like(equal)
    p = permutations(n,counts[:,0] if restricted else None)
    # The differences of logs rank exactly as ratios. Avoid breaking ties via log rounding.
    targets = [abs(np.subtract.outer(numbers,numbers))[i,j]]
    for add in ([1,0] if min(numbers)>0 else [1]):
        ratio = [Fraction(numbers[b]+add,numbers[a]+add) for a,b in zip(i,j)]
        lookup = {r:k for k,r in enumerate(sorted(set(ratio)))}
        targets.append([lookup[r] for r in ratio])
    X = ranks(dist[...,mask])
    Y = ranks(np.array(targets)[:,edge_index(p)[:,mask]].transpose(1,0,2))
    controls = [[int(x[-d]==y[-d]) for d in range(1,len(x)+1)] +
                [sum((Counter(x)&Counter(y)).values()),int(eq)]
                for x,y,eq in zip(np.array(words)[i],np.array(words)[j],equal)]
    design = ranks(np.array(controls)[mask].T).T
    u,sv,_ = np.linalg.svd(design,full_matrices=False)
    basis = u[:,sv>sv[0]*1e-12]

    def residual(t):
        return t-(t@basis)@basis.T

    def score(x,y):
        out = unit(y).reshape(-1,y.shape[-1]) @ unit(x).reshape(-1,x.shape[-1]).T
        return out.reshape(*y.shape[:2],*x.shape[:-1]).transpose(0,2,3,4,1)

    # permutation x call x stage x distance x target x adjustment
    vals = np.stack([score(X,Y),score(residual(X),residual(Y))],-1)
    delta = vals[:,:,[1,2,2]]-vals[:,:,[0,0,1]]
    return dict(n_pairs=int(mask.sum()), rank=basis.shape[1], stage=reduce_depth(vals,info),
                changes=reduce_depth(delta,info))


def number_model(label, data, basis, info, strict=False):
    numbers = PANELS[label[-2:]]
    rows = info["tokens"][label]
    if strict:
        idx = [numbers.index(x) for x in STRICT[label[-2:]]]
        numbers = [numbers[i] for i in idx]
        rows = [rows[i] for i in idx]
        data = data[:,:,idx]
        check(len({(r["target_count"],r["count"]) for r in rows})==1,"strict stratum")
    x,a,y,m,b,h = data.transpose(1,0,2,3).astype(float)
    coeff = dot(a,m-b)/dot(a,a)
    off = h-np.minimum(0,coeff)[...,None]*a
    tail = h-(h@basis.swapaxes(1,2))@basis
    g = np.stack([gram(z) for z in (y,h,off,tail)],1)
    n = len(numbers)
    i,j = np.triu_indices(n,1)
    k = g[:,:3]
    dist = np.stack([k[...,i,i]+k[...,j,j]-2*k[...,i,j],1-w8.cosine(k)[...,i,j]],-2)
    full = tests_order(dist,numbers,rows,info,False)
    matched = full if len({r["target_count"] for r in rows})==1 else tests_order(dist,numbers,rows,info,True)
    cg = center(g[:,[1,3]])
    lam,v = np.linalg.eigh(cg)
    check((lam[:,:,-3]>0).all(),"PCA")
    ratio = lam[:,:,::-1]/lam.sum(-1,keepdims=True)
    var = ratio[:,:,:2].cumsum(-1)
    pcs = v[:,:,:,::-1][:,:,:,:3]*np.sqrt(lam[:,:,::-1][:,:,:3])[:,:,None,:]
    p = permutations(n)
    abs_rho = abs(np.einsum("pn,lhn->plh",w8.rankunit(p),w8.rankunit(pcs[...,0])))
    pca = dict(var_middle=var[info["middle"]].mean(0), var_samples=var[info["samples"]],
               abs_pc1_rho=reduce_depth(abs_rho,info))
    result = dict(full=full,matched=matched,pca=pca,gains=coeff,numbers=numbers)
    return result,(unit(cg[:,0].reshape(len(h),-1)),
                   w8.rankunit(w8.cosine(g[:,1])[:,i,j]), unit(pcs[:,0].reshape(len(h),-1)).reshape(len(h),n,3))


def curve_pair(A,B,alignment,p):
    ia,ib,w,cells = alignment
    n = p.shape[1]
    scores = []
    # Same right item permutation at every matched depth and metric.
    for left,right,idx in zip(A[:2],B[:2],[(p[:,:,None]*n+p[:,None,:]).reshape(N+1,-1),edge_index(p)]):
        scores.append(np.einsum("ld,lpd->pl",left[ia],right[ib][:,idx]))
    cross = A[2][ia].transpose(0,2,1)[:,None] @ B[2][ib][:,p]
    # Both centered top-3 score clouds have unit Frobenius norm.
    # min_Q ||A-BQ||^2 = 2-2||A'B||_* for Q in O(3).
    proc = 2*np.linalg.svd(cross,compute_uv=False).sum(-1).T-1
    scores.append(proc)
    vals = np.stack(scores,-1)
    return dict(middle=stats(np.einsum("plm,l->pm",vals[:,9:],w)),samples=stats(vals[:,:9]),
                cells=vals[0,9:])


def json_value(x):
    if isinstance(x,(np.ndarray,np.generic)):
        return x.tolist()
    raise TypeError(type(x))


def main():
    for path in (SCRIPT,SOURCE):
        check(not any(isinstance(x,ast.Assert) for x in ast.walk(ast.parse(path.read_text()))),"AST")
    models,gs,audits = {},{},{}
    panels = {k:dict(models={},pairs={}) for k in SETS if k!="W8"}
    strict = {k:dict(models={},pairs={}) for k in panels if k[-2:] in STRICT}
    features_num = {k:{} for k in panels}
    features_strict = {k:{} for k in strict}
    for name in PATHS:
        info,data = capture(name)
        for field in ("path","weight_sha256_or_cache_blob","config_sha256","tokenizer_sha256",
                      "tokenizer_config_sha256","middle","samples"):
            check(info[field]==ref[name][field],(name,field))
        check(json.loads(json.dumps(info["tokens"]["W8"]))==ref[name]["tokens"]["framed"],"tokens")
        models[name] = info
        gs[name],basis,audits[name] = surgery(name,data)
        offset = 64
        for label,panel in panels.items():
            end = offset+len(SETS[label][1])
            args = label,data[:,:,offset:end],basis,info
            panel["models"][name],features_num[label][name] = number_model(*args)
            if label in strict:
                strict[label]["models"][name],features_strict[label][name] = number_model(*args,strict=True)
            offset = end
        check(offset == data.shape[2],"coverage")
        del data
        status(name+" reductions")
    align = {k:w8.alignment(models[k[0]],models[k[1]]) for k in w8.CROSS}
    split = surgery_study(gs,align)
    for results,features in ((panels,features_num),(strict,features_strict)):
        for label,panel in results.items():
            p = permutations(len(panel["models"]["Q"]["numbers"]))
            for key in w8.CROSS:
                a,b = key
                panel["pairs"][key] = curve_pair(features[label][a],features[label][b],align[key],p)
            status(label+" alignment n="+str(p.shape[1]))
    schema = dict(
        capture="FP32 call x [x,a,y,m,b,h] x concatenated sets in set_order x width",
        surgery_metrics=["CKA","mKNN5","Mantel_cos","tail16_CKA"],
        surgery_stages=["y","native","no_a","cancel_off","matched_orth"],
        surgery_delta="last four stages minus y, edit_minus_native last three minus native",
        response="rows r, r_neg, r_orth (negative removed only), columns CKA, mKNN5. Zero centered Gram maps to zero. Zero rows have no cosine edges. Common nonzero sensitivity renormalizes weights on cells with >=6 joint active rows.",
        errors=["max_abs_u_dot_unit_x","max_abs_u_dot_unit_a","max_relative_norm_error"],
        number_order="stage or changes x [euclidean,cosine distance] x [abs,log1p,log (D2/D3 only)] x [raw,partial]",
        number_stage=["y","native","cancel_off"],changes=["native-y","cancel_off-y","cancel_off-native"],
        controls="ranked positional equalities from right, multiset digit overlap, target and total token-count match",
        pca="rows native, W8-projected tail. var columns PC1, PC1+2. absolute PC1 Spearman before depth averaging",
        pairs=["CKA","Mantel_cos","R2_unit_O3"],
        depth="samples start with 9 calls in models.samples order. middle uses models.middle or surgery.pairs[key].middle_cells with [call A,call B,weight]",
        null="500 PCG64(seed+n) permutations after identity, common across stages and calls. Right labels for pairs, numeric labels for order, within target counts for matched order. Upper p=(1+ge)/501. p_two=min(1,2*(1+min(ge,le))/501), tolerance 1e-12. Surgery mean uses same right relabeling per pair.",
        tail="surgery per-stage uncentered top16 on W8. Number PCA removes W8 native right singular directions from h before centering.")
    obj = dict(script_sha256=sha(SCRIPT),w8_script_sha256=sha(SOURCE),w8_results_sha256=sha(REF),
               versions=dict(python=sys.version,torch=torch.__version__,numpy=np.__version__,
                             safetensors=safetensors.__version__,tokenizers=w8.tokenizers.__version__),
               seed=SEED, permutations=N, schema=schema, models=models, audit=audits,
               sets=SETS,set_order=list(SETS),surgery=split,number=panels,constant_stratum=strict)
    raw = (json.dumps(obj,default=json_value,allow_nan=False,sort_keys=True,separators=(",",":"))+"\n").encode()
    out = Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/"w9a_results.json"
    out.write_bytes(raw)
    status(f"{len(raw)} bytes {hashlib.sha256(raw).hexdigest()}")


if __name__ == "__main__":
    main()

