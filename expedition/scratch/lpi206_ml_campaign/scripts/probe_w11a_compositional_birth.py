"""W11-A. Readout-only interventions with causal prefix reuse, CPU FP32."""
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parents[1]
SOURCE = SCRIPT.with_name("probe_w10a_spectral_laplacian_peel.py")
REF = ROOT / "w10a_results.json"


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


if (sha(SOURCE) != "848b8025c1659c3c1dd3c183cfacc7aa600edd31705dd3567b0bac3ed6bb3fa3"
        or sha(REF) != "4465f2b59e2294da070b7247c10986962bed6385970a616ac115082e9c322a68"):
    raise ValueError("W10-A provenance")
spec = importlib.util.spec_from_file_location("w10", SOURCE)
w10 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w10)
w8 = w10.w8
np, torch, F = w8.np, w8.torch, w8.F
from scipy.stats import rankdata

REFDATA = json.loads(REF.read_text())
SEED = 2101101
ADD = [(a, k-a) for k in range(2, 10) for a in range(1, k)]
ZERO = [(a, k-a) for k in range(1, 10) for a in (0, k)]
PAIRS = ADD + ZERO
PROMPTS = ([f"{a} + {b} =" for a, b in PAIRS[:36]] +
           [f"{k+1} - 1 =" for k in range(2, 9)] +
           [f"{a} + {b} =" for a, b in ZERO] +
           [f"After {k-1} is" for k in range(2, 10)] +
           [f"Before {k+1} is" for k in range(2, 9)])
TARGET = np.array([a+b for a,b in ADD] + list(range(2,9)) +
                  [a+b for a,b in ZERO] + list(range(2,10)) + list(range(2,9)))
PANELS = dict(ADD_DISJOINT=np.arange(36), SUB_DISJOINT=np.arange(36,43),
              ADD_EQ=np.r_[0:36,43:61], ZERO=np.arange(43,61),
              SUCC=np.arange(61,69), PRED=np.arange(69,76))
ACTIVE = list(PANELS)[:2]
N = 43
A, B = np.array(ADD).T
K = A+B
I, J = np.triu_indices(36, 1)
PERMS = {}
for size in (7,8,10):
    rng = np.random.default_rng(SEED+size)
    PERMS[size] = np.array([np.arange(size)]+[rng.permutation(size) for _ in range(500)])


def audit(p, ref):
    tok = w8.tokenizers.Tokenizer.from_file(str(p/"tokenizer.json"))

    def encode(text):
        return tok.encode(text, add_special_tokens=False).ids

    bare = [encode(str(i)) for i in range(10)]
    spaced = [encode(" "+str(i)) for i in range(10)]
    digits = [r[0] for r in bare]
    if any(len(r)!=1 for r in bare) or len(set(digits))!=10:
        raise ValueError("digit IDs")
    rows = [encode(s) for s in PROMPTS]
    for i, (s, ids, k) in enumerate(zip(PROMPTS, rows, TARGET)):
        for d in range(10):
            if encode(s+str(d)) != ids+[digits[d]]:
                raise ValueError((s,d,"suffix boundary"))
        if i < N or i >= 61:
            if str(k) in s or {digits[k],spaced[k][-1]}.intersection(ids):
                raise ValueError((s,k,"leak"))
    lasts = {}
    for label, ix in PANELS.items():
        last_token_ids = [rows[i][-1] for i in ix]
        if len(set(last_token_ids)) != 1 or len({len(rows[i]) for i in ix}) != 1:
            raise ValueError(label)
        lasts[label] = last_token_ids[0]
    if len(set(lasts.values())) != 2 or lasts["SUCC"] != lasts["PRED"]:
        raise ValueError(lasts)
    if bare != [r["ids"] for r in ref["tokens"]["BareD1"]]:
        raise ValueError("W10 digits")
    return tok, dict(ids=rows, digits=digits, spaced=spaced, final=lasts)


def center(x):
    return x-x.mean(0)


def unit(x):
    return x/np.linalg.norm(x)


def corr(x,y):
    if np.ptp(x)==0 or np.ptp(y)==0:
        return None
    return unit(center(x)) @ unit(center(y))


def basis(x):
    u,s,_ = np.linalg.svd(center(x), full_matrices=False)
    return u[:,s>s[0]*1e-12]


def groups(k):
    return (k[:,None]==np.unique(k)).astype(float)


BASES = dict(value=basis(groups(K)), a=basis(groups(A)), b=basis(groups(B)),
             linear_ab=basis(np.c_[A,B]), categorical_ab=basis(np.c_[groups(A),groups(B)]))
BASES["joint"] = basis(np.c_[groups(A),groups(B),groups(K)])


def distance_rank(x):
    return rankdata(abs(x[I]-x[J]))


CONTROL = basis(np.c_[distance_rank(A),distance_rank(B)])


def residual(x):
    x = center(x)
    return x-CONTROL@(CONTROL.T@x)


def partition(x):
    x = center(x)
    total = (x*x).sum()
    if total==0:
        return dict(variance=0)
    out = {k:((v.T@x)**2).sum()/total for k,v in BASES.items()}
    d = w10.distances(x@x.T)[I,J]
    r = residual(rankdata(d))
    out.update(variance=total/len(x), unique_value=out["joint"]-out["categorical_ab"],
               value_over_ab=out["value"]/out["categorical_ab"],
               partial_k=corr(r,residual(distance_rank(K))),
               partial_log=corr(r,residual(distance_rank(np.log1p(K)))))
    return out


def factor(x):
    # Scores reproduce singular values of the wide cross-product by isometry.
    x = center(x)
    vals,u = np.linalg.eigh(x@x.T)
    if vals[-1]<=0:
        raise ValueError("zero cloud outside lookup")
    s = np.sqrt(np.where(vals>vals[-1]*1e-13, vals, 0))[::-1]
    scores = u[:,::-1]*s
    axes = (scores[:,:3].T@x)/s[:3,None]**2
    return (unit(scores[:,:3]),unit(scores)), axes


def fit(x,y):
    return 2*np.linalg.svd(x.T@y,compute_uv=False).sum(-1)-1


def compare(x,y):
    if not np.ptp(x,axis=0).any():
        return dict(pc3=0,full=0,cos=None,overlap3=None)
    (a,b),v = factor(x)
    (c,d),w = factor(y)
    return dict(pc3=fit(a,c),full=fit(b,d),cos=(unit(center(x))*unit(center(y))).sum(),
                overlap3=((v@w.T)**2).sum()/3)


def centroids(x):
    return np.stack([x[K==k].mean(0) for k in range(2,10)])


def geometry(x):
    add = x[:36]
    c,sub = centroids(add)[:7],x[36:N]
    out = partition(add)
    out.update({"transfer_"+k:v for k,v in compare(c,sub).items()})
    out["raw_cos"] = ((c*sub).sum(1)/np.linalg.norm(c,axis=1)/np.linalg.norm(sub,axis=1)).mean()
    return out


def digit_metrics(logp, ix):
    k = TARGET[ix]
    p = logp[ix]
    e = np.exp(p)@np.arange(10)
    lp = p[np.arange(len(ix)),k]
    return dict(correct=int((p.argmax(1)==k).sum()), accuracy=(p.argmax(1)==k).mean(),
                logp=lp.mean(), p=np.exp(lp).mean(), pearson=corr(e,k),
                rho=corr(rankdata(e),rankdata(k)))


def logsoftmax(logits):
    return logits-torch.logsumexp(logits,1,keepdim=True)


def behavior(z, head, tokens, tok, native=None):
    # Rank uses strict greater-than.
    scores = F.linear(z,head)
    digit = scores[:,tokens["digits"]].double()
    lp = logsoftmax(digit).numpy()
    target_ids = torch.tensor(np.array(tokens["digits"])[TARGET[:len(z)]])
    true = scores.gather(1,target_ids[:,None])
    full_lp = (true[:,0].double()-torch.logsumexp(scores.double(),1)).numpy()
    ranks = (1+(scores>true).sum(1)).numpy()
    top = scores.argmax(1).tolist()
    panels = {}
    for label,ix in PANELS.items():
        if ix.max()>=len(z):
            continue
        row = digit_metrics(lp,ix)
        row.update(full_logp=full_lp[ix].mean(), full_p=np.exp(full_lp[ix]).mean(),
                   full_correct=int((np.array(top)[ix]==target_ids.numpy()[ix]).sum()),
                   mean_rank=ranks[ix].mean())
        if native is not None:
            old = native["log_simplex"][ix]
            row["KL"] = (np.exp(old)*(old-lp[ix])).sum(1).mean()
            row["delta"] = {k:row[k]-native["panels"][label][k] for k in
                            ("accuracy","correct","logp","p","full_logp","full_p","full_correct","mean_rank")}
        panels[label] = row
    return dict(panels=panels, log_simplex=lp, p_true=np.exp(lp[np.arange(len(z)),TARGET[:len(z)]]),
                full_logp=full_lp, full_p=np.exp(full_lp), rank=ranks, top_id=top,
                top_piece=[tok.id_to_token(t) for t in top])


def passive(name):
    meta, states, raw, bare, final = w10.capture(name)
    ref = REFDATA["models"][name]
    for key in ("path","snapshot","weight_sha256_or_cache_blob","config_sha256",
                "tokenizer_sha256","tokenizer_config_sha256","middle","samples",
                "states_fp32_sha256","raw_fp32_sha256","bare_fp32_sha256","exit_fp32_sha256"):
        if meta[key]!=ref[key]:
            raise ValueError((name,key))
    x,a,y,m,b,h = states[:,:,:10].transpose(1,0,2,3).astype(float)
    g = w8.dot(m-b,a)/w8.dot(a,a)
    return dict(W_embed=raw[:10].astype(float), Exit=final[:10].astype(float),
                **{f"y{i}":v for i,v in enumerate(y)},
                **{f"h{i}":v for i,v in enumerate(h)}), g


def summaries(g,mid):
    def stats(x):
        return dict(mean=x.mean(), clipped=np.minimum(0,x).mean(), negative=(x<0).mean())
    return dict(values=g, all=stats(g), middle=stats(g[mid]))


def mean_rows(rows):
    return {key:np.mean([r[key] for r in rows]) for key in rows[0]}


def delta(row,base):
    return {k:v-base[k] for k,v in row.items()}


def opposition(m,b,a):
    return ((m-b)*a).sum(1,keepdim=True)/a.square().sum(1,keepdim=True)


def edits(a,g,control_a,noise):
    q = g.clamp_max(0)*a
    radius = q.norm(dim=1,keepdim=True)
    u = F.normalize(control_a,dim=1)
    rand = noise-(noise*u).sum(1,keepdim=True)*u
    orth = radius*F.normalize(rand,dim=1)
    err = float(((orth.norm(dim=1,keepdim=True)-radius).abs()/radius.clamp_min(1e-30)).max())
    dot = float((F.normalize(orth,dim=1)*u).sum(1).abs().max())
    if max(err,dot)>2e-6:
        raise ValueError((err,dot))
    return q,orth,dict(relative_norm_error=err,abs_cos=dot,mean_radius=float(radius.mean()))


def prefixes(rows):
    lookup = {}
    for row in rows:
        for i in range(1,len(row)+1):
            lookup.setdefault(tuple(row[:i]),len(lookup))
    last = torch.tensor([lookup[tuple(row)] for row in rows])
    path = torch.zeros(len(lookup),max(map(len,rows)),dtype=torch.long)
    for seq,idx in lookup.items():
        path[idx,:len(seq)] = torch.tensor([lookup[seq[:i]] for i in range(1,len(seq)+1)])
    leaves = {tuple(r) for r in rows}
    if len(last.unique()) != len(rows) or any(tuple(row[:i]) in leaves
            for row in rows for i in range(1,len(row))):
        raise ValueError("prompts must be distinct leaves")
    return torch.tensor([s[-1] for s in lookup]),last,path,torch.tensor([len(s)-1 for s in lookup])


@torch.inference_mode()
def run(name):
    p = w8.PATHS[name]
    ref = REFDATA["models"][name]
    cfg,mid = ref["config"],ref["middle"]
    weights = p/"model.safetensors"
    digest = sha(weights)
    if digest!=(ref["weight_sha256_or_cache_blob"] if name=="H" else weights.readlink().name):
        raise ValueError((name,"weight digest"))
    anchor, pg = passive(name)
    tok,tokens = audit(p,ref)
    ids,leaves,paths,pos = prefixes(tokens["ids"] + [r["ids"] for r in ref["tokens"]["InputD1"]])
    end,passive_ids = leaves[:-10],leaves[-10:]
    replay = {}
    read = end[:N]
    hone = name=="H"
    width,heads,kv,L = (cfg[k] for k in ("hidden_size","num_attention_heads",
                                          "num_key_value_heads","num_hidden_layers"))
    dim = width//heads
    eps = cfg.get("rms_norm_eps",1e-6)
    phase = torch.outer(pos.float(),1/(cfg["rope_theta"]**(torch.arange(0,dim,2).float()/dim)))
    table = w8.hone_table(p) if hone else None
    states, lens, branches, records, gains = {}, {}, {}, {}, []
    gen = torch.Generator().manual_seed(SEED+ord(name))
    with w8.safetensors.safe_open(weights,framework="pt",device="cpu") as f:
        get = f.get_tensor
        emb = get("tok_emb.weight" if hone else "model.embed_tokens.weight")
        if not cfg["tie_word_embeddings"] or "lm_head.weight" in f.keys():
            raise ValueError("expected W10 tied checkpoint with omitted alias")
        head = emb
        tie = dict(tie_word_embeddings=cfg["tie_word_embeddings"], serialized_head=False,
                   shared_storage=head.untyped_storage().data_ptr()==emb.untyped_storage().data_ptr(),
                   equal=torch.equal(head,emb), linf=0 if head is emb else float((head-emb).abs().max()))
        static = emb[tokens["digits"]].double().numpy()
        if not np.array_equal(emb[[r["ids"][-1] for r in ref["tokens"]["InputD1"]]].double().numpy(),
                              anchor["W_embed"]):
            raise ValueError("passive IDs")
        digit_head = head[tokens["digits"]].float()
        last_norm = get("out_norm.weight" if hone else "model.norm.weight").float()

        def norm(t,w):
            return t*torch.rsqrt(t.square().mean(-1,keepdim=True)+eps)*w

        def observe(tag,t):
            states[tag] = t.double().numpy()
            z = t if tag=="Exit" else norm(t,last_norm)
            lp = logsoftmax(F.linear(z,digit_head).double()).numpy()
            lens[tag] = {k:digit_metrics(lp,ix) for k,ix in PANELS.items()}

        x = emb[ids].float()
        observe("W_embed",x[end])
        for ix in PANELS.values():
            if np.ptp(states["W_embed"][ix],axis=0).any():
                raise ValueError("lookup variance")
        if hone:
            x = norm(x,get("in_norm.weight").float())
        native_size = len(x)
        for i in range(L):
            if hone and i%6==0:
                x = x+get("step_mod")[i//6,0,0].float()
            prefix = f"blocks.{i%6}." if hone else f"model.layers.{i}."
            # Duplicate only leaf queries. Self K,V must follow the edited branch.
            source = torch.cat((torch.arange(native_size),read.repeat(len(branches))))
            route = paths[source]
            tpos = pos[source]
            idx = torch.arange(len(x))
            route[idx,tpos] = idx
            c,s = phase[source,None].cos(),phase[source,None].sin()

            def rotate(t):
                t = t.reshape(len(x),-1,dim)
                u,v = (t[...,::2],t[...,1::2]) if hone else t.chunk(2,-1)
                l,r = u*c-v*s,u*s+v*c
                return torch.stack((l,r),-1).flatten(-2) if hone else torch.cat((l,r),-1)

            def linear(t,part,short):
                if hone:
                    code = get(prefix+short+".codes_u8")
                    w = table[code.long()].flatten(1)*get(prefix+short+".row_scale").float()[:,None]
                    return F.linear(t,w)
                key = prefix+("self_attn." if len(part)==1 else "mlp.")+part+"_proj."
                bias = get(key+"bias").float() if name!="S" and part in ("q","k","v") else None
                return F.linear(t,get(key+"weight").float(),bias)

            z = norm(x,get(prefix+("norm1.weight" if hone else "input_layernorm.weight")).float())
            q = rotate(linear(z,"q","wq")).view(len(x),kv,heads//kv,dim)
            k = rotate(linear(z,"k","wk"))
            if hone:
                kb = get(prefix+"k_bias").float()[0,:,0]
                k = k+rotate((kb-kb.mean(-1,keepdim=True)).expand(len(x),-1,-1))
            v = linear(z,"v","wv").view(len(x),kv,dim)
            mask = torch.arange(route.shape[1])[None,:]>tpos[:,None]
            score = (q@k[route].permute(0,2,3,1))*dim**-.5
            attn = score.masked_fill(mask[:,None,None,:],-torch.inf).softmax(-1)
            a = linear((attn@v[route].transpose(1,2)).reshape_as(x),"o","wo")
            y = x+a
            observe(f"y{i}",y[end])
            w = get(prefix+("norm2.weight" if hone else "post_attention_layernorm.weight")).float()
            # Only ongoing cancel_off schedules require a new f(x).
            ids_b = {"native":read}
            if i:
                ids_b["all"] = branches["all_cancel_off"]
            if mid[0]<i<=mid[-1]:
                ids_b["window"] = branches["window_cancel_off"]
            ib = torch.cat(list(ids_b.values()))
            z = torch.cat((norm(y,w),norm(x[ib],w)))
            u = F.silu(linear(z,"gate","w_gate"))*linear(z,"up","w_up")
            m,b = linear(u,"down","w_down").split((len(x),len(ib)))
            del z,u
            g = dict(zip(ids_b,opposition(m[ib],b,a[ib]).split(N)))
            gains.append(g["native"][:,0].double().numpy())
            h = y+m
            observe(f"h{i}",h[end])
            ref_h = anchor[f"h{i}"]
            replay[i] = np.linalg.norm(h[passive_ids].double().numpy()-ref_h)/np.linalg.norm(ref_h)
            if replay[i]>0.001:
                raise ValueError(("decoder agreement",i,replay[i]))
            noise = torch.randn(N,width,generator=gen)
            plans = ["all"] + (["window",f"single_{i}"] if i in mid else [])
            for plan in plans:
                off,orth = plan+"_cancel_off",plan+"_matched_orth"
                left,right = branches.get(off,read),branches.get(orth,read)
                dq,du,diagnostics = edits(a[left],g.get(plan,g["native"]),a[right],noise)
                for key,base,edit in ((off,left,dq),(orth,right,du)):
                    if key not in branches:
                        branches[key] = torch.arange(len(h),len(h)+N)
                        h = torch.cat((h,h[base]-edit))
                        records[key] = dict(checks={},middle_calls={})
                    else:
                        h[base] -= edit
                    records[key]["checks"][i] = diagnostics
            if i in mid:
                for key,ix in branches.items():
                    records[key]["middle_calls"][i] = geometry(h[ix].double().numpy())
            x = h
            if i%6==5:
                w8.status(f"{name} h{i} {len(x)} rows")
        out = torch.cat((x[end],x[native_size:]))
        if hone:
            out = w10.hone_exit(out,get,cfg)
        out = norm(out,last_norm)
        observe("Exit",out[:len(end)])
        head = head.float()
        native = behavior(out[:len(end)],head,tokens,tok)
        for key,t in zip(branches,out[len(end):].split(N)):
            records[key]["behavior"] = behavior(t,head,tokens,tok,native)
            records[key]["Exit"] = geometry(t.double().numpy())
    del head
    gs = np.array(gains)
    gain = {k:summaries(gs[:,PANELS[k]],mid) for k in ACTIVE}
    gain.update(Input=summaries(pg,mid), Input5=summaries(pg[:,5],mid))
    result = dict(replay_relative_error=replay,weight_sha256=digest,tokens=tokens,tie=tie,gain=gain,lens=lens,native=native,edits=records,
                  middle=mid,samples=ref["samples"],lookup=dict(rank=0,variance=0))
    for field in ("path","snapshot","config_sha256","tokenizer_sha256","weight_sha256_or_cache_blob",
                  "tokenizer_config_sha256","states_fp32_sha256","exit_fp32_sha256"):
        result[field] = ref[field]
    return analyze(result,states,anchor,static)


def analyze(result,states,anchor,static):
    mid = result["middle"]
    trajectory = {}
    clouds = {k:{} for k in ACTIVE+["Input"]}
    for tag,x in states.items():
        c = centroids(x[:36])
        row = dict(geometry=geometry(x), W_embed=compare(c,static[2:]),
                   W_unembed=compare(c,static[2:]), Input=compare(c,anchor[tag][2:]),
                   succ_pred=compare(x[61:68],x[69:76]),
                   add_succ=compare(c,x[61:69]),
                   swap=compare(x[:36][A==1][1:],x[:36][B==1][1:]))
        trajectory[tag] = row
        for key,t in zip(clouds,(c,x[36:N],anchor[tag])):
            if tag!="W_embed" or key=="Input":
                clouds[key][tag] = factor(t)[0]
    # Interpolate actual residuals, never interpolate PCA bases across calls.
    L = result["samples"][-1]+1
    for j in range(11):
        i,r = divmod(j*(L-1),10)
        for key,data in clouds.items():
            src = anchor if key=="Input" else states
            t = ((10-r)*src[f"h{i}"]+r*src[f"h{min(L-1,i+1)}"])/10
            if key!="Input":
                t = centroids(t[:36]) if key==ACTIVE[0] else t[36:N]
            data[f"d{j}"] = factor(t)[0]
    clouds.update({key:factor(static)[0] for key in ("W_embed","W_unembed")})
    # A control consisting entirely of surface vectors, with no arithmetic operation.
    echo = np.c_[static[A],static[B]]
    clouds["echo"] = factor(centroids(echo))[0]
    result.update(trajectory=trajectory,echo=partition(echo),
                  static_within=compare(static,static))
    base = {i:trajectory[f"h{i}"]["geometry"] for i in mid}
    result["middle_native"] = mean_rows(list(base.values()))
    for record in result["edits"].values():
        calls = record["middle_calls"]
        record["middle"] = mean_rows([calls.get(i,base[i]) for i in mid])
        record["middle_delta"] = delta(record["middle"],result["middle_native"])
        record["Exit_delta"] = delta(record["Exit"],trajectory["Exit"]["geometry"])
        first = min(record["checks"])
        if first in mid:
            record["local_delta"] = delta(calls[first],base[first])
    return result,clouds


def null(x,y):
    return fit(x[0],y[0][PERMS[len(x[0])]])


def stats(values):
    return dict(pc3=values[0], p_num=int((values>=values[0]-1e-12).sum()))


def cross(key,models,clouds):
    a,b = key
    left,right = clouds[a],clouds[b]
    out = {}
    for label in ("W_embed","W_unembed","echo"):
        x,y = left[label],right[label]
        out[label] = dict(**stats(null(x,y)),full=fit(x[1],y[1]))
    old = REFDATA["panels"]["InputD1"]["pairs"][key]
    if abs(REFDATA["panels"]["BareD1"]["pairs"][key]["depth"]["value"][0]-out["W_embed"]["pc3"])>1e-10:
        raise ValueError((key,"W10 lookup"))
    _,_,_,cells = w8.alignment(models[a],models[b])
    for label in ACTIVE+["Input"]:
        x,y = left[label],right[label]
        tags = ["y0"]+[f"d{i}" for i in range(11)]+["Exit"]
        if label=="Input":
            tags.append("W_embed")
        row = {t:dict(**stats(null(x[t],y[t])),full=fit(x[t][1],y[t][1])) for t in tags}
        if label!="Input":
            row["W_embed"] = dict(pc3=0,full=0,p_num=None)
        for stage in ("h","y"):
            draws = sum(w*null(x[f"{stage}{i}"],y[f"{stage}{j}"]) for i,j,w in cells)
            row["middle_"+stage] = stats(draws)
        if label=="Input" and abs(row["W_embed"]["pc3"]-old["depth"]["value"][0])>1e-10:
            raise ValueError((key,"W10 Input"))
        if label=="Input" and abs(row["middle_h"]["pc3"]-old["middle"]["value"][2])>1e-10:
            raise ValueError((key,"W10 middle"))
        out[label] = row
    return out


def main():
    if any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(SCRIPT.read_text()))):
        raise ValueError("AST assert")
    if set(PAIRS)!={(a,b) for a in range(10) for b in range(10) if 1<=a+b<=9}:
        raise ValueError("addition coverage")
    models,clouds = {},{}
    for name in w8.PATHS:
        models[name],clouds[name] = run(name)
        w8.status(name+" complete")
    pairs = {k:cross(k,models,clouds) for k in w8.CROSS}
    schema = dict(
        prompt_order="Zero-based panel indices into prompts, targets, ids, native arrays. Edit arrays first 43.",
        scoring="Immediate bare digit. rank = 1 + count strictly greater. Logs natural. KL native to edit.",
        geometry="Centered unit Frobenius PC3 and full Procrustes 2*nuclear-1. Zero sentinel at constant lookup only.",
        null="PC3 upper p_num/501 including identity, tolerance 1e-12. Shared PCG64(seed+n) permutations.",
        depth="y=post-attention, h=post-MLP. dj interpolates h at j*(L-1)/10. Middle common quantile as W10.",
        edits="At leaf only. matched_orth uses paired off radii, own attention. Missing earlier middle calls native.",
        gain="calls by panel row. Input5 digit 5. clipped = mean min(0,g).",
        partition="categorical_ab additive one-hot, linear_ab numeric, joint adds sum indicators. value_over_ab uses categorical.",
        echo="Concatenated bare static rows for a,b. No transformer.")
    obj = dict(script_sha256=sha(SCRIPT),w10_script_sha256=sha(SOURCE),w10_results_sha256=sha(REF),
               seed=SEED,permutations=PERMS,schema=schema,models=models,cross=pairs,
               prompts=PROMPTS,targets=TARGET,panels=PANELS,
               versions=dict(python=sys.version,numpy=np.__version__,torch=torch.__version__,
                             scipy=sys.modules["scipy"].__version__,tokenizers=w8.tokenizers.__version__,
                             safetensors=w8.safetensors.__version__))
    data = (json.dumps(obj,default=w10.w9.json_value,allow_nan=False,sort_keys=True,
                       separators=(",",":"))+"\n").encode()
    out = ROOT/"w11a_results.json"
    out.write_bytes(data)
    w8.status(f"{len(data)} bytes {sha(out)}")


if __name__=="__main__":
    main()
