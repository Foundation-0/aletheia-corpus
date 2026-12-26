"""W4-A. Run with host_resource_guard. Imports frozen local W2-C and W3-B methods."""
import os
import sys
import json
import hashlib
import importlib.util
from pathlib import Path

if os.getenv("ALETHEIA_RESOURCE_GUARD_ACTIVE") != "1":
    raise RuntimeError("Run inside host_resource_guard")
os.environ.update(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", TRANSFORMERS_OFFLINE="1",
                  TOKENIZERS_PARALLELISM="false", OPENBLAS_NUM_THREADS="1")
ROOT = Path(__file__).resolve().parents[1]


def local(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


b = local("probe_w3b_causal_cathedral_surgery")
w = local("probe_w2c_universal_cathedral")
import numpy as np
import torch
from torch.nn.functional import normalize
from transformers import __version__ as tf_version

check, norm, dot = b.check, b.norm, b.dot
modes = ("trained", "fresh", "perm")


def avg(rows):
    return {k: float(np.mean([r[k] for r in rows])) for k in rows[0]}


def ov(o, v, heads, x, z, detailed):
    """One M=O_h V_group per query head. Work in span(O,V*) for sym(M)."""
    d = x.size(1)
    h = o.size(1)//heads
    O = o.T.reshape(heads, h, d).transpose(1, 2).double()
    V = v.reshape(-1, h, d).repeat_interleave(heads//(len(v)//h), 0).double()
    vo = V @ O
    f2 = ((V @ V.mT)*(O.mT @ O)).sum((1, 2))
    tr2 = (vo*vo.mT).sum((1, 2))
    skew = (1-tr2/f2)/2
    if not detailed:
        return dict(skew=float(skew.mean()))
    diag = (O*V.mT).sum(2)
    tr = diag.sum(1)
    eig = np.linalg.eigvals(vo.numpy())
    re = abs(eig.real).max(1)
    im = abs(eig.imag).max(1)
    R = torch.linalg.qr(torch.cat([O, V.mT], 2), mode="r").R
    M = R[:, :, :h] @ R[:, :, h:].mT
    s = torch.from_numpy(np.linalg.eigvalsh(((M+M.mT)/2).numpy()))
    top = s.abs().amax(1).square()
    check(torch.allclose(s.square().sum(1), f2*(1-skew)), "symmetric energy")
    check(np.allclose(eig.sum(1).real, tr.numpy()), "trace")
    def cos(a):
        return (normalize(a, dim=-1)*normalize((a @ V.mT) @ O.mT, dim=-1)).sum(-1)
    live = cos(x)
    iso = cos(z)
    fields = dict(skew=skew, trace=tr, trace_abs=tr.abs(), positive_trace=tr>0,
                  max_real_abs=re, max_imag_abs=im, real_over_imag=re/np.maximum(im,1e-15),
                  diag_pos=diag.clamp_min(0).square().sum(1)/f2,
                  diag_neg=diag.clamp_max(0).square().sum(1)/f2,
                  scalar=tr.square()/(d*f2), top1_sym_share=top/(f2*(1-skew)),
                  skew_after_best_sym1=(skew*f2)/(f2-top),
                  live_cos=live.mean(1), live_abs=live.abs().mean(1),
                  iso_cos=iso.mean(1), iso_abs=iso.abs().mean(1))
    return [{k: float(a[i]) for k,a in fields.items()} for i in range(heads)]


def control(block, hone, x, y, angles, mask, heads, seed):
    """Within-call counterfactuals. Restore native weight references before suffix replay."""
    if hone:
        mats = [block.wq, block.wk, block.wv, block.wo, block.w_gate, block.w_up, block.w_down]
        norms = [block.norm1, block.norm2]
    else:
        a, m = block.self_attn, block.mlp
        mats = [a.q_proj, a.k_proj, a.v_proj, a.o_proj, m.gate_proj, m.up_proj, m.down_proj]
        norms = [block.input_layernorm, block.post_attention_layernorm]
    weights = [m.dequant_weight(x.dtype) if hone else m.weight for m in mats]
    def run(ws, fresh):
        saved, hooks, outputs = [], [], []
        def replace(obj, key, value):
            saved.append((obj,key,getattr(obj,key)))
            setattr(obj,key,value)
        def capture(mod, args, out):
            outputs.append(out)
        try:
            for mod, weight in zip(mats, ws):
                if hone:
                    replace(mod, "dequant_weight", lambda dtype, t=weight: t.to(dtype))
                else:
                    replace(mod, "weight", torch.nn.Parameter(weight, requires_grad=False))
                    if fresh and mod.bias is not None:
                        replace(mod, "bias", torch.nn.Parameter(torch.zeros_like(mod.bias)))
            if fresh:
                for n in norms:
                    replace(n, "weight", torch.nn.Parameter(torch.ones_like(n.weight)))
                if hone:
                    replace(block, "k_bias", torch.nn.Parameter(torch.zeros_like(block.k_bias)))
            for m in (mats[3], mats[-1]):
                hooks.append(m.register_forward_hook(capture))
            out = (block(x,*angles) if hone else
                   block(x,position_embeddings=angles,attention_mask=mask))
            return out, outputs
        finally:
            for hook in hooks:
                hook.remove()
            for obj,key,val in reversed(saved):
                setattr(obj,key,val)
    def init(t):
        if not hone:
            return torch.randn_like(t)*0.02
        # Fresh uniform packed codes, scaled to target coordinate RMS .02.
        cls = type(mats[0])
        temp = cls(t.size(1), t.size(0))
        temp.codes_u8.random_(0,256)
        temp.row_scale.fill_(0.02*2/((1.356056**2+2.430043**2)/2)**0.5)
        return temp.dequant_weight(torch.float32)
    def perm(t):
        return t.index_select(0,torch.randperm(len(t))).index_select(1,torch.randperm(t.size(1)))
    xx = x.flatten(0,1).double()
    u = normalize(xx)
    z = torch.randn(128,xx.size(1),dtype=torch.float64)
    result = {}
    for mode in modes:
        # Same physical block on both Hone passes gets identical randomized parameters.
        torch.random.default_generator.manual_seed(seed + 1000*modes.index(mode))
        if mode == "trained":
            ws = weights
        elif mode == "fresh":
            ws = [init(t) for t in weights]
        else:
            ws = weights[:2]+[perm(t) for t in weights[2:]]
        out, (da,dm) = run(ws, mode=="fresh")
        check(torch.equal(out,(x+da)+dm), "subblock reconstruction")
        if mode == "trained":
            result["max_replay_error"] = float((out-y).abs().max())
            check(torch.allclose(out,y,atol=1e-5,rtol=1e-5), "native block")
        A,M = [t.flatten(0,1).double() for t in (da,dm)]
        rad = torch.cat([dot(u,A),dot(u,M)],1)
        stats = dict(cos=float(dot(normalize(A),normalize(M)).mean()),
                     radial_corr=float(torch.corrcoef(rad.T)[0,1]),
                     cos_centered=float(dot(normalize(A-A.mean(0)),normalize(M-M.mean(0))).mean()),
                     radial_cross=float(2*rad.prod(1).sum()/rad.square().sum()))
        for label,sub in [("no_first",slice(1,None)),("last",slice(-1,None))]:
            ar,mr = rad.reshape(len(x),-1,2)[:,sub].reshape(-1,2).T
            stats["radial_corr_"+label] = float(torch.corrcoef(torch.stack((ar,mr)))[0,1])
            cos = dot(normalize(A),normalize(M)).reshape(len(x),-1)
            stats["cos_"+label] = float(cos[:,sub].mean())
        spectral = ov(ws[3],ws[2],heads,xx,z,mode=="trained")
        if mode=="trained":
            result["heads"] = spectral
            spectral = avg(spectral)
        result[mode] = dict(**stats,**spectral)
    return result


def profile(x,y):
    a,c = x.double(),y.double()
    r = norm(a)
    u = a/r
    d = c-a
    p = d-dot(d,u)*u
    t = norm(p)/r
    infl = norm(a+p)/r
    s = c*r/norm(c)
    err = float((infl-t.square().add(1).sqrt()).abs().max())
    gap = norm(a+p-s)/r
    check(err<1e-9 and (gap+1e-10>=infl-1).all(), "Pythagoras")
    fields = dict(radius=r, out_norm=norm(c), step=norm(d)/r, transverse=t,
                  inflation=infl, edit_gap=gap, growth=norm(c)/r, c_over_r=dot(d,u)/r)
    return dict(max_error=err, ratio_means=float(norm(d).mean()/r.mean()),
                all={k:float(v.mean()) for k,v in fields.items()},
                last={k:float(v[:,-1].mean()) for k,v in fields.items()},
                rows={k:v.squeeze(-1).tolist() for k,v in fields.items()})


def basis(d,k):
    eig,l = np.linalg.eigh((d @ d.T).numpy())
    V = (torch.from_numpy(l[:,-k:].copy()).T @ d).flip(0)
    V = normalize(V)
    check((V@V.T-torch.eye(k)).abs().max()<1e-6,"basis rank")
    return V


def edits(x,y,last):
    d = (y.double()-x.double()).flatten(0,1)
    mu = d.mean(0,keepdim=True)
    dev = d-mu
    ranks = [1,4,8,16,32,64]+([96,128,192] if last else [])
    v,wc = [basis(t,max(ranks)) for t in (d,dev)]
    a = x[:,-1:].double()
    diff = y[:,-1:].double()-a
    end_mu = diff.mean(0,keepdim=True)
    def project(t,W):
        return (t @ W.T) @ W
    out = dict(zero=a, mean=a+mu, endpoint_mean=a+end_mu, mean_axis=a+project(diff,normalize(mu)),
               centered_all=a+diff-mu)
    for k in ranks:
        r = project(diff-mu,wc[:k])
        out[f"center{k}"] = a+r
        out[f"affine{k}"] = a+mu+r
        out[f"raw{k}"] = a+project(diff,v[:k])
    # Fit without any scored endpoint.
    train = d.view(len(x),-1,d.size(1))[:,:-1].flatten(0,1)
    mt = train.mean(0)
    for k in [1,64]:
        out[f"prefix{k}"] = a+project(diff,basis(train,k))
    out["prefix_mean"] = a+mt
    # Refute first-token and fitting leakage explanations independently.
    panel = d.reshape(len(x),-1,d.size(1))
    omit = panel[:,1:].flatten(0,1)
    wo = basis(omit,64)
    for k in (1,64):
        out[f"omit_first{k}"] = a+project(diff,wo[:k])
    for label in ["cross1","cross64","cross_mean","cross_center1","cross_affine64"]:
        out[label] = a.clone()
    for fold in (0,1):
        test = torch.arange(len(x))%2==fold
        panel_train = panel[~test].flatten(0,1)
        m = panel_train.mean(0)
        raw = basis(panel_train,64)
        cent = basis(panel_train-m,64)
        for k in (1,64):
            out[f"cross{k}"][test] += project(diff[test],raw[:k])
        out["cross_mean"][test] += m
        out["cross_center1"][test] += project(diff[test]-m,cent[:1])
        out["cross_affine64"][test] += m+project(diff[test]-m,cent)
    if last:
        clean = a+diff
        approx = out["raw64"]
        out["direction_only64"] = approx*(norm(clean)/norm(approx))
        out["radius_only64"] = clean*(norm(approx)/norm(clean))
    return out,dict(no_first_pc1_mean_cos=float((wo[0] @ normalize(omit.mean(0),dim=0)).abs()),
                    first_update_energy=float(panel[:,0].square().sum()/d.square().sum()),
                    pc1_mean_cos=float((v[0] @ normalize(mu).T).abs()),
                    mean_energy=float(len(d)*mu.square().sum()/d.square().sum()),
                    pc1_energy=float((d @ v[0]).square().sum()/d.square().sum()))


def surgery(model,states,step,finish,ref,prior):
    n = len(states)
    h = states[0][0][:,-1:]
    labels = ["replay"]
    kl = {}
    for i,(x,y) in enumerate(states):
        h = step(i,h)
        if i not in (0,1,n//4,n//2,3*n//4,n-1):
            continue
        variants,info = edits(x,y,i==n-1)
        if i==0:
            a,c = x[:,-1:].double(), y[:,-1:].double()
            u = a/norm(a)
            radial_zero = c-dot(c-a,u)*u
            variants.update(R=radial_zero,S=c*norm(a)/norm(c),
                            R_restore=radial_zero*norm(c)/norm(radial_zero),
                            S_half=c*(norm(a)/norm(c)).sqrt())
        kl[i] = dict(fit=info)
        labels.extend((i,key) for key in variants)
        h = torch.cat([h]+[v.float() for v in variants.values()])
    final = finish(h)[:,0]
    for j in range(0,len(labels),8):
        logits = model.lm_head(final[j*b.B:(j+8)*b.B])
        for name,scores in zip(labels[j:],logits.split(b.B)):
            val = b.measure(scores,ref)
            if name=="replay":
                check(val["kl"]<1e-6 and val["flip"]==0,"suffix replay")
                kl[name] = val
            else:
                i,key = name
                kl[i][key] = val
                if key in ("raw1","raw64","R","S"):
                    old = {"R":"rad","S":"sphere"}.get(key,key.replace("raw","keep"))
                    check(abs(val["kl"]-prior[i][old]["kl"])<1e-4,"W3B KL mismatch")
    return kl


def cloud(tok,model,hone,name):
    texts = [item["text"] for item in w.build_battery()]
    X = (w.extract_hone if hone else w.extract_hf)(tok,model,texts)["tok"]
    n,L,d = X.shape
    ids = [tok.encode(t) for t in texts]
    paths = [seq[:i+1] for seq in ids for i in w.sample_positions(len(seq))]
    unique = np.unique([".".join(map(str,p)) for p in paths],return_index=True)[1]
    def distance(p,q):
        common = next((k for k,(x,y) in enumerate(zip(p,q)) if x!=y),min(len(p),len(q)))
        return len(p)+len(q)-2*common
    tree = np.array([[distance(p,q) for p in paths] for q in paths],dtype=float)
    rng = w.rng_for(("w4",name))
    def sample(pool):
        return np.array([rng.choice(pool,4,replace=False) for _ in range(4096)]).T
    full,uniq = sample(n),sample(unique)
    def metrics(D,indices=full):
        a,b1,c,e = indices
        p = np.array([D[a,b1],D[a,c],D[a,e]])
        q = np.array([D[c,e],D[b1,e],D[b1,c]])
        sums = np.sort(p+q,axis=0)
        scale = sums.sum(0)/6
        good = scale>1e-7*np.median(scale)
        delta = (sums[2]-sums[1])[good]/(2*scale[good])
        products = (p*q)[:,good]/scale[good]**2
        excess = 2*products-products.sum(0)
        return dict(delta=float(delta.mean()),maximum=float(delta.max()),signed=float(excess[1].mean()),
                    violation=float((excess.max(0)>1e-6).mean()),valid=int(good.sum()))
    check(metrics(tree)["maximum"]==0,"tree metric")
    ii = np.triu_indices(n,1)
    perm = rng.permutation(n)
    def stats(C,r):
        co = 1-C
        raw = np.sqrt(np.maximum(0,r*r+(r*r).T-2*C*r*r.T))
        chord = np.sqrt(2*co)
        geo = np.arccos(C)
        return dict(raw=metrics(raw),chord=metrics(chord),geo=metrics(geo),cosine=metrics(co),
                    unit_unique=metrics(chord,uniq),raw_unique=metrics(raw,uniq))
    def unit(x):
        return x/np.linalg.norm(x,axis=-1,keepdims=True)
    Y = unit(rng.standard_normal((n,d)))
    old = None
    rows = []
    for i in range(L):
        x = X[:,i]
        r = np.linalg.norm(x,axis=1,keepdims=True)
        U = x/r
        if old is not None:
            alpha = (old*U).sum(1,keepdims=True).clip(-1,1)
            z = rng.standard_normal(Y.shape)
            tangent = unit(z-(Y*z).sum(1,keepdims=True)*Y)
            new = unit(alpha*Y+np.sqrt(1-alpha**2)*tangent)
            check(np.max(abs((new*Y).sum(1,keepdims=True)-alpha))<1e-10,"walk angle")
            Y = new
        old = U
        C = (U@U.T).clip(-1,1)
        chord = np.sqrt(2-2*C)
        rows.append(dict(real=stats(C,r),walk=stats((Y@Y.T).clip(-1,1),r),
                         tree_corr=float(np.corrcoef(tree[ii],chord[ii])[0,1]),
                         perm_corr=float(np.corrcoef(tree[ii],chord[np.ix_(perm,perm)][ii])[0,1])))
    return dict(n=n,unique=len(unique),tree=metrics(tree),layers=rows)


@torch.inference_mode()
def run(name,prior,old,seed):
    hone = name=="hone"
    path = Path(prior["path"])
    if not hone:
        check(path==Path(old[name]["path"]), "revision")
    tok,model = w.load_hf(str(path),hone)
    check(all(t.device.type=="cpu" for t in model.parameters()),"device")
    ids = torch.tensor(prior["tokens"])
    check(torch.equal(ids,torch.tensor([tok.encode(t)[:ids.size(1)] for t in b.PROMPTS])), "tokens")
    states,step,finish,ref = b.trace(model,ids,hone)
    blocks = model.blocks if hone else model.model.layers
    cfg = model.config
    n,t = len(states),ids.size(1)
    check(n==len(prior["layers"]), "depth")
    angles = (model.forward.__globals__["_get_rope"](cfg.max_seq_len,cfg.d_model//cfg.n_heads,
                                                   cfg.rope_theta,ids.device) if hone else
              model.model.rotary_emb(states[0][0],torch.arange(t)[None,:]))
    mask = torch.full((1,1,t,t),torch.finfo(torch.float32).min).triu(1)
    rows = []
    for i,(x,y) in enumerate(states):
        block = blocks[i%len(blocks)]
        results = control(block,hone,x,y,angles,mask,cfg.num_attention_heads,seed+i%len(blocks))
        results["norm"] = profile(x,y)
        check(abs(results["norm"]["ratio_means"]-prior["layers"][i]["geometry"]["relative"])<1e-6,"profile")
        rows.append(results)
    print(name,"controls",flush=True)
    cut = max(2,round(n*.15))
    mid = {k:avg([r[k] for r in rows[cut:-cut]]) for k in modes}
    emb = model.get_input_embeddings()(ids)
    entry = dict(embedding=float(norm(emb).mean()), block_input=float(norm(states[0][0]).mean()))
    if hone:
        entry.update(normalized=float(norm(model.in_norm(emb)).mean()),offset=float(model.step_mod[0].norm()))
        # Remove only input normalization, preserve step offset and native block.
        xx = emb+model.step_mod[0]
        entry["without_in_norm"] = profile(xx,blocks[0](xx,*angles))["all"]
    else:
        xx = normalize(emb,dim=-1)*emb.size(-1)**0.5
        entry["unit_RMS"] = profile(xx,blocks[0](xx,position_embeddings=angles,attention_mask=mask))["all"]
    causal = surgery(model,states,step,finish,ref,prior["layers"])
    print(name,"suffix",flush=True)
    geom = cloud(tok,model,hone,name)
    print(name,"cloud",flush=True)
    return dict(path=str(path),tokens=ids.tolist(),seed=seed,d=emb.size(-1),mid_cut=cut,
                mid=mid,entry=entry,layers=rows,causal=causal,cloud=geom)


def main():
    prior = json.loads((ROOT/"w3b_results.json").read_text())["models"]
    old = json.loads((ROOT/"w3a_results.json").read_text())["models"]
    files = [Path(b.__file__),Path(w.__file__),ROOT/"w3b_results.json",ROOT/"w3a_results.json"]
    result = dict(inputs={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in files},
                  versions=[sys.version.split()[0],torch.__version__,np.__version__,tf_version],
                  models={})
    for i,(name,key) in enumerate(zip(("qwen05","smollm2","hone"),("qwen","smol","hone"))):
        result["models"][name] = run(name,prior[key],old,207+10000*i)
    path = Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/"w4a_results.json"
    path.write_text(json.dumps(result,allow_nan=False,indent=1)+"\n")


if __name__=="__main__":
    main()
