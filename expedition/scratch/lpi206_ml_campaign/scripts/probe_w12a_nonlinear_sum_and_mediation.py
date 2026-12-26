"""W12-A · Live formatted boundary. Offline CPU FP32 forwards, FP64 statistics."""
import ast
import hashlib
import importlib.util
import json
from pathlib import Path

SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parents[1]
PINS = {
    "w11a_results.json": "72bb128c0e3cbe85c93dfe2073ea2d46ea422e8aaee500fa3625f300890efe70",
    "w11a_space_control.json": "c372396ce3d0c6c4c104a1ad57a8d91ed073e1ecbb4e6ad665005dae495ea64a",
    "scripts/probe_w11a_compositional_birth.py": "51ea5db88fcbc5dee4e7ce0814ab1683a3fe9b8285330dbd439106d665adc707",
    "scripts/probe_w11a_space_control.py": "26b95aecf2c3649129a59f547c2c05fcca5099189c6b6322dde9e6cb8fc008cb",
}
for path, digest in PINS.items():
    if hashlib.sha256((ROOT/path).read_bytes()).hexdigest() != digest:
        raise ValueError(path)
spec = importlib.util.spec_from_file_location("w11", SCRIPT.with_name("probe_w11a_compositional_birth.py"))
w = importlib.util.module_from_spec(spec)
spec.loader.exec_module(w)
w8, check = w.w8, w.w8.check
np, torch, F = w.np, w.torch, w.F
K, A, B = w.K, w.A, w.B
SEED = 2101201
rng = np.random.default_rng(SEED)
PERM = np.stack([rng.permutation(7) for _ in range(500)])
D = np.c_[w.groups(A), w.groups(B)]
U = w.BASES["categorical_ab"]
R = np.eye(36)-U@U.T-1/36
TEST = [np.flatnonzero((np.minimum(A,B)==a)&(np.maximum(A,B)==b)) for a,b in w.ADD if a<=b]
check(len(TEST)==20 and np.array_equal(np.sort(np.concatenate(TEST)),np.arange(36)), "folds")
FOLDS = []
for test in TEST:
    train = np.setdiff1d(np.arange(36),test)
    # Center both design and response on train. An unseen level gets zero centered coefficient.
    fit = (D-D[train].mean(0))@np.linalg.pinv(w.center(D[train]), rcond=1e-12)
    FOLDS.append((train,test,fit))
PANELS = dict(ADD=slice(0,36), SUB=slice(36,43), After=slice(43,50), Before=slice(50,57))
Y = np.r_[K, np.tile(np.arange(2,9),3)]
PROMPTS = w.PROMPTS[:43]+w.PROMPTS[61:68]+w.PROMPTS[69:76]
# Disjoint anchors define fixed mixed differences for either operator.
ANCHORS = []
CONTRAST = []
for op, pairs in [("+",w.ADD),("-",[(k+1,1) for k in range(2,9)])]:
    for a,b in pairs:
        indices = []
        for u,v in [(a,0),(0,b),(0,0)]:
            s = f"{u} {op} {v} ="
            if s not in ANCHORS:
                ANCHORS.append(s)
            indices.append(57+ANCHORS.index(s))
        CONTRAST.append(indices)
SRC,TGT = np.where(~np.eye(7,dtype=bool))
WRONG = (TGT+1+(TGT+1==SRC))%7
WRONG = np.where(WRONG==SRC,(WRONG+1)%7,WRONG)
WI = np.array([np.flatnonzero((SRC==s)&(TGT==t))[0] for s,t in zip(SRC,WRONG)])
check(len(set(WI))==42 and np.all(WRONG!=TGT), "wrong donor derangement")


def cosine(x,y):
    x,y = w.center(x),w.center(y)
    den = np.linalg.norm(x)*np.linalg.norm(y)
    return (x*y).sum()/den if den else None


def geometry(x):
    a,s = x[:36],x[36:43]
    c = w.center(a)
    total = (c*c).sum()
    add,joint = [((v.T@c)**2).sum()/total if total else 0. for v in (U,w.BASES["joint"])]
    r = R@a
    out = dict(add=add,joint=joint,unique=joint-add,cos=cosine(w.centroids(a)[:7],s),
               nl_vs_raw=cosine(w.centroids(r)[:7],s))
    if len(x)>57:
        i,j,k = np.array(CONTRAST).T
        mix = x[:43]-x[i]-x[j]+x[k]
        out.update(nl_cos=cosine(w.centroids(r)[:7],mix[36:]),
                   mixed_cos=cosine(w.centroids(mix[:36])[:7],mix[36:]),
                   relational_cos=cosine(x[43:50],x[50:57]))
    return out


def predict(train,labels,test,classes):
    # Anchor and prototype directions depend only on the specified training rows.
    mu = train.mean(0)
    scores = np.full((len(test),len(classes)),-np.inf)
    for i,k in enumerate(classes):
        if np.any(labels==k):
            v = train[labels==k].mean(0)-mu
            scores[:,i] = (test-mu)@v/max(np.linalg.norm(v),1.e-30)
    return scores


def metrics(scores,truth,classes,perm=False):
    pred = classes[scores.argmax(1)]
    idx = np.searchsorted(classes,truth)
    rank = 1+np.sum(scores>scores[np.arange(len(truth)),idx,None],axis=1)
    present = np.isfinite(scores[np.arange(len(truth)),idx])
    hits = (pred==truth)
    out = dict(correct=hits.sum(),accuracy=hits.mean(),pred=pred,rank=rank,mean_rank=rank.mean(),
               pearson=w.corr(pred,truth),supported=present.sum(),supported_acc=hits[present].mean())
    if perm:
        # Permute the seven class identities as blocks, keeping both pair orders together.
        null = (PERM[:,pred-2]==truth-2).sum(1)
        out.update(p=(1+(null>=hits.sum()).sum())/501,null_counts=np.bincount(null,minlength=len(pred)+1))
        return out,null
    return out


def decode(x):
    a,s = x[:36],x[36:43]
    scores = {key:np.empty((36,8)) for key in ("full","nl")}
    for tr,te,fit in FOLDS:
        z = a-a[tr].mean(0)
        r = z-fit@z[tr]
        for key,t in [("full",a),("nl",r)]:
            scores[key][te] = predict(t[tr],K[tr],t[te],np.arange(2,10))
    cv = {key:metrics(v,K,np.arange(2,10)) for key,v in scores.items()}
    i,j,k = np.array(CONTRAST).T
    mix = x[:43]-x[i]-x[j]+x[k]
    r = R@a
    cross,null = {},{}
    labels = np.arange(2,9)
    for key,add,sub in [("full",a,s),("nl_raw",r,s),("nl",r,mix[36:]),("mixed",mix[:36],mix[36:])]:
        for direction,tr,y,te,z in [("AS",add,K,sub,labels),("SA",sub,labels,add[:28],K[:28])]:
            name = direction+"_"+key
            cross[name],null[name] = metrics(predict(tr,y,te,labels),z,labels,True)
    return dict(cv=cv,cross=cross),null


def pins(name,ref,space):
    path = w8.PATHS[name]
    check(str(path)==ref["path"], name)
    files = {}
    for field,file in [("weight","model.safetensors"),("tokenizer","tokenizer.json"),
                       ("tokenizer_config","tokenizer_config.json"),("config","config.json")]:
        files[field] = w.sha(path/file)
        check(files[field]==ref[field+"_sha256"],(name,field))
    tok,tokens = w.audit(path,w.REFDATA["models"][name])
    check(tokens==ref["tokens"],"token drift")
    digits,gap = space["answer"],space["gap"]
    check(len(set(digits))==10 and len(gap)==int(name!="H"),"boundary")
    rows = []
    for i,s in enumerate(PROMPTS+ANCHORS):
        row = tok.encode(s,add_special_tokens=False).ids+gap
        for d in range(10):
            check(tok.encode(s+" "+str(d),add_special_tokens=False).ids==row+[digits[d]],s)
        if i<57:
            check(digits[Y[i]] not in row,"copy")
        rows.append(row)
    check(rows[:43]==space["ids"],"W11 space replay")
    return dict(hashes=files,ids=rows,answer=digits,gap=gap,
                pieces=[[tok.id_to_token(j) for j in row] for row in rows],
                answers=[tok.id_to_token(j) for j in digits])


class Decoder:
    """W11-A block with explicit causal routes and optional cached SUB prefixes."""
    def __init__(self,name,get,audit):
        self.name,self.get,self.digits = name,get,audit["answer"]
        cfg = self.cfg = w.REFDATA["models"][name]["config"]
        self.hone = name=="H"
        self.table = w8.hone_table(w8.PATHS[name]) if self.hone else None
        self.L,self.width,self.heads,self.kv = [cfg[k] for k in
            ("num_hidden_layers","hidden_size","num_attention_heads","num_key_value_heads")]
        self.dim = self.width//self.heads
        self.freq = 1/(cfg["rope_theta"]**(torch.arange(0,self.dim,2).float()/self.dim))
        self.head = get("tok_emb.weight" if self.hone else "model.embed_tokens.weight").float()
        self.last = get("out_norm.weight" if self.hone else "model.norm.weight").float()
        self.cache = {}

    def norm(self,t,weight):
        return t*torch.rsqrt(t.square().mean(-1,keepdim=True)+self.cfg.get("rms_norm_eps",1e-6))*weight

    def exit(self,x):
        if self.hone:
            x = w.w10.hone_exit(x,self.get,self.cfg)
        return self.norm(x,self.last)

    def linear(self,t,part,short):
        if self.hone:
            key = self.prefix+short
            code = self.get(key+".codes_u8")
            weight = self.table[code.long()].flatten(1)*self.get(key+".row_scale").float()[:,None]
            return F.linear(t,weight)
        key = self.prefix+("self_attn." if len(part)==1 else "mlp.")+part+"_proj."
        bias = self.get(key+"bias").float() if self.name!="S" and part in ("q","k","v") else None
        return F.linear(t,self.get(key+"weight").float(),bias)

    def layer(self,i):
        self.prefix = f"blocks.{i%6}." if self.hone else f"model.layers.{i}."

    def attention(self,i,x,pos,route=None,sub=None):
        if self.hone and i%6==0:
            x = x+self.get("step_mod")[i//6,0,0].float()
        angle = torch.outer(pos.float(),self.freq)[:,None]
        c,s = angle.cos(),angle.sin()

        def rotate(t):
            t = t.reshape(len(x),-1,self.dim)
            u,v = (t[...,::2],t[...,1::2]) if self.hone else t.chunk(2,-1)
            l,r = u*c-v*s,u*s+v*c
            return torch.stack((l,r),-1).flatten(-2) if self.hone else torch.cat((l,r),-1)

        z = self.norm(x,self.get(self.prefix+("norm1.weight" if self.hone else "input_layernorm.weight")).float())
        q = rotate(self.linear(z,"q","wq")).view(len(x),self.kv,self.heads//self.kv,self.dim)
        k = rotate(self.linear(z,"k","wk"))
        if self.hone:
            kb = self.get(self.prefix+"k_bias").float()[0,:,0]
            k = k+rotate((kb-kb.mean(-1,keepdim=True)).expand(len(x),-1,-1))
        v = self.linear(z,"v","wv").view(len(x),self.kv,self.dim)
        if route is None:
            k,v = [torch.cat((prior[sub],t[:,None]),1) for prior,t in zip(self.cache[i],(k,v))]
        else:
            check(pos[sub].unique().numel()==1,"SUB lengths")
            ix = route[sub,:int(pos[sub[0]])]
            self.cache[i] = k[ix],v[ix]
            k,v = k[route],v[route]
        score = (q@k.permute(0,2,3,1))*self.dim**-.5
        mask = torch.arange(k.shape[1])[None,:]>pos[:,None]
        attn = score.masked_fill(mask[:,None,None,:],-torch.inf).softmax(-1)
        return x,self.linear((attn@v.transpose(1,2)).reshape_as(x),"o","wo")

    def mlp(self,y):
        z = self.norm(y,self.get(self.prefix+("norm2.weight" if self.hone else
                                               "post_attention_layernorm.weight")).float())
        u = F.silu(self.linear(z,"gate","w_gate"))*self.linear(z,"up","w_up")
        return self.linear(u,"down","w_down")

    def scores(self,x,logp=False):
        # Bound peak memory even for the 152k vocabulary.
        top,logs = [],[]
        for batch in x.split(96 if logp else 256):
            z = F.linear(batch,self.head)
            top.append(z.argmax(1))
            digit = z[:,self.digits].double()
            logs.append(digit-torch.logsumexp(z.double(),1,keepdim=True) if logp else digit)
        return torch.cat(top).numpy(),torch.cat(logs).numpy()


def behavior(net,x,base=None):
    top,lp = net.scores(x,True)
    conditional = w.logsoftmax(torch.from_numpy(lp)).numpy()
    truth = Y[:len(x)]
    pick = np.arange(len(x)),truth
    result = dict(top=top,logp=lp[pick],logp10=conditional[pick],digit_logp=lp,
                  geometry=geometry(x.double().numpy()),panels={})
    for key,ix in PANELS.items():
        if ix.stop>len(x):
            continue
        row = dict(correct=(top[ix]==np.array(net.digits)[truth[ix]]).sum(),
                   digit_correct=(lp[ix].argmax(1)==truth[ix]).sum(),
                   vocab=result["logp"][ix].mean(),ten=result["logp10"][ix].mean())
        if base:
            row["delta"] = {k:v-base["panels"][key][k] for k,v in row.items()}
        result["panels"][key] = row
    if base:
        result["delta"] = {k:result["geometry"][k]-base["geometry"][k] for k in ("unique","cos")}
    return result


def surgery(net,rows):
    ids,end,path,pos = w.prefixes(rows)
    last = end[:43]
    eq = path[last,pos[last]-int(not net.hone)]
    all_ix = torch.unique(torch.cat([path[t,:pos[t]+1] for t in last]))
    early = all_ix[~torch.isin(all_ix,torch.cat((eq,last)))]
    scopes = dict(final_pos_only=last,all_positions=all_ix,prefix_only=early)
    if not net.hone:
        scopes["equals_pos_only"] = eq
    # Share only upstream, unmodified prefixes. Every affected descendant gets its own row.
    route = [path]
    origin = [torch.arange(len(ids))]
    plans = {}
    for key,where in scopes.items():
        nodes = last if key=="final_pos_only" else torch.cat((eq,last)) if key=="equals_pos_only" else all_ix
        edits,outputs = [],[]
        for _ in range(2):
            mapping = torch.arange(len(ids))
            start = sum(map(len,origin))
            mapping[nodes] = torch.arange(start,start+len(nodes))
            origin.append(nodes)
            route.append(mapping[path[nodes]])
            edits.append(mapping[where])
            outputs.append(mapping[last])
        plans[key] = (edits,outputs,[])
    origin,route = torch.cat(origin),torch.cat(route)
    pos = pos[origin]
    check(torch.equal(route[torch.arange(len(pos)),pos],torch.arange(len(pos))),"self path")
    x = net.head[ids[origin]]
    if net.hone:
        x = net.norm(x,net.get("in_norm.weight").float())
    states = {"live":{}}
    if not net.hone:
        states["equals"] = {}
    gen = torch.Generator().manual_seed(SEED+ord(net.name))
    left = torch.cat([e[0] for e,_,_ in plans.values()])
    for i in range(net.L):
        net.layer(i)
        x,a = net.attention(i,x,pos,route,last[36:])
        y = x+a
        m,b = net.mlp(torch.cat((y,x[left]))).split((len(x),len(left)))
        h = y+m
        for tag,t in [(f"y{i}",y),(f"h{i}",h)]:
            states["live"][tag] = t[end]
            if not net.hone:
                states["equals"][tag] = t[path[end,pos[end]-1]]
        g = w.opposition(m[left],b,a[left])
        # Same random direction per native prefix across schedules, reprojected locally.
        noise = torch.randn(len(ids),net.width,generator=gen)
        for (edits,_,checks),gain in zip(plans.values(),g.split([len(e[0]) for e,_,_ in plans.values()])):
            l,r = edits
            dq,du,audit = w.edits(a[l],gain,a[r],noise[origin[l]])
            checks.append(dict(**audit,active=int((gain<0).sum()),count=len(l)))
            h[l] -= dq
            h[r] -= du
        x = h
    for cloud in states.values():
        cloud["Exit"] = net.exit(cloud[f"h{net.L-1}"])
    native = behavior(net,states["live"]["Exit"][:57])
    results = {}
    for key,(_,outputs,checks) in plans.items():
        results[key] = dict(checks=checks)
        for edit,ix in zip(("cancel_off","matched_orth"),outputs):
            results[key][edit] = behavior(net,net.exit(x[ix]),native)
    return states,native,results


def trajectory(net,states,digits,live):
    tags = list(states)
    n = 57 if live else 43
    lens = torch.cat([net.norm(t[:n],net.last) if tag!="Exit" else t[:n] for tag,t in states.items()])
    top,z = net.scores(lens)
    out = {}
    previous = 0.
    nulls = {}
    for tag,win,d in zip(tags,np.split(top,len(tags)),np.split(z,len(tags))):
        x = states[tag].double().numpy()
        row = geometry(x)
        row["delta"] = row["unique"]-previous
        previous = row["unique"]
        row["lens"] = {key:dict(vocab=(win[ix]==np.array(digits)[Y[ix]]).sum(),
                                ten=(d[ix].argmax(1)==Y[ix]).sum())
                       for key,ix in PANELS.items() if ix.stop<=n}
        extra,null = decode(x)
        row.update(extra)
        out[tag] = row
        for key,v in null.items():
            nulls[key] = np.maximum(nulls.get(key,0),v)
    for row in out.values():
        for key,v in row["cross"].items():
            v["p_max_depth"] = (1+(nulls[key]>=v["correct"]).sum())/501
    summary = {}
    for part in ("y","h","both"):
        seq = [t for t in tags[:-1] if part=="both" or t.startswith(part)]
        summary[part] = dict(birth=max(seq,key=lambda t:out[t]["delta"]),
                             peak=max(seq,key=lambda t:out[t]["unique"]),
                             total_delta=sum(out[t]["delta"] for t in seq))
    summary["first5"] = {key:next((t for t in tags if out[t]["cross"][key]["correct"]>=5),None)
                         for key in nulls if key.startswith("AS")}
    return dict(steps=out,summary=summary)


def effect(net,top,lp,base):
    ref = base["digit_logp"][36:43][SRC]
    delta = lp-ref
    i = np.arange(42)
    shift = delta[i,TGT+2]
    source = delta[i,SRC+2]
    spec = shift-(delta[:,2:9].sum(1)-shift-source)/5
    answer = np.array(net.digits)
    hit = top==answer[TGT+2]
    was = base["top"][36:43][SRC]
    ok = was==answer[SRC+2]
    return dict(top=top,hits=hit.sum(),rate=hit.mean(),new_hits=(hit&(was!=top)).sum(),
                from_correct=(hit&ok).sum(),eligible=ok.sum(),digit_hits=(lp.argmax(1)==TGT+2).sum(),
                target=shift.mean(),margin=(shift-source).mean(),specificity=spec.mean(),
                delta_logp=delta)


def patches(net,cloud,summary,base):
    tags = {f"h{round(f*net.L)}" for f in (.25,.55,.80)}
    for part in ("both","h"):
        tags.update(summary[part][key] for key in ("birth","peak"))
    tags.add("h"+summary["both"]["birth"][1:])
    gen = torch.Generator().manual_seed(SEED+1000+ord(net.name))
    # Begin with seven unchanged SUB rows as a numerical replay control.
    first = min(int(t[1:]) for t in tags)
    x = cloud[f"h{first-1}"][36:43] if first else net.head[torch.tensor([net.boundary]*7)]
    if first==0 and net.hone:
        x = net.norm(x,net.get("in_norm.weight").float())
    owner = torch.arange(7)
    records = {}
    for i in range(first,net.L):
        net.layer(i)
        pos = torch.full_like(owner,net.cache[i][0].shape[1])
        x,a = net.attention(i,x,pos,sub=owner)
        x = x+a
        for kind in ("y","h"):
            if kind=="h":
                x = x+net.mlp(x)
            tag = kind+str(i)
            if tag not in tags:
                continue
            t = cloud[tag]
            add = t[:36].double().numpy()
            for label,z in [("full",w.center(add)),("nl",R@add)]:
                v = w.centroids(z)[:7]
                delta = torch.from_numpy(v[TGT]-v[SRC]).float()
                noise = torch.randn(delta.shape,generator=gen)
                # Project off the whole donor contrast span, including the intended change.
                basis = torch.linalg.svd(
                    torch.from_numpy(w.center(v)),full_matrices=False).Vh[:6].float()
                orth = F.normalize(noise-(noise@basis.T)@basis,dim=1)*delta.norm(dim=1,keepdim=True)
                err = (orth.norm(dim=1)/delta.norm(dim=1)-1).abs().max().item()
                dot = (F.normalize(orth,dim=1)@F.normalize(delta,dim=1).T).abs().max().item()
                check(max(err,dot)<2e-6,(tag,err,dot))
                records[tag,label] = dict(norm=delta.norm(dim=1).numpy(),abs_cos=dot,relative_norm_error=err)
                src = t[36:43][SRC]
                x = torch.cat((x,src+delta,src+orth))
                owner = torch.cat((owner,torch.from_numpy(SRC).repeat(2)))
    top,lp = net.scores(net.exit(x),True)
    check(np.array_equal(top[:7],base["top"][36:43]),"no patch greedy")
    replay = np.max(np.abs(lp[:7]-base["digit_logp"][36:43]))
    check(replay<.003,("no patch logp",replay))
    results = {}
    for j,((tag,label),row) in enumerate(records.items()):
        ix = 7+j*84+np.arange(42)
        for key,idx in [("donor",ix),("matched_orth",ix+42),("wrong",ix[WI])]:
            row[key] = effect(net,top[idx],lp[idx],base)
        results.setdefault(tag,{})[label] = row
    return dict(replay_max_logp_error=replay,steps=results)


@torch.inference_mode()
def model(name,ref,space):
    w8.status(name+" pins")
    audit = pins(name,ref,space)
    with w8.safetensors.safe_open(w8.PATHS[name]/"model.safetensors",framework="pt",device="cpu") as f:
        net = Decoder(name,f.get_tensor,audit)
        net.boundary = audit["ids"][0][-1]
        states,native,edits = surgery(net,audit["ids"])
        prior = space["trajectory"]["Exit"]["geometry"]
        err = max(abs(native["geometry"][k]-prior[j]) for k,j in
                  [("unique","unique_value"),("cos","transfer_cos")])
        lp_err = np.max(np.abs(native["logp"][:43]-space["behavior"]["full_logp"]))
        check(err<.0002 and lp_err<.005 and
              np.array_equal(native["top"][:43],space["behavior"]["top_id"]),(name,err,lp_err))
        w8.status(f"{name} trajectory, replay {err:.2g} {lp_err:.2g}")
        analysis = {key:trajectory(net,cloud,audit["answer"] if key=="live" else ref["tokens"]["digits"],
                                   key=="live") for key,cloud in states.items()}
        summary = analysis["live"]["summary"]
        w8.status(f"{name} patches {summary}")
        patch = patches(net,states["live"],summary,native)
        return dict(L=net.L,audit=audit,replay=dict(max_geometry_error=err,max_logp_error=lp_err),
                    native=native,trajectory=analysis,patches=patch,surgery=edits)


def main():
    check(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(SCRIPT.read_text()))),"AST")
    ref,space = [json.loads((ROOT/file).read_text()) for file in list(PINS)[:2]]
    check(space["primary_sha256"]==PINS["w11a_results.json"] and
          ref["script_sha256"]==PINS[list(PINS)[2]] and space["script_sha256"]==PINS[list(PINS)[3]],"chain")
    out = dict(script_sha256=w.sha(SCRIPT),references=PINS,seed=SEED,permutations=PERM+2,
               prompts=PROMPTS+ANCHORS,contrast_indices=CONTRAST,targets=Y,held_out=TEST,
               src=SRC+2,tgt=TGT+2,wrong=WRONG+2,design_ranks=[U.shape[1],w.BASES["joint"].shape[1]],
               models={})
    for name in w8.PATHS:
        out["models"][name] = model(name,ref["models"][name],space["models"][name])
    (ROOT/"w12a_results.json").write_text(json.dumps(out,default=w.w10.w9.json_value,
        sort_keys=True,separators=(",",":"),allow_nan=False)+"\n")
    w8.status("W12-A complete")


if __name__=="__main__":
    main()
