"""W13-A. Offline CPU FP32 causal forwards and FP64 panel statistics."""
import ast
import hashlib
import importlib.util
import json
from pathlib import Path

SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parents[1]
PRIOR = ROOT/"w12a_results.json"
SOURCE = SCRIPT.with_name("probe_w12a_nonlinear_sum_and_mediation.py")
if hashlib.sha256(PRIOR.read_bytes()).hexdigest() != "83bf18dd2a82f82a3f5f33bc0d4bfb8ced2d19b0387894d1c0e552c4b1d134d7":
    raise ValueError("W12-A results")
REF = json.loads(PRIOR.read_text())
if hashlib.sha256(SOURCE.read_bytes()).hexdigest() != REF["script_sha256"]:
    raise ValueError("W12-A source")
spec = importlib.util.spec_from_file_location("w12", SOURCE)
p = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p)
w, w8, check, np, torch, F = p.w, p.w8, p.check, p.np, p.torch, p.F
SEED = 2101301
WORDS = "zero one two three four five six seven eight nine".split()
SUB = [(a,b) for a in range(3,10) for b in range(1,a)]
PAIRS = w.ADD+SUB
Y = np.r_[w.K,[a-b for a,b in SUB]]
A = np.arange(36)
S = np.array([i for i,(a,b) in enumerate(PAIRS) if i>=36 and a!=2*b])
PANELS = dict(ADD=A,SUB_ALL=np.arange(36,71),SUB_DISJOINT_MULTI=S,
              SUB_MULTI=np.flatnonzero((np.arange(71)>=36)&(Y>=2)),DISJOINT_2_8=S[Y[S]>=2])
check(list(map(len,PANELS.values()))==[36,35,32,28,25],"enumeration")
DIGIT = [f"{a} {'+' if j<36 else '-'} {b} = " for j,(a,b) in enumerate(PAIRS)]
SPOKEN = [f"{WORDS[a]} {'plus' if j<36 else 'minus'} {WORDS[b]} equals"
          for j,(a,b) in enumerate(PAIRS)]
TEMPLATES = dict(plain=SPOKEN,
                 examples=["ten plus ten equals twenty\ntwenty minus ten equals ten\n"+s for s in SPOKEN],
                 formatted=["Write the answer as an English word.\n10 + 10 = twenty\n20 - 10 = ten\n"+s[:-1]
                            for s in DIGIT])


def pin(name):
    ref = REF["models"][name]["audit"]
    path = w8.PATHS[name]
    files = dict(config="config.json",tokenizer="tokenizer.json",
                 tokenizer_config="tokenizer_config.json",weight="model.safetensors")
    hashes = {k:w.sha(path/v) for k,v in files.items()}
    check(hashes==ref["hashes"],name)
    tok = w8.tokenizers.Tokenizer.from_file(str(path/"tokenizer.json"))

    def enc(text):
        return tok.encode(text,add_special_tokens=False).ids

    forms = {s:enc(s) for word in WORDS for s in (word," "+word)}
    ids = [forms[" "+s] for s in WORDS]
    check(all(len(i)==1 for i in ids[1:]),forms)
    word = [i[0] if len(i)==1 else -1 for i in ids]
    digit = ref["answer"]
    check(len(set(word+digit))==20,"codes")
    panels = dict(digit=DIGIT,**TEMPLATES) if name!="H" else TEMPLATES
    rows = {}
    for key,texts in panels.items():
        batch = rows[key] = [enc(s) for s in texts]
        check(len({r[-1] for r in batch})==1,key)
        for j,(s,r) in enumerate(zip(texts,batch)):
            for k in range(1,10):
                code,suffix = (digit,str(k)) if key=="digit" else (word," "+WORDS[k])
                check(enc(s+suffix)==r+[code[k]],(s,k))
            if j in S or j in A:
                check(code[Y[j]] not in r,(s,Y[j]))
    if name in "BIQ":
        check([rows["digit"][j] for j in list(A)+[36+SUB.index((k+1,1)) for k in range(2,9)]]
              ==ref["ids"][:43],"digit replay")
    return dict(ids=rows,word=word,answer=digit,forms=forms,path=str(path),hashes=hashes,
                final={key:batch[0][-1] for key,batch in rows.items()})


def native(net,rows,save=False):
    ids,end,path,pos = w.prefixes(rows)
    x = net.head[ids]
    if net.hone:
        x = net.norm(x,net.get("in_norm.weight").float())
    cloud = {}
    for i in range(net.L):
        net.layer(i)
        x,a = net.attention(i,x,pos,path,end if save else end[:1])
        y = x+a
        x = y+net.mlp(y)
        if save:
            cloud[f"y{i}"],cloud[f"h{i}"] = y[end],x[end]
    cloud["Exit"] = net.exit(x[end])
    return cloud


@torch.inference_mode()
def audit(name):
    data = pin(name)
    with w8.safetensors.safe_open(w8.PATHS[name]/"model.safetensors",framework="pt",device="cpu") as f:
        net = p.Decoder(name,f.get_tensor,data)
        batch = sum([data["ids"][key] for key in TEMPLATES],[])
        cloud = native(net,batch)
        top,_ = net.scores(cloud["Exit"])
        data["audit"] = {}
        for key,pred in zip(TEMPLATES,top.reshape(-1,71)):
            hit = pred==np.array(data["word"])[Y]
            row = {k:int(hit[ix].sum()) for k,ix in PANELS.items()}
            w8.status(f"{name} {key} {row}")
            data["audit"][key] = dict(correct=row,top=pred,
                word_count=np.isin(pred,data["word"]).sum(),digit_count=np.isin(pred,data["answer"]).sum())
    return data


def design(ix):
    a,b = np.array(PAIRS)[ix].T
    d = np.c_[np.eye(10)[a],np.eye(10)[b]]
    joint = np.c_[d,np.eye(10)[Y[ix]]]
    ranks = [int(np.linalg.matrix_rank(z)) for z in (d,joint)]
    check(ranks[0]<ranks[1]<len(ix),ranks)
    return ranks,np.eye(len(ix))-d@np.linalg.pinv(d),joint@np.linalg.pinv(joint)-d@np.linalg.pinv(d)


DESIGN = {k:design(ix) for k,ix in PANELS.items()}
RNG = np.random.default_rng(SEED)
PERM = np.stack([RNG.permutation(7) for _ in range(500)])
SHARED = np.arange(2,9)


def unique(x,key):
    z = x-x.mean(0)
    ss = (z*z).sum()
    if ss==0:
        return 0.
    return ((DESIGN[key][2]@z)**2).sum()/ss


def residual(x,key):
    return DESIGN[key][1]@(x-x.mean(0))


def centroids(x):
    z = residual(x[A],"ADD")
    return np.stack([z[w.K==k].mean(0) for k in range(2,10)])


def basis(v):
    _,s,vt = np.linalg.svd(v,full_matrices=False)
    r = int((s>s[0]*1.e-9).sum())
    check(0<r<=7,s)
    return torch.from_numpy(vt[:r]).float(),s


def e1(cloud):
    out,nulls = {},{}
    cosines = {}
    for tag,t in cloud.items():
        x = t.double().numpy()
        u = {k:unique(x[ix],k) for k,ix in PANELS.items()}
        row = out[tag] = dict(unique=u,transfer={})
        a = residual(x[A],"ADD")
        for key,ix in list(PANELS.items())[1:]:
            b = residual(x[ix],key)
            for direction,tr,ty,te,ey in [("AS",a,Y[A],b,Y[ix]),("SA",b,Y[ix],a,Y[A])]:
                keep = np.isin(ey,SHARED)
                scores = p.predict(tr,ty,te[keep],SHARED)
                pred = scores.argmax(1)
                truth = ey[keep]-2
                hits = (pred==truth).sum()
                null = (PERM[:,pred]==truth).sum(1)
                label = key+"_"+direction
                nulls.setdefault(label,[]).append(null)
                row["transfer"][label] = dict(n=len(pred),pred=pred+2,hits=hits,
                    null_counts=np.bincount(null,minlength=len(pred)+1),p=(1+(null>=hits).sum())/501)
    for key,rows in nulls.items():
        peak = np.max(rows,axis=0)
        for row in out.values():
            z = row["transfer"][key]
            z["p_depth"] = (1+(peak>=z["hits"]).sum())/501
    summary = {}
    for k in PANELS:
        vals = {t:r["unique"][k] for t,r in out.items()}
        jumps = dict(zip(vals,np.diff([0]+list(vals.values()))))
        summary[k] = dict(peak=max(vals,key=vals.get),birth=max(jumps,key=jumps.get),jumps=jumps)
    return dict(steps=out,summary=summary)


def score(net,x,word,vocab=False):
    top,logits = [],[]
    for batch in x.split(768):
        # Tile the full vocabulary, keeping first-index ties and FP64 normalizers.
        select = torch.empty((len(batch),20),dtype=torch.float64)
        targets = torch.tensor(net.digits+word)
        best = torch.full((len(batch),),-torch.inf)
        winner = torch.zeros(len(batch),dtype=torch.long)
        if vocab:
            norm = torch.full((len(batch),1),-torch.inf,dtype=torch.float64)
        start = 0
        for head in net.head.split(8192):
            z = F.linear(batch,head)
            value,index = z.max(1)
            winner = torch.where(value>best,index+start,winner)
            best = torch.maximum(best,value)
            keep = (targets>=start)&(targets<start+len(head))
            select[:,keep] = z[:,targets[keep]-start].double()
            if vocab:
                v = value.double()[:,None]
                block = z.double().sub_(v).exp_().sum(1,keepdim=True).log_()+v
                norm = torch.logaddexp(norm,block)
            start += len(head)
        top.append(winner)
        if vocab:
            select -= norm
        logits.append(select)
    return torch.cat(top).numpy(),torch.cat(logits).numpy()


def random_basis(u,gen):
    noise = torch.randn(u.shape,generator=gen,dtype=torch.float64)
    z = u.double()
    q = torch.linalg.qr((noise-(noise@z.T)@z).T).Q.T.float()
    check((q@u.T).abs().max()<2.e-6 and (q@q.T-torch.eye(len(q))).abs().max()<2.e-6,"QR")
    return q


def swaps(ix):
    # Every ordered distinct target pair for every eligible operand realization.
    owner = np.repeat(ix[np.isin(Y[ix],SHARED)],6)
    src = Y[owner]
    tgt = np.concatenate([SHARED[SHARED!=s] for s in src[::6]])
    wrong = np.roll(np.arange(len(src)).reshape(-1,6),-1,axis=1).flatten()
    check(np.all(tgt[wrong]!=tgt) and np.all(src[wrong]==src),"wrong")
    return owner,src,tgt,wrong


def measure(top,z,base,ix,codes):
    owners,src,tgt,wrong = swaps(ix)
    old,logits = base
    good = old[owners]==codes[0][src]
    rows = np.arange(len(tgt))
    shift = z-logits[owners]
    out = dict(n=len(src),eligible=good.sum(),top=top)
    for key,offset,code in [("digit",0,codes[1]),("word",10,codes[2])]:
        hit = top==code[tgt]
        margin = shift[rows,offset+tgt]-shift[rows,offset+src]
        out[key] = dict(hits=hit.sum(),from_correct=(hit&good).sum(),margin=margin.mean(),
                        eligible_margin=margin[good].mean() if good.any() else None,
                        target_shift=shift[rows,offset+tgt].mean(),margins=margin)
    return out


def counts(pred,base,code):
    ok = pred==code[Y]
    old = base==code[Y]
    return {key:dict(correct=ok[ix].sum(),lost=(old[ix]&~ok[ix]).sum(),
                     gained=(~old[ix]&ok[ix]).sum()) for key,ix in PANELS.items()}


def interventions(net,data,clouds,caches,baselines,kind):
    """Append final-position branches at their cut, reusing exact unedited prefix K,V."""
    cloud = clouds[kind]
    net.cache = caches[kind]
    donor = clouds["word" if kind=="digit" else "digit"]
    tags = {f"h{i}" for i in (10,15,19,20,21,22,23,24,25,26,27)}
    tags.update(["y23",f"y{net.L-1}"])
    necessities = {"y23","h23",f"y{net.L-1}"}
    gen = torch.Generator().manual_seed(SEED+ord(net.name)+ord(kind[0]))
    codes = np.array(data["answer"]),np.array(data["word"])
    code = codes[int(kind=="word")]
    base = baselines[kind]
    x,owner = cloud["h9"],torch.arange(len(Y))
    records,tests = {},{}
    plans = {"WORD_SUB":S,"WORD_ADD":A} if kind=="word" else {"DIGIT_SUB":S}
    for i in range(10,net.L):
        net.layer(i)
        pos = torch.full_like(owner,net.cache[i][0].shape[1])
        x = torch.cat([sum(net.attention(i,b,z,sub=o)) for b,z,o in
                       zip(x.split(1024),pos.split(1024),owner.split(1024))])
        for part in "yh":
            if part=="h":
                x = torch.cat([b+net.mlp(b) for b in x.split(2048)])
            tag = f"{part}{i}"
            if tag not in tags:
                continue
            add,who = [],[]
            offset = len(x)
            v = centroids(donor[tag].double().numpy())
            u,_ = basis(v)
            for key,ix in plans.items():
                owners,src,tgt,wrong = swaps(ix)
                delta = torch.from_numpy(v[tgt-2]-v[src-2]).float()
                noise = torch.randn(delta.shape,generator=gen)
                orth = F.normalize(noise-(noise@u.T)@u,dim=1)*delta.norm(dim=1,keepdim=True)
                err = (orth.norm(dim=1)/delta.norm(dim=1)-1).abs().max().item()
                dot = (F.normalize(orth,dim=1)@u.T).abs().max().item()
                check(max(err,dot)<2.e-6,"patch control")
                n = len(src)
                records[tag,key] = (offset,ix,wrong,dict(max_relative_error=err,max_abs_cos=dot))
                offset += 2*n
                add.extend([cloud[tag][owners]+delta,cloud[tag][owners]+orth])
                who.extend([torch.from_numpy(owners)]*2)
            if tag in necessities:
                v = centroids(clouds["digit"][tag].double().numpy())
                u,s = basis(v)
                controls = [random_basis(u,torch.Generator().manual_seed(SEED+200+j)) for j in range(8)]
                tests[tag] = offset,dict(rank=len(u),singular_values=s)
                t = cloud[tag]
                for q in [u]+controls:
                    add.append(t-(t@q.T)@q)
                    who.append(torch.arange(len(Y)))
                if kind=="digit":
                    # k=1 has no ADD donor. Rescue only rows with donor support.
                    sel = np.flatnonzero((Y>=2)&(np.arange(len(Y))>=36))
                    add.append(add[-9][sel]+torch.from_numpy(v[Y[sel]-2]).float())
                    who.append(torch.from_numpy(sel))
            x,owner = torch.cat([x]+add),torch.cat([owner]+who)
    top,z = score(net,net.exit(x),data["word"])
    err = abs(z[:71]-base[1]).max()
    check(err<.005 and np.array_equal(top[:71],base[0]),("suffix replay",err))
    patches,ablations = {},{}
    for (tag,key),(offset,ix,wrong,row) in records.items():
        ids = offset+np.arange(len(wrong))
        for label,j in [("donor",ids),("matched_orth",ids+len(ids)),("wrong_target",ids[wrong])]:
            row[label] = measure(top[j],z[j],base,ix,(code,*codes))
        patches.setdefault(tag,{})[key] = row
    for tag,(offset,row) in tests.items():
        outcomes = top[offset:offset+9*71].reshape(9,71)
        row.update(top=outcomes,ablated=counts(outcomes[0],base[0],code),
                   controls=[counts(t,base[0],code) for t in outcomes[1:]])
        if kind=="digit":
            sel = PANELS["SUB_MULTI"]
            restored = top[offset+9*71:offset+9*71+len(sel)]
            row["rescue"] = {}
            for key in ("SUB_MULTI","DISJOINT_2_8"):
                ix = PANELS[key]
                before,abl,res = [a==code[Y[ix]] for a in
                    (base[0][ix],outcomes[0,ix],restored[np.searchsorted(sel,ix)])]
                lost = before&~abl
                row["rescue"][key] = dict(n=len(ix),base=before.sum(),ablated=abl.sum(),
                    lost=lost.sum(),rescued=(lost&res).sum(),restored=res.sum(),
                    fraction=(lost&res).sum()/lost.sum() if lost.any() else None,
                    new_losses=(abl&~res).sum(),top=restored[np.searchsorted(sel,ix)])
        ablations[tag] = row
    return dict(replay_max_error=err,steps=patches),ablations


def distribution(vals):
    a = np.asarray(vals)
    return dict(cancel=a[0],controls=a[1:],mean=a[1:].mean(),min=a[1:].min(),max=a[1:].max(),
                rank_low=1+(a[1:]<a[0]).sum(),rank_high=1+(a[1:]<=a[0]).sum())


def scopes(L):
    result = {k:(v,0,L-1) for k,v in dict(a=[0],operator=[1],gap=[2],b=[3],equals=[4],
        final=[5],operands_ab=[0,3],prefix_only=list(range(4)),all_positions=list(range(6))).items()}
    for key,start,last in [("early",0,8),("middle",9,18),("birth",19,24),("late",25,27)]:
        if start>=L:
            continue
        for name,roles in [("all",list(range(6))),("ab",[0,3])]:
            if name!="all" and key not in ("early","middle"):
                continue
            result[key+"_"+name] = roles,start,min(last,L-1)
    return result


def compact(keys):
    # One representative per identical history, with an inverse lookup.
    _,first,inverse = np.unique(keys.numpy().reshape(-1),return_index=True,return_inverse=True)
    return torch.from_numpy(first),torch.from_numpy(inverse).view_as(keys)


def routes(index,path,pos):
    # A query can share a forward iff it and every causal ancestor share state.
    # Intern (parent path, current state) pairs in causal order, without hashing.
    route = torch.zeros_like(index)
    offset = 0
    stride = int(index.max())+1
    for depth in range(6):
        nodes = torch.where(pos==depth)[0]
        keys = index[:,nodes]
        if depth:
            keys = keys+stride*route[:,path[nodes,depth-1]]
        first,inv = compact(keys)
        route[:,nodes] = offset+inv
        offset += len(first)
    first,back = compact(route)
    check(torch.equal(route,back),"dense routes")
    branch,node = first//len(pos),first%len(pos)
    return index[branch,node],pos[node],route[branch[:,None],path[node]],route


def surgery(net,data,baseline,reference):
    ids,end,path,pos = w.prefixes(data["ids"]["digit"])
    check(torch.all(pos[end]==5) and torch.all(ids[path[end,2]]==220) and
          torch.all(ids[end]==220) and torch.all(ids[path[end,4]]==284),"roles")
    schedules = scopes(net.L)
    seeds = [SEED+1000*ord(net.name)+j for j in range(8)]
    generators = [torch.Generator().manual_seed(j) for j in seeds]
    checks,cuts = {k:[] for k in schedules},{}
    # Branch zero is native. Each schedule contributes deletion and eight controls.
    branches = torch.arange(1,1+9*len(schedules)).view(-1,9)
    index = torch.arange(len(ids)).expand(1+branches.numel(),-1)
    x = net.head[ids]
    for i in range(net.L):
        net.layer(i)
        noise = torch.stack([torch.randn(len(ids),net.width,generator=g) for g in generators])
        src,position,route,lookup = routes(index,path,pos)
        active = [(key,br,torch.where(torch.isin(pos,torch.tensor(roles)))[0])
                  for br,(key,(roles,start,stop)) in zip(branches,schedules.items()) if start<=i<=stop]
        rows = torch.cat([lookup[br[:,None],edit] for _,br,edit in active],1)
        left = rows[0]
        xx = x[src]
        # W12 caches only native prefix K,V here. Edited paths use their own route.
        _,aa = net.attention(i,xx,position,route,lookup[0,end])
        yy = xx+aa
        distinct,inv = torch.unique(left,return_inverse=True)
        inputs = torch.cat((yy,xx[distinct]))
        m,b = torch.cat([net.mlp(t) for t in inputs.split(2048)]).split([len(yy),len(distinct)])
        h = yy+m
        g = w.opposition(m[left],b[inv],aa[left])
        q = g.clamp_max(0)*aa[left]
        length = q.norm(dim=-1,keepdim=True)
        u = F.normalize(aa[rows[1:]],dim=-1)
        raw = noise[:,torch.cat([edit for _,_,edit in active])]
        orth = length*F.normalize(raw-(raw*u).sum(-1,keepdim=True)*u,dim=-1)
        err = (orth.norm(dim=-1,keepdim=True)-length).abs()/length.clamp_min(1e-30)
        dot = (F.normalize(orth,dim=-1)*u).sum(-1).abs()
        check(max(err.max().item(),dot.max().item())<2e-6,"orthogonal control")
        # Equal pre-edit trajectories and identical local deletion budgets share
        # an edit only within the same seed. A zero-radius edit is the identity.
        keys = (rows*len(h)+left)*9+torch.arange(9)[:,None]
        first,back = compact(keys)
        delta = torch.cat((q[None],orth)).flatten(0,1)[first]
        x = torch.cat((h,h[rows.flatten()[first]]-delta))
        updated = torch.where(length.T>0,len(h)+back,rows)
        if i==23:
            ycut = yy[lookup[branches[:,:,None],end]]
        index = lookup.clone()
        start = 0
        for key,br,edit in active:
            sl = slice(start,start+len(edit))
            checks[key].append(dict(layer=i,relative_error=err[:,sl].max().item(),
                abs_cos=dot[:,sl].max().item(),active=(g[sl]<0).sum().item(),
                nodes=len(edit),radius=length[sl].mean().item()))
            index[br[:,None],edit] = updated[:,sl]
            start += len(edit)
        if i==23:
            for key,br,y in zip(schedules,branches,ycut):
                cuts[key] = (y,x[index[br[:,None],end]])
        if i in (0,8,18,23,net.L-1):
            w8.status(f"{net.name} E4 layer {i} ({len(src)} paths)")
    unique_end,back = torch.unique(index[:,end],return_inverse=True)
    top,lp = score(net,net.exit(x[unique_end]),data["word"],True)
    top,lp = top[back.numpy().flatten()],lp[back.numpy().flatten()]
    check(np.array_equal(top[:71],baseline[0]),"E4 replay")
    truth = np.array(net.digits)[Y]
    true_lp = lp.reshape(-1,71,20)[:,np.arange(71),Y]
    result = {}
    for j,key in enumerate(schedules):
        begin = 1+j*9
        pred = top.reshape(-1,71)[begin:begin+9]
        delta = true_lp[begin:begin+9]-true_lp[0]
        rows = {}
        for label,ix in PANELS.items():
            row = rows[label] = dict(correct=distribution((pred[:,ix]==truth[ix]).sum(1)),
                                    delta_logp=distribution(delta[:,ix].mean(1)))
            for tag,states in zip(("y23","h23"),cuts.get(key,[])):
                row[tag] = distribution([unique(t[ix].double().numpy(),label) for t in states])
                row[tag]["native"] = reference["steps"][tag]["unique"][label]
        result[key] = dict(scope=schedules[key],panels=rows,checks=checks[key],top=pred,delta_logp=delta)
    return dict(seeds=seeds,base_logp=true_lp[0],scopes=result)


class Decoder(p.Decoder):
    def mlp(self,y):
        z = self.norm(y,self.get(self.prefix+"post_attention_layernorm.weight").float())
        u = F.silu(self.linear(z,"gate","w_gate"),inplace=True)
        u.mul_(self.linear(z,"up","w_up"))
        return self.linear(u,"down","w_down")

    def layer(self,i):
        super().layer(i)
        self.weights = {}

    def linear(self,t,part,short):
        if part not in self.weights:
            key = self.prefix+("self_attn." if len(part)==1 else "mlp.")+part+"_proj."
            bias = self.get(key+"bias").float() if part in ("q","k","v") else None
            self.weights[part] = self.get(key+"weight").float(),bias
        return F.linear(t,*self.weights[part])


@torch.inference_mode()
def model(name,data,choice):
    with w8.safetensors.safe_open(w8.PATHS[name]/"model.safetensors",framework="pt",device="cpu") as f:
        net = Decoder(name,f.get_tensor,data)
        clouds,caches,baselines = {},{},{}
        out = dict(L=net.L,width=net.width,native={},cosines={},E2={},E3={})
        for kind,key in [("digit","digit"),("word",choice)]:
            net.cache = {}
            cloud = clouds[kind] = native(net,data["ids"][key],True)
            caches[kind] = net.cache
            top,z = baselines[kind] = score(net,cloud["Exit"],data["word"])
            code = np.array(data["answer" if kind=="digit" else "word"])
            out["native"][kind] = dict(top=top,correct={k:(top[ix]==code[Y[ix]]).sum() for k,ix in PANELS.items()})
            if kind=="digit":
                ix = list(A)+[36+SUB.index((k+1,1)) for k in range(2,9)]
                check(np.array_equal(top[ix],REF["models"][name]["native"]["top"][:43]),"W12 replay")
                out["E1"] = e1(cloud)
                for tag,t in cloud.items():
                    if tag!="Exit" and int(tag[1:])<15:
                        continue
                    v = torch.from_numpy(centroids(t.double().numpy()))
                    out["cosines"][tag] = {key:F.cosine_similarity(v,net.head[data[key][2:]].double()).numpy()
                                          for key in ("answer","word")}
            else:
                check(np.array_equal(top,data["audit"][choice]["top"]),"word replay")
        w8.status(f"{name} native {out['native']['digit']['correct']}")
        for kind in clouds:
            out["E2"][kind],out["E3"][kind] = interventions(net,data,clouds,caches,baselines,kind)
            w8.status(f"{name} interventions {kind}")
        out["E4"] = surgery(net,data,baselines["digit"],out["E1"])
        lp_err = abs(out["E4"]["base_logp"][ix]-REF["models"][name]["native"]["logp"][:43]).max()
        check(lp_err<.005,lp_err)
        out["replay_max_logp_error"] = lp_err
        return out


def main():
    check(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(SCRIPT.read_text()))),"AST")
    audits = {name:audit(name) for name in "BIQSH"}
    scores = {key:sum(audits[name]["audit"][key]["correct"][panel] for name in "BI"
                       for panel in ("ADD","SUB_DISJOINT_MULTI")) for key in TEMPLATES}
    choice = max(scores,key=scores.get)
    out = dict(script_sha256=w.sha(SCRIPT),prior_sha256=w.sha(PRIOR),prior_script=REF["script_sha256"],
               seed=SEED,permutations=PERM+2,pairs=PAIRS,targets=Y,panels=PANELS,
               ranks={k:v[0] for k,v in DESIGN.items()},prompts=dict(digit=DIGIT,**TEMPLATES),
               swaps={k:swaps(ix) for k,ix in (("ADD",A),("SUB",S))},scores=scores,
               choice=choice,audits=audits,models={})
    for name in "BIQ":
        out["models"][name] = model(name,audits[name],choice)
    (ROOT/"w13a_results.json").write_text(json.dumps(out,default=w.w10.w9.json_value,sort_keys=True,
                                        separators=(",",":"),allow_nan=False)+"\n")
    w8.status("W13-A complete")


if __name__=="__main__":
    main()
