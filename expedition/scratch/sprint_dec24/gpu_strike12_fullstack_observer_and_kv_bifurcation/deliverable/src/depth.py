"""Next-symbol prediction on causal pointer chains with a fixed attention mask."""

import torch
from torch import nn
from torch.nn import functional as F
from data import check, digest, save
from dispatch import Runner

D, V, N, BATCH, STEPS = 256, 32, 128, 64, 400


def samples(seed, n, stress=False):
    rng = torch.Generator().manual_seed(seed)

    def draw(low, high, *shape):
        return torch.randint(low, high, shape, generator=rng)

    # Each token is either a literal or a backward offset. Offset zero
    # denotes a literal, whose value the model embeds at that position.
    pos = torch.arange(N).expand(n, N)
    back = torch.minimum(pos, draw(0, 25, n, N))
    values = draw(1, V + 1, n, N)
    hops = 1 + draw(0, 2, n) + 2 * (draw(0, 100, n) < 35).long()
    if stress:
        hops[hops > 2] = 4
    idx = torch.arange(n)
    target = pos[:, -1].clone()
    for step in range(4):
        active = step < hops
        delta = draw(1, 25, n)
        back[idx[active], target[active]] = delta[active]
        target -= active * delta
    back[idx, target] = 0
    y = values[idx, target] - 1
    x = torch.stack((values.masked_fill(back != 0, 0), pos - back), -1).contiguous()
    return x.cuda(), y.cuda(), hops.cuda(), digest(x.numpy().tobytes())


class Model(nn.Module):
    def __init__(self):
        super().__init__()
        self.embed = nn.Embedding(V + 1, D, padding_idx=0)
        self.alpha = nn.Parameter(torch.tensor(0.05))
        self.norm = nn.RMSNorm(D, eps=1e-5)
        self.qkv = nn.Linear(D, 3 * D, bias=False)
        self.proj = nn.Linear(D, D, bias=False)
        self.ff = nn.Sequential(
            nn.RMSNorm(D, eps=1e-5),
            nn.Linear(D, 3 * D, bias=False),
            nn.SiLU(),
            nn.Linear(3 * D, D, bias=False),
        )
        self.head = nn.Linear(D, V, bias=False)

    def step(self, h, inputs):
        # Exact sparse softmax over the parent and an all-zero sink.
        index = inputs[:, :, 1, None].expand(-1, -1, D)
        q, k, v = self.qkv(self.norm(h)).chunk(3, -1)
        shape = (*h.shape[:2], D // 64, 64)
        score = (q * k.gather(1, index)).view(shape).sum(-1, keepdim=True) / 8
        z = (score.sigmoid() * v.gather(1, index).view(shape)).reshape_as(h)
        a = self.proj(z)
        return h + self.alpha.tanh() * (a + self.ff(a))

    def path(self, inputs, depth):
        h = self.embed(inputs[:, :, 0])
        out = []
        for _ in range(depth):
            h = self.step(h, inputs)
            out.append(h)
        return out

    def read(self, h):
        return 6 * F.linear(
            F.normalize(h.float(), dim=-1),
            F.normalize(self.head.weight.float(), dim=-1),
        )

    def confidence(self, z):
        a, b = z.topk(2).values.unbind(-1)
        return a - b


def train(key, seed, data, s):
    torch.manual_seed(seed)
    model = Model().cuda()
    opt = torch.optim.AdamW(model.parameters(), lr=0.002, fused=True)
    trace = []
    for j, (x, y) in enumerate(
        zip(data[0].split(BATCH), data[1].split(BATCH), strict=True)
    ):
        opt.zero_grad(set_to_none=True)
        with torch.autocast("cuda", dtype=torch.bfloat16):
            path = model.path(x, 2 if key == "A" else 4)

        def loss(t, y=y):
            return F.cross_entropy(model.read(t[:, -1]), y)

        cost = loss(path[-1])
        if key == "C":
            cost = 0.65 * cost + 0.35 * loss(path[1])
        cost.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        s.tokens += len(x)
        if j % 50 == 49:
            trace.append([j + 1, cost.item(), model.alpha.item()])
    print("trained", key, trace[-1])
    return model.eval(), trace


def calibrate(model, val):
    margins = []
    losses = []
    for x, y in zip(val[0].split(BATCH), val[1].split(BATCH)):
        h = model.path(x, 4)
        z = model.read(h[1][:, -1])
        margins.append(model.confidence(z))
        losses.append(
            torch.stack(
                [
                    F.cross_entropy(u, y, reduction="none")
                    for u in (z, model.read(h[3][:, -1]))
                ]
            )
        )
    score = torch.cat(margins)
    early, late = torch.cat(losses, 1)
    options = []
    for limit in (0.0, 0.25, 0.5, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 12.0):
        loss = torch.where(score >= limit, early, late).double().mean().item()
        options.append([limit, loss, int((score >= limit).sum())])
    # Highest coverage within 0.5 percent of full-depth validation loss.
    return options, min(
        (r for r in options if r[1] <= 1.005 * options[-1][1]),
        key=lambda r: (-r[2], r[1]),
    )[0]


def stats(z, first, second):
    logp = z.log_softmax(-1)
    top = z.topk(2).values
    return torch.stack((top[:,0]-top[:,1],-(logp.exp()*logp).sum(-1),
                        (second-first).norm(dim=-1),second.norm(dim=-1),
                        F.cosine_similarity(first,second)),1)

def trajectories(m,data):
    rows=[]
    for x in data[0].split(BATCH):
        first,second,_,last=m.path(x,4)
        z=m.read(second[:,-1])
        rows.append((stats(z,first[:,-1],second[:,-1]),z,m.read(last[:,-1])))
    return tuple(torch.cat(group) for group in zip(*rows))

class Rule:
    def __init__(self,m,name,scale,centre,w):
        self.m,self.name=m,name
        self.step,self.read=m.step,m.read
        self.scale,self.centre,self.w=scale,centre,w

    def path(self,x,n):
        states=self.m.path(x,n)
        self.h1,self.h2=[h[:,-1] for h in states]
        return states

    def confidence(self,z):
        if self.name=="raw_margin":
            return self.m.confidence(z)
        if self.name=="small_delta":
            return -(self.h2-self.h1).norm(dim=-1)
        if self.name=="iso":
            return self.h2.norm(dim=-1)
        return self.score(stats(z,self.h1,self.h2))

    def score(self,f):
        return -(((f-self.centre)/self.scale)*self.w).sum(1)

def policies(m,cal,val,seed,report):
    f,z,late=trajectories(m,cal)
    centre,scale=f.mean(0),f.std(0).clamp_min(1e-6)
    x=(f-centre)/scale
    y=(z.argmax(1)!=late.argmax(1)).float()
    w=torch.linalg.solve(x.T@x+torch.eye(5,device="cuda")*2,x.T@(y-y.mean()))
    rng=torch.Generator().manual_seed(seed+711)
    random=torch.randn(5,generator=rng).cuda()
    weights={"innovation_risk":w,"perm":w[[3,4,0,1,2]],"scramble":random*(w.norm()/random.norm())}
    report["fit"]=dict(mean=centre.tolist(),std=scale.tolist(),intercept=y.mean().item(),
                       weights={k:v.tolist() for k,v in weights.items()})
    options,margin=calibrate(m,val)
    target=next(q[2] for q in options if q[0]==margin)
    report.update(options=options,thresholds={})
    fv,early,full=trajectories(m,val)
    policies_out={}
    for name in ("small_delta","raw_margin","innovation_risk","perm","scramble","iso"):
        rule=Rule(m,name,scale,centre,weights.get(name))
        score={"small_delta":-fv[:,2],"raw_margin":fv[:,0],"iso":fv[:,3]}.get(name)
        if score is None:
            score=rule.score(fv)
        u=score.unique(sorted=True)
        cuts=torch.cat([(u[1:]+u[:-1])/2,u[:1]-1,u[-1:]+1])
        stops=score[:,None]>=cuts
        counts=stops.sum(0)
        index=int((counts-target).abs().argmin())
        limit=margin if name=="raw_margin" else cuts[index].item()
        loss=F.cross_entropy(torch.where((score>=limit)[:,None],early,full),val[1])
        report["thresholds"][name]=[limit,int((score>=limit).sum()),float(loss)]
        policies_out[name]=(rule,limit)
    return policies_out

def prepare(seed,s):
    data=samples(1000+seed,STEPS*BATCH)
    val=samples(2000+seed,2048)
    cal=samples(4000+seed,2048)
    tests={"S1":samples(3000+seed,2048),"S2":samples(5000+seed,2048,True)}
    parts=(data,val,cal,*tests.values())
    histories={bytes(row) for part in parts for row in part[0].cpu().numpy()}
    check(len(histories)==STEPS*BATCH+8192,"history overlap")
    models={}
    report=dict(splits=[part[3] for part in parts],training={},tests={})
    for key in "ABC":
        models[key],report["training"][key]=train(key,seed,data,s)
        check(not bool(models[key].embed.weight[0].count_nonzero()),"pointer leakage")
    with torch.inference_mode():
        for split,test in tests.items():
            x,y,hops,_=test
            hard=hops>2
            pos=torch.full_like(y,N-1)
            index=torch.arange(len(y),device="cuda")
            for step in range(4):
                check(bool((x[index,pos,0].eq(0)==(hops>step)).all()),"hop mismatch")
                pos=x[index,pos,1]
            check(torch.equal(x[index,pos,0]-1,y),"label mismatch")
            check(split!="S2" or bool((hops[hard]==4).all()),"stress")
            premise={}
            for key,n in (("A",2),("B",4)):
                m=models[key]
                pred=torch.cat([m.read(m.path(q,n)[-1][:,-1]).argmax(1) for q in x.split(BATCH)])
                premise[key]=int((pred[hard]==y[hard]).sum())
            feat=trajectories(models["C"],test)[0]
            zero=int((feat[hard,2]==0).sum())
            total=int(hard.sum())
            print(seed,split,premise,total,"flat",zero)
            check(premise["B"]>=.95*total and premise["A"]<=.15*total and zero==total,"premise")
            report["tests"][split]=dict(premise=premise,flat=zero,y=y.tolist(),hops=hops.tolist(),arms={})
    return report,models,val,cal,tests

def benchmark(seed,s,report,models,val,cal,tests):
    stream=torch.cuda.Stream()
    stream.wait_stream(torch.cuda.current_stream())
    with torch.inference_mode(),torch.cuda.stream(stream):
        rules=policies(models["C"],cal,val,seed,report)
        runners={key:Runner(models[key],val[0],n,None,stream) for key,n in (("A",2),("B",4))}
        for key,(rule,limit) in rules.items():
            runners[key]=Runner(rule,val[0],2,limit,stream)
        for key,runner in runners.items():
            row,observed,flags=runner.measure(s,val[0][:2048],1)
            row.update(seed=seed,split="val",arm=key,round=-1)
            for i in range(16):
                xi=val[0][i:i+1]
                impl=rules[key][0] if key in rules else models[key]
                path=impl.path(xi,4 if key=="B" else 2)
                expected=impl.read(path[-1][:,-1])
                if key in rules:
                    deep=impl.confidence(expected).item()<rules[key][1]
                    check(int(deep)==int(flags[i]),"flag")
                    if deep:
                        expected=impl.read(impl.step(impl.step(path[-1],xi),xi)[:,-1])
                check(torch.equal(expected,observed[i:i+1]),"graph")
        names=list(runners)
        for split,(x,y,hops,_) in tests.items():
            arms=report["tests"][split]["arms"]
            for rep in range(3):
                j=3*rep%len(names)
                for key in names[j:]+names[:j]:
                    row,z,flags=runners[key].measure(s,x,1)
                    row.update(seed=seed,split=split,arm=key,round=rep)
                    pred=z.argmax(1)
                    record=dict(pred=pred.tolist(),nll=F.cross_entropy(z,y).item(),
                                hash=digest(z.cpu().numpy().tobytes()))
                    if flags is not None:
                        record["deep"]=flags.tolist()
                    check(arms.setdefault(key,record)==record,"drift")
                    if rep==0:
                        print(seed,split,key,float((pred[hops>2]==y[hops>2]).float().mean()),row["tps"])
    stream.synchronize()

def run(s):
    prepared={seed:prepare(seed,s) for seed in (11,22,33)}
    for seed,args in prepared.items():
        benchmark(seed,s,*args)
    return {str(k):v[0] for k,v in prepared.items()}
