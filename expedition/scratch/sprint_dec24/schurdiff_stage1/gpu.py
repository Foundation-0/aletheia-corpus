"""Offline Track A. Frozen BF16 trunk, FP32 coupling fit and Schur pivots."""
import gc
import json
import math
import os
from pathlib import Path
import random
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inventory import MODEL, WEIGHTS, TOKENIZER, REV, check, digest, save
import torch
import torch.nn.functional as F
from safetensors.torch import load_file, save_file

clock = time.perf_counter
D = 'cuda'
BF = torch.bfloat16
MASK = 151643
ARMS = ['schur','pact','shuffle','confidence','ten','cache','refresh','clean','clean_shuffle']
SWAPS = {78:576,157:577,213:578}


def safe():
    while os.path.exists('PAUSE'):
        time.sleep(.01)


def finite(*xs):
    check(bool(torch.stack([torch.isfinite(x).all() for x in xs]).all()),'invalid tensor')


def norm(x,w):
    z = x.float()
    return w*(z*torch.rsqrt(z.square().mean(-1,keepdim=True)+1e-6)).to(BF)


def rows(x,i):
    return x.gather(1,i[...,None].expand(-1,-1,x.size(-1)))


def put(x,i,y):
    x.scatter_(1,i[...,None].expand_as(y),y)


class Trunk:
    def __init__(self):
        check(digest(MODEL/'model.safetensors') == WEIGHTS,'weight pin')
        w = load_file(str(MODEL/'model.safetensors'),device='cuda:0')
        self.e = w.pop('model.embed_tokens.weight')
        check(self.e.dtype == BF and torch.equal(w.pop('lm_head.weight'),self.e),'tied BF16')
        self.final = w.pop('model.norm.weight')
        self.layers = []
        for l in range(24):
            def take(s):
                return w.pop(f'model.layers.{l}.'+s)
            def join(keys,suffix):
                return torch.cat([take('self_attn.'+k+'_proj.'+suffix) for k in keys])
            self.layers.append((take('input_layernorm.weight'),join('qkv','weight'),join('qkv','bias'),
                take('self_attn.o_proj.weight'),take('post_attention_layernorm.weight'),
                torch.cat([take('mlp.'+s+'_proj.weight') for s in ('gate','up')]),take('mlp.down_proj.weight')))
        check(not w,'unused weights')
        angle = torch.outer(torch.arange(193).float(),1./(1e6**(torch.arange(0,64,2).float()/64))).repeat(1,2)
        self.c,self.s = [z.to(D,BF)[None,:,None,:] for z in (angle.cos(),angle.sin())]
        self.basis = {}

    def rotate(self, y):
        y = y.unflatten(-1,(-1,64))
        a,b = y.chunk(2,-1)
        return (y*self.c+torch.cat((-b,a),-1)*self.s).transpose(1,2)

    def approx(self,l,a,old,changed,mode='both'):
        # Cache pre-RoPE K, V and compressed coefficients only. Never project
        # all current K,V in the combined refresh branch.
        _,w,b,*_ = self.layers[l]
        proj,basis = self.basis[l]
        prev_k,prev_v,prev_coef = old
        q = F.linear(a,w[:896],b[:896])
        coef = F.linear(a,proj)
        v = prev_v + F.linear(coef-prev_coef,basis)
        k = prev_k.clone()
        ck,cv = F.linear(rows(a,changed),w[896:],b[896:]).chunk(2,-1)
        put(k,changed,ck)
        put(v,changed,cv)
        if mode == 'freeze_only':
            v = F.linear(a,w[1024:],b[1024:])
        if mode == 'rank_only':
            k = F.linear(a,w[896:1024],b[896:1024])
        return q,k,v,coef

    def forward(self,ids,sites,changed=None,cache=None,refresh=(),record=None,mode='both'):
        x = self.e[ids]
        for l,(ln,w,b,o,post,gu,down) in enumerate(self.layers):
            if l == 0 and cache is not None and l in cache:
                qkv = cache[l]
                put(qkv,changed,F.linear(norm(rows(x,changed),ln),w,b))
                q,k,v = qkv.split((896,128,128),-1)
            else:
                a = norm(x,ln)
                if l in refresh and l in cache:
                    q,k,v,coef = self.approx(l,a,cache[l],changed,mode)
                    cache[l] = (k,v,coef)
                else:
                    qkv = F.linear(a,w,b)
                    q,k,v = qkv.split((896,128,128),-1)
                    if l == 0 and cache is not None:
                        cache[0] = qkv
                    if l in refresh:
                        cache[l] = (k.contiguous(),v.contiguous(),F.linear(a,self.basis[l][0]))
            if record is not None:
                record.append((q,k,v))
            y = F.scaled_dot_product_attention(self.rotate(q),self.rotate(k).repeat_interleave(7,1),
                v.unflatten(-1,(2,64)).transpose(1,2).repeat_interleave(7,1),is_causal=False)
            x = x + F.linear(y.transpose(1,2).reshape(4,193,896),o)
            g,u = F.linear(norm(x,post),gu).chunk(2,-1)
            x = x + F.linear(F.silu(g)*u,down)
        h = norm(rows(x,127+sites),self.final)
        return h,F.linear(h,self.e)


def greedy(logits):
    z = logits.float()
    best,ids = z.max(-1)
    return ids,best-z.logsumexp(-1)


def canvas(prefix):
    return torch.cat((prefix,prefix.new_full((4,65),MASK)),1)


def opens():
    return torch.arange(65,device=D).expand(4,-1)


def features(h,w):
    return F.normalize(F.linear(h.float(),w),dim=-1)


def gram(u):
    return u@u.transpose(1,2)


def schur(logp,c,n,trace=None):
    active = logp.clone()
    selected = []
    for _ in range(n):
        diag = c.diagonal(dim1=1,dim2=2)
        k = (active + .5*(.1+diag).log()).argmax(1,keepdim=True)
        if trace is not None:
            trace.append(diag.clone())
        selected.append(k)
        col = rows(c,k)
        denom = .1+diag.gather(1,k)
        c = c - col.transpose(1,2)*col/denom.unsqueeze(2)
        active.scatter_(1,k,-torch.inf)
    return torch.cat(selected,1)


def pact_sites(logp,sites,n):
    # Maximum feasible gap never increases after a pick. This is the
    # quota version of the stable gap=8..1 loop in run_open_dcoder.py.
    gap = torch.full_like(sites,8)
    chosen = []
    for _ in range(n):
        eligible = gap == gap.amax(1,keepdim=True)
        k = logp.masked_fill(~eligible,-torch.inf).argmax(1,keepdim=True)
        chosen.append(k)
        gap = torch.minimum(gap,(sites-sites.gather(1,k)).abs())
    return torch.cat(chosen,1)


def collect(net,prefix):
    cov = torch.zeros(24,128,128,device=D)
    examples = {}
    ix = list(range(256))+list(SWAPS.values())+[0]
    for i in range(0,len(ix),4):
        safe()
        batch = ix[i:i+4]
        x = canvas(prefix[batch])
        sites = opens()
        rec = []
        h,z = net.forward(x,sites,record=rec)
        pred,lp = greedy(z)
        rank = lp.argsort(dim=1,descending=True,stable=True)[:,[0,21,43,64]]
        labels = []
        for j,k in enumerate(rank.split(1,1)):
            safe()
            xx = x.scatter(1,k+128,pred.gather(1,k))
            after = [] if i < 256 and j == 0 else None
            _,zz = net.forward(xx,sites,record=after)
            labels.append(zz.argmax(-1)!=pred)
            if after is not None:
                dv = torch.stack([a[2].float()-b[2].float() for a,b in zip(after,rec)])
                dv.scatter_(2,(k+128)[None,:,:,None].expand(24,-1,-1,128),0.)
                flat = dv.flatten(1,2)
                cov.add_(flat.transpose(1,2)@flat)
        finite(h,lp,zz)
        y = torch.stack(labels,1)
        for r,num in enumerate(batch):
            if num not in examples:
                examples[num] = (h[r].clone(),rank[r].clone(),y[r].clone())
        if i%64 == 0:
            print('fit canvases',i,flush=True)
    finite(cov)
    # Small CPU eigensystems avoid a device solver workspace. No test data.
    _,vectors = torch.linalg.eigh(cov[1:].cpu().double())
    for l,vec in enumerate(vectors,1):
        basis = vec[:,-8:].to(D,torch.float32).contiguous()
        proj = basis.T @ net.layers[l][1][1024:].float()
        net.basis[l] = proj.to(BF),basis.to(BF)
    return examples


def fit(examples,clean):
    torch.manual_seed(328)
    order = [SWAPS.get(i,i) if clean else i for i in range(256)]
    h,k,y = [torch.stack(z) for z in zip(*(examples[i] for i in order))]
    mask = torch.arange(65,device=D)[None,None,:]!=k[:,:,None]
    w = torch.nn.Linear(896,64,bias=False,device=D).weight
    a = torch.nn.Parameter(torch.tensor(0.,device=D))
    b = torch.nn.Parameter(torch.tensor(-1.,device=D))
    params = [w,a,b]
    opt = torch.optim.AdamW(params,lr=.003,betas=(.9,.95),weight_decay=.1)
    rng = random.Random(328)
    losslog = []
    for step in range(1,201):
        safe()
        if (step-1)%8 == 0:
            perm = rng.sample(range(256),256)
        start = (step-1)%8*32
        idx = perm[start:start+32]
        lr = .003*(step/10 if step<=10 else .55+.45*math.cos(math.pi*(step-10)/190))
        opt.param_groups[0]['lr'] = lr
        opt.zero_grad(set_to_none=True)
        u = features(h[idx],w)
        c = rows(u,k[idx])@u.transpose(1,2)
        logits = b + F.softplus(a)*c.square()
        loss = (F.binary_cross_entropy_with_logits(logits,y[idx].float(),reduction='none')*mask[idx]).sum()/(32*4*64)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(params,1.,error_if_nonfinite=True)
        opt.step()
        losslog.append(float(loss.detach()))
    finite(*params)
    return w.detach(), dict(order=order,loss=losslog,a=a.item(),b=b.item(),flips=int(y[mask].sum()))


def event():
    return torch.cuda.Event(enable_timing=True)


@torch.no_grad()
def generate(net,prefix,arm,heads,seed,audit=None):
    total = 10 if arm=='ten' else 8
    cache = {} if arm in ('cache','refresh') else None
    refresh = range(1,24) if arm=='refresh' else ()
    rng = torch.Generator(device=D).manual_seed(seed)
    marks = [(event(),event()) for _ in range(total)]
    torch.cuda.synchronize()
    t0 = time.perf_counter_ns()
    x,sites,changed = canvas(prefix),opens(),None
    trajectory,valid = [],[]
    for r,(beg,end) in zip(range(total,0,-1),marks):
        safe()
        m = sites.size(1)
        n = (m+r-1)//r
        h,z = net.forward(x,sites,changed,cache,refresh)
        if audit is not None:
            rec = []
            refh,ref = net.forward(x,sites,record=rec)
            residual = (torch.cat(rec[0],-1)-cache[0]).abs().max()
            audit.append([float(residual),float((h-refh).abs().max()),float((z-ref).abs().max())])
            del rec,refh,ref
        pred,lp = greedy(z)
        valid.append(torch.isfinite(lp).all())
        beg.record()
        if arm == 'pact':
            idx = pact_sites(lp,sites,n)
        elif arm in ('confidence','ten'):
            idx = lp.argsort(dim=1,descending=True,stable=True)[:,:n]
        else:
            u = features(h,heads[arm.startswith('clean')])
            if arm in ('shuffle','clean_shuffle'):
                u = rows(u,torch.rand((4,m),generator=rng,device=D).argsort(1))
            idx = schur(lp,gram(u),n)
        pick = sites.gather(1,idx)
        changed = pick+128
        x.scatter_(1,changed,pred.gather(1,idx))
        sites = sites.scatter(1,idx,65).sort(1).values[:,:m-n]
        trajectory.append(pick)
        end.record()
    torch.cuda.synchronize()
    ns = time.perf_counter_ns()-t0
    check(bool(torch.stack(valid).all()),'invalid generation')
    selector = sum(a.elapsed_time(b) for a,b in marks)
    path = torch.cat(trajectory,1)
    check(torch.equal(path.sort(1).values,opens()),'commit permutation')
    return dict(ns=ns,selector_ms=selector,pred=x[:,128:].tolist(),picks=path.tolist())


@torch.no_grad()
def diagnostics(net,prefix,heads):
    x = canvas(prefix)
    sites = opens()
    old = []
    h,z = net.forward(x,sites,record=old)
    pred,lp = greedy(z)
    c = gram(features(h,heads[False]))
    trace = []
    ix = schur(lp,c,9,trace)
    fixture = dict(gram=c[0].tolist(),logp=lp[0].tolist(),indices=ix[0].tolist(),
                   diag=[d[0].tolist() for d in trace],pact=pact_sites(lp,sites,9)[0].tolist())
    changed = ix+128
    xx = x.scatter(1,changed,pred.gather(1,ix))
    remaining = sites.scatter(1,ix,65).sort(1).values[:,:56]
    actual = []
    _,ref = net.forward(xx,remaining,record=actual)
    ref = ref.float().log_softmax(-1)
    def drift(z):
        q = z.float().log_softmax(-1)
        return dict(kl=float(((ref-q)*ref.exp()).sum(-1).mean()),
                    flips=int((q.argmax(-1)!=ref.argmax(-1)).sum()),max_logp=float((q-ref).abs().max()))
    def movement(x,y):
        dx = y.float()-x.float()
        idx = changed[...,None].expand(-1,-1,128)
        dx.scatter_(1,idx,0.)
        denom = x.float().scatter(1,idx,0.).norm()
        eig = torch.linalg.eigvalsh((dx.transpose(1,2)@dx).cpu().double()).clamp_min(0)
        return [float(dx.norm()/denom),float(eig[:,-8:].sum()/eig.sum().clamp_min(1e-30))]
    base = {}
    net.forward(x,sites,cache=base,refresh=range(1,24))
    layers = []
    for l in range(24):
        safe()
        data = dict(layer=l,k=movement(old[l][1],actual[l][1]),v=movement(old[l][2],actual[l][2]))
        if l:
            for mode in ('both','freeze_only','rank_only'):
                _,z = net.forward(xx,remaining,changed,{l:base[l]},(l,),mode=mode)
                data[mode] = drift(z)
        layers.append(data)
    _,z = net.forward(xx,remaining,changed,base,range(1,24))
    return dict(layers=layers,combined=drift(z),fixture=fixture)


def experiment():
    check(os.getenv('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1' and os.getenv('CUDA_VISIBLE_DEVICES')=='0'
          and os.getenv('HF_HUB_OFFLINE')=='1' and os.getenv('PYTORCH_CUDA_ALLOC_CONF')=='expandable_segments:True',
          'guard/environment')
    check(digest('inventory.json')=='b027219c6606f55e31eaf349ccd1009e9a32fa6bc8ebf474ef78b83cbaa11b71','data pin')
    torch.manual_seed(328)
    torch.cuda.set_per_process_memory_fraction(.89)
    torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False
    torch.set_num_threads(2)
    gpu = torch.cuda.get_device_name(0)
    check('RTX 3080' in gpu,'GPU')
    print(gpu,torch.__version__,flush=True)
    start = clock()
    net = Trunk()
    inp = torch.tensor([r['prefix'] for r in json.loads(Path('inventory.json').read_text())],device=D)
    print('loaded',clock()-start,flush=True)
    examples = collect(net,inp)
    heads,training = {},{}
    for clean in (True,False):
        heads[clean],log = fit(examples,clean)
        training['clean' if clean else 'schur'] = log
    save_file(dict(clean=heads[True],schur=heads[False],**{f'basis{l}':b[1] for l,b in net.basis.items()}),'fit.safetensors')
    print('fitted',clock()-start,flush=True)
    dev = inp[256:260]
    diag = diagnostics(net,dev,heads)
    audit = []
    for arm in ARMS:
        generate(net,dev,arm,heads,328,audit if arm=='cache' else None)
    for i in (260,264,272,276,280,284,296,300,304,308,312,316):
        generate(net,inp[i:i+4],'cache',heads,328,audit)
    print('dev',clock()-start,'L0 maxima',list(map(max,zip(*audit))),flush=True)
    meta = dict(seed=328,weights=WEIGHTS,tokenizer=TOKENIZER,rev=REV,gpu=gpu,torch=str(torch.__version__),
                training=training,diagnostics=diag,cache_check=audit,fit_sha=digest('fit.safetensors'))
    save('development.json',meta)
    rng = random.Random(328)
    permutation = rng.sample(range(320,576),256)
    out = []
    for i in range(0,256,4):
        group = permutation[i:i+4]
        prefix = inp[group]
        ordering = rng.sample(ARMS,len(ARMS))
        result = {arm:generate(net,prefix,arm,heads,328+i) for arm in ordering}
        out.append(dict(group=group,order=ordering,arms=result))
        if i%32 == 0:
            print('test files',i+4,'elapsed',clock()-start,flush=True)
    # One scoring pass, after all trajectories are immutable.
    data = json.loads(Path('inventory.json').read_text())
    for batch in out:
        for stats in batch['arms'].values():
            stats['correct'] = [sum(a==b for a,b in zip(y,data[i]['target']))
                                for i,y in zip(batch['group'],stats['pred'])]
    meta.update(batches=out,seconds=clock()-start,peak=torch.cuda.max_memory_allocated(),
                reserved=torch.cuda.max_memory_reserved())
    return meta


if __name__ == '__main__':
    result = experiment()
    gc.collect()
    torch.cuda.synchronize()
    torch.cuda.empty_cache()
    result['exit_allocated'] = torch.cuda.memory_allocated()
    save('results.json',result)
    print('allocated at exit, peak, reserved',result['exit_allocated'],result['peak'],result['reserved'],flush=True)
