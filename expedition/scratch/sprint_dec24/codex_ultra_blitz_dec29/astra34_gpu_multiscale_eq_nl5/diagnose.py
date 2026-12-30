"""Frozen ASTRA-32 tapes. Teacher force *both* executions on the original decoded bytes."""
import csv, gc, hashlib, json, os, sys, time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import numpy as np
import torch
from torch.nn import functional as F
from models import require,digest
from inference import load,tensor
from decode import prompts
from stimuli import pin
from precision import tile_64

SRC=Path('../astra32_gpu_eq_window_nl4')
def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def fix(net,mode):
    if mode=='split_qkv_no_reduction':
        return tile_64(net,['qkv'])
    if mode=='split_down_qkv':
        return tile_64(net,['down','qkv'])
    if mode=='split_down':
        return tile_64(net,['down'])
    for name,layer in net.named_modules():
        if not isinstance(layer,torch.nn.Linear):
            continue
        op=name.split('.')[-1]
        if mode=='fp32_'+op or mode=='fp32_all':
            def fp(x,m=layer):
                with torch.autocast('cuda',enabled=False):
                    return F.linear(x.float(),m.weight,m.bias)
            layer.forward=fp
        if mode=='split_'+op or mode=='split_all':
            def split(x,fn=layer.forward):
                return torch.cat([fn(y) for y in x.split(64)],0) if x.shape[:2]==(128,1) else fn(x)
            layer.forward=split

def stats(a,b):
    return [int((a!=b).sum()),float((a.float()-b.float()).abs().max())]

def probes(net,cache,ids):
    # Same 128 rows and same 8191 state. Compare each individual affine map
    # with its *input* held fixed across 128, 64 and 4*8223 matrix heights.
    rec={}
    hooks=[]
    def watch(name):
        def hook(mod,args,out):
            rec[name]=(args[0],out)
        return hook
    for name,m in net.named_modules():
        if isinstance(m,(torch.nn.Linear,torch.nn.LayerNorm)):
            hooks.append(m.register_forward_hook(watch(name)))
    def step(b):
        rec.clear()
        net.head(net(ids[:b,-1:],[(z[:b].clone(),) for z, in cache],8191))
        return rec.copy()
    a,b=step(128),step(64)
    for h in hooks:
        h.remove()
    report={}
    for name,(x,y) in a.items():
        m=net.get_submodule(name)
        small=torch.cat([m(v) for v in x.split(64)])
        bulk=m(x.repeat(257,1,1)[:4*8223].reshape(4,8223,-1)).reshape(-1,y.size(-1))[:128,None]
        row=dict(input64=stats(x[:64],b[name][0]),output64=stats(y[:64],b[name][1]),
                 same64=stats(y,small),same_bulk=stats(y,bulk),small_bulk=stats(small,bulk))
        if isinstance(m,torch.nn.Linear):
            with torch.autocast('cuda',enabled=False):
                z=F.linear(x.bfloat16().float(),m.weight.bfloat16().float())
                bias=m.bias.bfloat16()
                fused=(z+bias).bfloat16()
                separate=z.bfloat16()+bias
                row.update(fused128=stats(y,fused),unfused128=stats(y,separate),
                           fused64=stats(small,fused),unfused64=stats(small,separate))
        report[name]=row
    print('shape probe',[(k,r['same64'],r['same_bulk'],r.get('fused128'),r.get('unfused128')) for k,r in report.items() if r['same64'][0] or r['same_bulk'][0]])
    return report

def single(seed,plan,mode,pins):
    net,_,src=load(seed,'C',plan)
    fix(net,mode)
    raw=SRC/f'raw/D{seed}.json'
    old=json.loads(raw.read_bytes())
    test=prompts(seed,plan)
    ids=tensor(test[:128])
    cache=net.allocate(128,8223)
    with torch.autocast('cuda',dtype=torch.bfloat16):
        for start in range(0,128,4):
            net(ids[start:start+4,:-1],[(z[start:start+4],) for z, in cache])
        probe=probes(net,cache,ids) if mode in ('baseline','split_down_qkv','split_down','no_splitk') else {}
        rows=[]
        for c in sorted((c for c in old['cells'] if c['arm']=='C+G-NL4'),key=lambda r:r['batch']):
            b=c['batch']
            require(pin(test[:b])==c['prefix'],'input')
            oldstream=np.frombuffer(bytes.fromhex(c['stream']),dtype='u1').reshape(b,96)
            oldbulk=np.frombuffer(bytes.fromhex(c['bulk']),dtype='u1').reshape(b,96)
            feed=torch.cat((ids[:b],tensor(oldstream[:,:31].copy())),1)
            state=[(z[:b].clone(),) for z, in cache]
            trace=[]
            def capture(layer,args,y):
                trace.append((args[0].clone(),y.clone()))
            if b==128 and mode in ('split_down','split_down_qkv','no_splitk'):
                hook=net.layers[0].down.register_forward_hook(capture)
            online=torch.cat([net.head(net(feed[:,j:j+1],state,j)) for j in range(8191,8223)],1).float()
            if trace:
                hook.remove()
            bulk=torch.cat([net.head(net(part)[:,-32:]) for part in feed.split(4)]).float()
            mask=oldstream[:,32:64]!=0
            u,v=[z.argmax(-1).byte().cpu().numpy() for z in (online,bulk)]
            for pred in [u,v]:
                pred[mask]=oldstream[:,32:64][mask]
            if mode=='baseline':
                require(np.array_equal(u,oldstream[:,:32]) and np.array_equal(v,oldbulk[:,:32]),'historical reproduction')
            delta=(online-bulk).abs().amax(-1).cpu().numpy()
            hits=[[int(i),int(j),int(u[i,j]),int(v[i,j])] for i,j in zip(*np.nonzero(u!=v))]
            matched=[]
            if b==128:
                for p in pins:
                    i,j=int(p['row']),int(p['step'])
                    require(pin(test[i])==p['prompt'] and not mask[i,j],'pinned prompt')
                    matched.append([i,j,int(u[i,j]),int(v[i,j]),float(delta[i,j])])
            evidence=[]
            if trace:
                # Replay the identical pre-down activations at every historical failure.
                # Block zero has no dependence on the other blocks or cached decisions.
                m=net.layers[0].down
                for i,j,*_ in matched:
                    x,selected=trace[j]
                    default=F.linear(x,m.weight,m.bias)
                    half=torch.cat([F.linear(v,m.weight,m.bias) for v in x.split(64)])
                    wide=F.linear(x.repeat(257,1,1)[:32892].reshape(4,8223,-1),m.weight,m.bias).reshape(-1,1,256)
                    evidence.append(dict(row=i,step=j,default64=stats(default[i],half[i]),
                                         default_bulk=stats(default[i],wide[i]),selected_bulk=stats(selected[i],wide[i])))
            rows.append(dict(batch=b,interventions=evidence,prefix=c['prefix'],diffs=hits,pinned=matched,copies=int(mask.sum()),
                             max_abs=float(delta.max()),max_dense=float(delta[~mask].max()),
                             online=u.tobytes().hex(),bulk=v.tobytes().hex()))
    require(digest(net)==src['core'],'drift')
    print(seed,mode,[(r['batch'],r['max_abs'],len(r['diffs'])) for r in rows],matched,flush=True)
    return dict(seed=seed,source=src['core'],archive=sha(raw),cells=rows,probe=probe)

@torch.no_grad()
def run(mode):
    require(os.environ.get('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1' and os.environ.get('ALETHEIA_RESOURCE_GUARD_LOCK'),'lock')
    plan=json.loads((SRC/'PREREGISTRATION.json').read_bytes())
    with (SRC/'SERVING_DIFFERENCES.csv').open() as f:
        pins=list(csv.DictReader(f))
    torch.cuda.set_per_process_memory_fraction(.8)
    torch.backends.cuda.matmul.allow_tf32=False
    torch.backends.cudnn.allow_tf32=False
    if mode in ('no_reduction','split_qkv_no_reduction'):
        torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction=False
    if mode=='no_splitk':
        torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction=(False,False)
    result=dict(mode=mode,splitk=torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction_split_k,tf32=torch.backends.cuda.matmul.allow_tf32,
            reduced=torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction,
            workspace=os.getenv('CUBLAS_WORKSPACE_CONFIG'),guard=True,started=time.time_ns(),torch=str(torch.__version__),
            runs=[single(seed,plan,mode,[p for p in pins if int(p['seed'])==seed]) for seed in plan['seeds']])
    return result

if __name__=='__main__':
    mode=sys.argv[1]
    try:
        out=run(mode)
    finally:
        gc.collect()
        torch.cuda.synchronize()
        torch.cuda.empty_cache()
        live=torch.cuda.memory_allocated()
        print('cleanup',live)
        require(live==0,'live allocations')
    out.update(cleanup=live,ended=time.time_ns(),peak=torch.cuda.max_memory_allocated())
    Path(f'diag/{mode}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
