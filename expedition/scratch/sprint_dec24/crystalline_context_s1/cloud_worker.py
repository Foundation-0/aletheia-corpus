"""Single-look L40S worker. Run only as a child of the independent NVML monitor."""
import gc
import hashlib
import json
import os
from pathlib import Path
import random
import sys
import time
import traceback

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from gates import ALL, ARMS, quality, require
from cloud_record import OUT, PRIOR, save, sha, XET, WEIGHT_SHA
from partition_and_nulls import (PROTECTED, partition_channels, permute_and_slice_ffn_torch,
                                 verify_geometry, make_swapped_window_pairs, SEED)
import torch
import triton
from torch.nn import functional as F
from safetensors import safe_open
from safetensors.torch import save as serialize
from cloud_math import V5, NAMES, CLIP, digest, block, norm, weight, auxiliary, rotary, w4, unpack, move
from packed import project, activate, features

clock=time.monotonic
groups=((0,1,2),(3,),(4,5),(6,))


def sync():
    torch.cuda.synchronize()
    while Path('PAUSE').exists():
        time.sleep(.01)


def valid(x):
    require(bool(x.isfinite().all()),'nonfinite tensor')
    return x


def merged(ops):
    return [(torch.cat([ops[j][0] for j in g],1).view(torch.uint32),
             torch.cat([ops[j][1] for j in g],1)) for g in groups]


def dense(ops):
    return [torch.cat([unpack(ops[j]) for j in g]) for g in groups]


def relative(x,y):
    return float((x.float()-y.float()).norm()/y.float().norm().clamp_min(1.e-12))


def calibrate(f,l,x,aux,ref,meta):
    full,raw,inputs=[],[],[]
    def linear(i,a):
        sync()
        w=weight(f,f'layers.{l}.'+NAMES[i],'cuda')
        op,info=w4(w,a)
        full.append(op)
        raw.append(w)
        inputs.append(a)
        meta['full'].append(info)
        return F.linear(a,w)
    x=block(x,aux,rotary('cuda'),linear)
    meta['matches_v5']=sum((info['packed'],info['scale'])==ref[7*l+i] for i,info in enumerate(meta['full']))
    if l in PROTECTED:
        compact=full
    else:
        scores=inputs[6].float().square().mean(0)*raw[6].float().square().sum(0)
        part=partition_channels(valid(scores).tolist())
        kept=part['kept']
        meta.update(kept=kept,scores=scores.tolist())
        weights=permute_and_slice_ffn_torch(*raw[4:],kept)
        compact=full[:4]
        for w,a in zip(weights,[inputs[4],inputs[5],inputs[6][:,kept]]):
            sync()
            op,info=w4(w,a)
            compact.append(op)
            meta['refit'].append(info)
    # Check direct packed GEMV and GEMM before any held-out scoring.
    errors=[]
    for op,mat in zip(merged(compact),dense(compact)):
        a=inputs[0] if mat.shape[1]==1536 else inputs[6][:,:mat.shape[1]].contiguous()
        r=a[:64].float()@mat.float().T
        errors.append([relative(project(a[:b],op,True),r[:b]) for b in (1,2,8,32,64)])
    require(max(map(max,errors))<.001,'packed projection mismatch')
    meta['errors']=errors
    return valid(x),full,compact


def pre_ffn(x,aux,t,rope,linear,protected):
    ln1,ln2,bias=aux
    x=x.float() if protected else x.half()
    qkv=linear(0,norm(x,ln1)).split((1536,256,256),1)
    c,s=(v[:t].to(x.dtype) for v in rope)
    def head(i):
        v=(qkv[i]+bias[i]).view(-1,t,12 if i==0 else 2,128).transpose(1,2)
        if i!=2:
            v=v*c+torch.cat((-v[...,64:],v[...,:64]),-1)*s
        return v if i==0 else v.repeat_interleave(6,dim=1)
    a=F.scaled_dot_product_attention(head(0),head(1),head(2),is_causal=True)
    x=x+linear(1,a.transpose(1,2).reshape(-1,1536))
    return x,norm(x,ln2)


def plain(gu):
    gate,up=gu.chunk(2,1)
    return F.silu(gate)*up


def teacher(cache,aux,full,compact,protected,meta):
    ws=dense(full)
    compact_gu=None if protected else torch.cat([unpack(w) for w in compact[4:6]])
    def linear(i,a):
        if protected:
            # PyTorch 2.6 lacks mm(out_dtype=...). Preserve W4A16 operands and FP32 output.
            return F.linear(a.half().float(),ws[i].float())
        return F.linear(a.half(),ws[i])
    rope=rotary('cuda')
    out=[]
    if not protected:
        h=torch.empty((32768,6400),dtype=torch.half,device='cuda')
        target=h.new_empty((32768,1536))
        hist=h.new_empty((32768,256),dtype=torch.float32)
        ones=hist.new_ones(6400)
    for offset,chunk in enumerate(cache.split(2048)):
        sync()
        x,a=pre_ffn(chunk.cuda(),aux,128,rope,linear,protected)
        y=linear(3,plain(linear(2,a)))
        out.append(valid(x+y).cpu())
        if not protected:
            sl=slice(offset*2048,(offset+1)*2048)
            gu=F.linear(a,compact_gu)
            hidden,z,prev=features(gu,128,ones)
            if offset==0:
                # Independent recurrence check across 16 windows and every position.
                state=z.new_zeros((16,256))
                err=[]
                for r,v in zip(prev.view(16,128,256).unbind(1),z.view(16,128,256).unbind(1)):
                    err.append((state-r).abs().max())
                    state=.875*state+.125*v
                meta['ema_max']=float(torch.stack(err).max())
                meta['swi_rel']=relative(hidden,plain(gu))
                require(meta['ema_max']<1e-5 and meta['swi_rel']<.001,'SwiGLU or EMA')
            h[sl],hist[sl],target[sl]=hidden,prev,y
    return torch.cat(out),None if protected else (valid(h),valid(hist),valid(target))


def fit(train,down,order,swap,meta):
    h,history,target=train
    h=h.view(256,128,6400)
    target=target.view(256,128,1536)
    history=history.view(256,128,256)
    q0=torch.empty((32,256),device='cuda').uniform_(-1/16,1/16)
    params={}
    for arm in ARMS:
        gain=torch.ones(6400,device='cuda',requires_grad=True)
        p=torch.zeros((256,32),device='cuda',requires_grad=True)
        q=q0.clone().requires_grad_()
        opt=torch.optim.AdamW([gain,p,q],lr=.003,fused=True)
        losses=[]
        for step in range(128):
            if step%8==0:
                sync()
            i=order[2*step:2*step+2]
            a=h[i].flatten(0,1).float()
            y=target[i].flatten(0,1).float()
            z=a[:,6144:]
            src=z if arm==ARMS[1] else history[swap[i] if arm==ARMS[2] else i].flatten(0,1)
            ctx=z*(1+torch.tanh((src@q.T)@p.T))
            pred=F.linear(torch.cat([a[:,:6144],ctx],1)*gain,down)
            loss=((pred-y).square().sum(1)/y.square().sum(1).clamp_min(1e-12)).mean()
            opt.zero_grad(set_to_none=True)
            loss.backward()
            opt.step()
            losses.append(loss.detach())
        params[arm]=tuple(valid(v.detach()).cpu() for v in (gain,p,q))
        meta['fit'][arm]=dict(losses=valid(torch.stack(losses)).tolist(),
                              hashes=[digest(v) for v in params[arm]],init_q=digest(q0))
    return params


def prepare(f,emb,wiki,d):
    ref=V5
    cal=emb[torch.tensor(wiki['cal_tokens'][:-1],device='cuda')]
    cache=emb[torch.tensor(wiki['fit_tokens'][:-1],device='cuda')].cpu()
    d['order']=list(range(256))
    random.Random(SEED).shuffle(d['order'])
    d['swap']=make_swapped_window_pairs(256,seed=SEED)
    order,swap=(torch.tensor(d[k],device='cuda') for k in ('order','swap'))
    layers=[]
    for l in range(28):
        start=clock()
        meta=dict(l=l,full=[],refit=[],fit={},cache=digest(cache))
        aux=auxiliary(f,l)
        cal,full,compact=calibrate(f,l,cal,aux,ref,meta)
        cache,train=teacher(cache,aux,full,compact,l in PROTECTED,meta)
        params={} if train is None else fit(train,unpack(compact[6]).float(),order,swap,meta)
        layers.append((move(aux,'cpu'),move(merged(full),'cpu'),move(merged(compact),'cpu'),params))
        del full,compact,train
        sync()
        torch.cuda.empty_cache()
        meta['seconds']=clock()-start
        # Keep each completed fit independently loadable, including its exact partition.
        tensors={f'{arm}.{k}':v for arm,row in params.items() for k,v in zip(('gain','p','q'),row)}
        tensors['rng']=torch.cuda.get_rng_state()
        ckpt=serialize(tensors,metadata={'layer':json.dumps(meta,allow_nan=False),
                       'weight':d['weight_sha256'],'seed':str(SEED)})
        name=f'layer_{l:02d}.safetensors'
        (OUT/'ckpt'/name).write_bytes(ckpt)
        meta['checkpoint']=hashlib.sha256(ckpt).hexdigest()
        d['layers'].append(meta)
        print('layer',l,'V5 matches',meta['matches_v5'],'s',round(meta['seconds'],2),
              'peak MiB',round(torch.cuda.max_memory_allocated()/2**20))
    return layers


def score(arm,layers,emb,ln,inputs,targets):
    x=emb[inputs]
    rope=rotary('cuda')
    for l,(aux,full,compact,params) in enumerate(layers):
        protected=l in PROTECTED
        aux,ops=move((aux,full if arm=='full' else compact),'cuda')
        gate=None if protected or arm=='full' else move(params[arm],'cuda')
        def linear(i,a):
            return project(a,ops[i],protected)
        out=torch.empty_like(x,dtype=torch.float32 if protected else torch.half)
        for j in range(0,len(x),4096):
            sync()
            a,b=pre_ffn(x[j:j+4096],aux,256,rope,linear,protected)
            gu=linear(2,b)
            hidden=plain(gu) if gate is None else activate(gu,256,gate,arm)
            out[j:j+4096]=a+linear(3,hidden)
        x=valid(out)
        del a,b,gu,hidden,ops
        if l%7==6:
            print('scoring',arm,l+1,flush=True)
    result=[]
    for a,y in zip(x.split(512),targets.split(512)):
        sync()
        logits=F.linear(norm(a,ln),emb)
        result.append(F.cross_entropy(logits.float(),y,reduction='none').double())
    return valid(torch.cat(result)).view(604,256).mean(1).tolist()


def run(d):
    manifest=json.loads(Path('manifest_b.json').read_bytes())
    wiki=manifest['wikitext2']
    require(manifest['seed']==SEED==328,'seed')
    path=Path(os.environ['MODEL_FILE'])
    d['weight_sha256']=sha(path)
    d['weight_blob']=manifest['model']['weight_blob']
    require(d['weight_blob']==XET and d['weight_sha256']==WEIGHT_SHA,'weight digest')
    with safe_open(str(path),framework='pt',device='cpu') as f:
        emb=weight(f,'embed_tokens','cuda')
        ln=weight(f,'norm','cuda')
        layers=prepare(f,emb,wiki,d)
    d['stage']='quality'
    save(Path('worker.json'),d)
    docs=torch.tensor([row['tokens'] for row in manifest['c4']['docs_b']],device='cuda')
    test=torch.tensor(wiki['test_tokens'],device='cuda')
    inputs=torch.cat((docs[:,:-1].flatten(),test[:-1]))
    targets=torch.cat((docs[:,1:].flatten(),test[1:]))
    for arm in ALL:
        start=clock()
        d['nll'][arm]=score(arm,layers,emb,ln,inputs,targets)
        d['score_s'][arm]=clock()-start
        print('completed',arm,d['score_s'][arm])
        save(Path('worker.json'),d)
        torch.cuda.empty_cache()
    d['quality']=quality(d['nll'],PRIOR)
    print('quality',json.dumps(d['quality']))
    if not d['quality']['passed']:
        d['stage']='KILL_QUALITY'
        return
    d['stage']='fidelity'
    save(Path('worker.json'),d)
    from cloud_decode import evaluate
    evaluate(layers,emb,ln,docs,d,sync)


def main():
    require(os.getenv('CLOUD_NVML_ACTIVE')=='1' and Path('live.bin').stat().st_size==8,'guard')
    d=dict(lr=.003,steps=128,stage='fit',seed=SEED,geometry=verify_geometry(),protected=PROTECTED,clip=CLIP,
           torch=str(torch.__version__),cuda=torch.version.cuda,triton=triton.__version__,
           layers=[],nll={},score_s={},fidelity=None,timing=None)
    try:
        torch.set_num_threads(3)
        torch.backends.cuda.matmul.allow_tf32=False
        torch.backends.cuda.matmul.allow_fp16_reduced_precision_reduction=False
        torch.cuda.set_device(0)
        torch.manual_seed(SEED)
        d['device']=torch.cuda.get_device_name()
        require('L40S' in d['device'] and torch.cuda.get_device_capability()==(8,9),'device')
        print(d['device'],d['torch'],d['triton'])
        with torch.cuda.stream(torch.cuda.Stream()):
            run(d)
    except Exception as exc:
        d['error']=traceback.format_exc()
        traceback.clear_frames(exc.__traceback__)
        raise
    finally:
        torch.cuda.synchronize()
        gc.collect()
        if hasattr(torch._C,'_cuda_clearCublasWorkspaces'):
            torch._C._cuda_clearCublasWorkspaces()
        torch.cuda.empty_cache()
        d.update(peak=torch.cuda.max_memory_allocated(),reserved=torch.cuda.max_memory_reserved(),
                 allocated_exit=torch.cuda.memory_allocated())
        print(d['stage'],'exit bytes',d['allocated_exit'],'peak MiB',d['peak']/2**20)
        save(Path('worker.json'),d)
        require(d['allocated_exit']==0 and d['peak']<=7680*2**20,'CUDA cleanup/peak')


if __name__=='__main__':
    main()
