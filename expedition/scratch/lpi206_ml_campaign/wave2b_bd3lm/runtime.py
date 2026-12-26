import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from torch import nn
def library():
    lib=ctypes.CDLL(str(D/'kernel.so'))
    lib.packed.argtypes=[ctypes.c_void_p]*4+[ctypes.c_int]*4
    lib.packed.restype=None
    return lib
class Linear(nn.Module):
    def __init__(self,c,s,lib):
        super().__init__()
        self.lib=lib
        self.bits=4 if c.dtype==torch.uint8 else 8
        self.n,self.k=c.size(0),c.size(1)*(8//self.bits)
        require(self.n%16==0 and self.k%128==0 and s.shape==(self.n,self.k//(32 if self.bits==4 else 128)),'layout')
        self.c=self.tile(c)
        self.s=self.tile(s)
    def tile(self,t):
        return t.view(self.n//16,16,-1).transpose(1,2).contiguous()
    def forward(self,x):
        require(x.size(-1)==self.k and x.dtype==torch.float32 and x.device.type=='cpu','activation')
        a=x.reshape(-1,self.k).contiguous()
        y=torch.empty(len(a),self.n,dtype=torch.float32)
        self.lib.packed(a.data_ptr(),self.c.data_ptr(),self.s.data_ptr(),y.data_ptr(),len(a),self.n,self.k,self.bits)
        return y.view(*x.shape[:-1],self.n)
class Gather(nn.Module):
    def __init__(self,head):
        super().__init__()
        self.head=head
    def forward(self,ids):
        b,r=ids.flatten()//16,ids.flatten()%16
        return unpack(self.head.c[b,:,r],self.head.s[b,:,r]).view(*ids.shape,-1)
def load(arm,packed=False):
    if arm=='FP32':
        return ref()
    if arm=='BF16':
        return ref(torch.bfloat16)
    cfg=A2DQwen3Config.from_pretrained(M,attn_implementation='sdpa')
    with transformers.modeling_utils.no_init_weights():
        m=A2DQwen3LMHeadModel(cfg)
    m.tie_weights()
    data=load_file(quant_path(arm))
    require(set(dict(m.named_parameters()))=={k for k in data if not k.endswith('.scale')},'parameter names')
    lib=library() if packed else None
    for n,p in list(m.named_parameters()):
        if p.ndim==1:
            p.data.copy_(data[n])
        elif packed:
            layer=Linear(data[n],data[n+'.scale'],lib)
            if n=='model.embed_tokens.weight':
                m.lm_head=layer
                m.model.embed_tokens=Gather(layer)
            else:
                m.set_submodule(n.removesuffix('.weight'),layer)
        else:
            for start in range(0,len(p),2048):
                r=slice(start,start+2048)
                w=unpack(data[n][r],data[n+'.scale'][r])
                if arm=='H128-PCWSC-VB' and data[n].dtype==torch.uint8:
                    w=hadamard(w)
                p.data[r].copy_(w)
    if packed:
        require(sum(isinstance(t,Linear) for t in m.modules())==197 and all(p.ndim==1 for p in m.parameters()),'packed model layer count')
    return m.eval()
def eval_kl(m,arm):
    sets={'short':read('suite.json')['held'],'long':[(r['prompt'],r['gold'],None) for r in read('long.json')]}
    rows=[]
    for suite,items in sets.items():
        for i,(s,g,_) in enumerate(items):
            answer=tok.encode(g)+[eos]
            context=prompt(s)
            indices=torch.randperm(len(answer),generator=torch.Generator().manual_seed((3100 if suite=='short' else 4100)+i))
            path=W/f'eval_{suite}_{i}.safetensors'
            scores={} if arm=='FP32' else load_file(path)
            for t in (.2,.5,.8):
                x=torch.tensor(context+answer)
                pos=indices[:max(1,round(len(answer)*t))].sort().values+len(context)
                x[pos]=mask
                z=forward(m,x,pos).float()
                if arm=='FP32':
                    scores[str(t)]=z.contiguous()
                else:
                    k=kl(scores[str(t)],z)
                    rows.append(dict(suite=suite,i=i,rate=t,positions=pos.tolist(),kl=k.tolist()))
            if arm=='FP32':
                save_file(scores,path)
        print(arm,suite,'done',flush=True)
    if rows:
        dump('kl_'+arm+'.json',rows)
        print({str(t):statistics.fmean(k for r in rows if r['rate']==t for k in r['kl']) for t in (.2,.5,.8)},flush=True)
def measure(m,arm,packed):
    import gc
    gc.collect()
    x=torch.tensor(prompt(read('suite.json')['cal'][0][0])+[mask]*64)
    pos=torch.arange(len(x)-64,len(x))
    forward(m,x,pos)
    times=[]
    for _ in range(5):
        start=time.perf_counter()
        z=forward(m,x,pos)
        times.append(time.perf_counter()-start)
    result=dict(seconds=times,median=statistics.median(times),rss_kib=rss(),seq=len(x),predictions=64)
    mode='packed' if packed else 'expanded' if arm not in ('FP32','BF16') else 'native'
    if arm=='PCWSC-VB':
        if packed:
            z0=load_file(W/'parity.safetensors')['z']
            result.update(kl=float(kl(z0,z).mean()),matches=int((z0.argmax(-1)==z.argmax(-1)).sum()),max_abs=float((z0-z).abs().max()))
        else:
            save_file({'z':z.contiguous()},W/'parity.safetensors')
    dump('timing_'+arm+'_'+mode+'.json',result)
    print(result,flush=True)
def decode(m,context,sampler,i,replay=None):
    x=torch.tensor(context)[None]
    generated=0
    nfe=0
    schedules=[]
    traces=[]
    rng=torch.Generator().manual_seed(2102+i)
    finished=False
    start=time.perf_counter()
    while generated<64 and not finished:
        if replay is not None and len(schedules)>=len(replay):
            break
        prefix=x.size(1)
        room=min(32-prefix%32,64-generated)
        a,p=staircase(x)
        past=m(x,attention_mask=a,position_ids=p,use_cache=True,logits_to_keep=1).past_key_values
        nfe+=1
        block=torch.full((1,room),mask,dtype=torch.long)
        x=torch.cat((x,block),dim=1)
        a,p=staircase(x)
        a,p=a[:,:,prefix:,:],p[:,prefix:]
        last=torch.full((room,),-1)
        prev=torch.zeros(room,dtype=torch.bool)
        counts=[]
        for step in range(room if replay is None else len(replay[len(schedules)])):
            active=(block[0]==mask).nonzero().flatten()
            if not len(active):
                break
            z=m(block,attention_mask=a,position_ids=p,past_key_values=copy.deepcopy(past),use_cache=False).logits[0,active].float()
            nfe+=1
            probs=z.softmax(-1)
            top,ids=probs.max(-1)
            if sampler=='stock':
                chosen=top.topk(1).indices
            elif sampler=='random':
                quota=min(len(active),replay[len(schedules)][step])
                chosen=torch.randperm(len(active),generator=rng)[:quota]
            else:
                entropy=-(probs*probs.clamp_min(1e-30).log()).sum(-1)/torch.log(torch.tensor(probs.size(-1)))
                probs.scatter_(1,ids[:,None],0.)
                margin=top-probs.amax(-1)
                ok=(top>=.60)&(margin>=.45)&(entropy<=.10)
                commit=((top>=.90)&(margin>=.80)) | (ok & prev[active] & (last[active]==ids))
                prev[active]=ok
                last[active]=ids
                if not commit.any():
                    commit[top.argmax()]=True
                chosen=commit.nonzero().flatten()
            block[0,active[chosen]]=ids[chosen]
            counts.append(len(chosen))
            traces.append(dict(block=len(schedules),step=step,positions=active[chosen].tolist(),tokens=ids[chosen].tolist()))
            if replay is None and (block==eos).any():
                finished=True
                break
        x[:,prefix:]=block
        schedules.append(counts)
        generated+=room
    elapsed=time.perf_counter()-start
    ids=x[0,len(context):].tolist()
    visible=ids[:ids.index(eos)] if eos in ids else ids
    visible=[v for v in visible if v not in tok.all_special_ids]
    return dict(ids=ids,visible=visible,text=tok.decode(visible,skip_special_tokens=True).strip(),seconds=elapsed,nfe=nfe,schedules=schedules,traces=traces,pad=ids.count(pad),mask=ids.count(mask),slots=len(ids))
def generation(m,arm,packed,sampler):
    cases=read('data.json')['tasks']
    tag=arm+('_packed' if packed else '_expanded')+'_'+sampler
    path=D/('gen_'+tag+'.jsonl')
    existing=[json.loads(l) for l in path.read_text().splitlines()] if path.exists() else []
    replay=[json.loads(l) for l in (D/'gen_PCWSC-VB_packed_pact.jsonl').read_text().splitlines()] if sampler=='random' else None
    require(replay is None or len(replay)==10,'replay complete')
    with path.open('a') as f:
        for i in range(len(existing),len(cases)):
            r=decode(m,prompt(cases[i]['prompt']),sampler,i,None if replay is None else replay[i]['schedules'])
            r.update(i=i,rss_kib=rss())
            print(json.dumps(r,allow_nan=False),file=f,flush=True)
            print(tag,i,r['seconds'],r['nfe'],repr(r['text']),flush=True)
if __name__=='__main__':
    with torch.inference_mode():
        mode,arm=sys.argv[1:3]
        packed='packed' in sys.argv[3:]
        m=load(arm,packed)
        if mode=='kl':
            eval_kl(m,arm)
        elif mode=='time':
            measure(m,arm,packed)
        elif mode=='gen':
            generation(m,arm,packed,sys.argv[3])
        else:
            raise ValueError(mode)
