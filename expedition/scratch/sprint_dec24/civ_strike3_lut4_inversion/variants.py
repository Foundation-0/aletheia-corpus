import math,time,torch
from torch import nn
import lut4 as lut
import torch.nn.functional as F

class Projection(nn.Module):
    def __init__(self,layer,d,code,scales,kind,rt):
        super().__init__()
        self.in_features,self.out_features=layer.in_features,layer.out_features
        self.weight=layer.weight
        self.code,self.options,self.kind,self.d,self.rt=code,scales,kind,d,rt
        self.live=False
        self.select(next(iter(scales)))
    def select(self,key):
        self.s=self.options[key]
        self.affine=key=='V'
    def dense(self,dtype):
        if self.affine:
            scale,shift=self.s
            z=self.raw(torch.ones_like(scale),torch.float32).view(-1,64)
            return (z*scale.view(-1,1)+shift.view(-1,1)).view(self.out_features,-1).to(dtype)
        return self.raw(self.s,dtype)
    def raw(self,s,dtype):
        if self.kind in ('L','U'): return lut.native(self.code,s,self.d,dtype,self.kind=='U')
        a,b=self.code
        return self.rt.decode_block(a,s,b,2,True,dtype)*self.d
    def forward(self,x):
        if self.live and self.kind=='L':
            return lut.fused(x,self.d,self.code,self.s)
        return F.linear(x,self.dense(x.dtype))

def source(tag,ev):
    if tag=='spark':
        h=ev.source()
        def get(name):
            key='model.'+name+'.weight'
            return h[key].get_tensor(key)
        return get
    return lambda k:ev.load(k.replace('model.','model.language_model.',1)+'.weight')

def diagonal(name,k,tag,signed,offset):
    if not signed: return torch.ones(k,dtype=torch.int8,device='cuda')
    if tag=='spark':
        _,i,proj=name.split('.',2)
        j=['self_attn.q_k_v_proj','self_attn.out_proj','mlp.gate_proj','mlp.up_proj','mlp.down_proj'].index(proj)
        offset=int(i)*17+j
    return lut.signs(k,20261226+offset)

def stats(x,w,wh,y):
    delta=wh-w
    e=x@delta.T
    return torch.stack([w.square().sum(),delta.square().sum(),y.square().sum(),e.square().sum(),(e*y).sum()])

def prepare(name,layer,w,d,kind,tag,rt,keys,h,acts,signed):
    n,k=w.shape
    z=((w*d).view(-1,64)@h).view(n,k)
    g=z.view(-1,64)
    if kind=='I':
        if not signed:
            a,b,s=layer.data,layer.aux,layer.scales
        else:
            from fused_tfp6_ih4_beam import fused_tfp6_ih4_encode
            s=g.square().mean(1,True).sqrt().half().view(n,-1)
            a,b=fused_tfp6_ih4_encode(g/(s.view(-1,1).float().clamp_min(1e-8)*.052),beam_w=8,backend='triton')
            a,b=a.view(n,-1),b.view(n,-1)
        code=(a,b)
        c=rt.decode_block(a,torch.ones_like(s),b,2,False,torch.float32).view(-1,64)
    elif kind=='U':
        s=g.square().mean(1,True).sqrt().half().view(n,-1)
        ix=(g/(.335*s.float().view(-1,1).clamp_min(1e-8))).floor().add_(8).clamp_(0,15).byte()
        code=(ix[:,::2]|(ix[:,1::2]<<4)).view(n,-1).contiguous()
        c=(ix.float()*2-15)*.1675
    else:
        code,s=lut.encode(z,3 if '3' in keys else 0,'X' in keys)
        levels=torch.tensor(lut.S63,device='cuda')
        if len(keys)>1: c=lut.unpack(code,torch.ones_like(s),levels).view(-1,64)
    options={}
    if len(keys)>1:
        cross=(g*c).sum(1)
        sig=g.square().sum(1)
        norm=c.square().sum(1)
        options=dict(R=s,L=cross/norm,M=(sig/norm).sqrt(),G=sig/cross.clamp_min(1e-20),A=g.abs().amax(1)/c.abs().amax(1))
        options={key:options[key].view(n,-1).half() for key in keys if key!='V'}
    else: options={keys:s}
    obj=Projection(layer,d,code,options,kind,rt)
    if 'V' in keys:
        # Diagnostic only, two unrestricted FP32 coefficients per native block.
        u=obj.raw(torch.ones_like(s),torch.float32).view(-1,64)
        vu,mu=torch.var_mean(u,dim=1,correction=0)
        vw,mw=torch.var_mean(w.view(-1,64),dim=1,correction=0)
        alpha=(vw/vu.clamp_min(1.e-20)).sqrt()
        options['V']=(alpha.view(n,-1), (mw-alpha*mu).view(n,-1))
    results={}
    if acts:
        x=acts[name].float().cuda()
        y=x@w.T
        for key in keys:
            obj.select(key)
            wh=obj.dense(torch.float32)
            row=stats(x,w,wh,y)
            if kind=='L' and key in ('R','3','X'):
                # Outer-level saturation (separate from interior rounding).
                limit=(obj.s.float().reshape(-1,1)*lut.POS[-1]).half().float()
                clip=g.clamp(-limit,limit)-g
                ce=x@((clip@h).view(n,k)*d).T
                dc=(wh-w).view(-1,64).sum(1)*.125
                diag=torch.stack([(clip!=0).float().sum(),clip.square().sum(),ce.square().sum(),
                                  dc.square().sum(),torch.full((),g.numel(),device=w.device)])
                row=torch.cat([row,diag])
            results[key]=row
    return obj,results

def build(m,pair,keys,tag,ev,rt,tmp):
    get=source(tag,ev)
    acts=torch.load(tmp/(tag+'.acts'),weights_only=True) if tag!='qwen' else {}
    h=lut.had()
    mats={k:{} for k in keys}
    start=time.monotonic()
    count=0
    names=[name for name,layer in m.named_modules() if isinstance(layer,rt.PackedLinear) and layer.kind==2]
    for name in names:
        layer=m.get_submodule(name)
        d=diagonal(name,layer.in_features,tag,pair[0]=='D',count)
        obj,results=prepare(name,layer,get(name).cuda().float(),d,pair[1],tag,rt,keys,h,acts,pair[0]=='D')
        parent,_,attr=name.rpartition('.')
        setattr(m.get_submodule(parent),attr,obj)
        for key,row in results.items(): mats[key][name]=row
        count+=1
        if count%60==0: print(pair,keys,count,round(time.monotonic()-start,1))
    if count!={'gemma':343,'spark':180,'qwen':200}[tag]: raise ValueError(count)
    out={}
    for key,data in mats.items():
        if not data: continue
        raw=torch.stack(list(data.values())).double().cpu()
        a,b,y,e,ey,*extra=raw.sum(0).tolist()
        tail={}
        if extra:
            sat,ce,cx,dc,num=extra
            tail=dict(clipped=sat/num,clip_sq_share=ce/b,clip_act_sq_ratio=cx/e,dc_sq_share=dc/b)
        out[key]=dict(sqnr=(10*(raw[:,0]/raw[:,1]).log10()).mean().item(),global_db=10*math.log10(a/b),
                      act_fro=math.sqrt(e),rel=math.sqrt(e/y),gain=ey/y,
                      **tail,columns=['W2','E2','WX2','EX2','EX_dot_WX'],matrices=dict(zip(data,raw[:,:5].tolist())))
    return out

def select(m,key,live):
    for layer in m.modules():
        if isinstance(layer,Projection):
            layer.select(key)
            layer.live=live

def change(m,arm,tag,ev,rt,tmp):
    keys=arm[2:]
    if keys in ('M','G','L','A'): keys='R'+keys
    res=build(m,arm[:2],keys,tag,ev,rt,tmp)
    select(m,arm[2:],True)
    if arm.startswith('HI'):
        for name in [n for n,mod in m.named_modules() if isinstance(mod,Projection)]:
            obj=m.get_submodule(name)
            spec=rt.PackedSpec(name,(obj.out_features,obj.in_features),2,True,())
            layer=rt.PackedLinear(spec,obj.code[0],obj.s,obj.code[1],torch.bfloat16)
            parent,_,attr=name.rpartition('.')
            setattr(m.get_submodule(parent),attr,layer)
    return res.get(arm[2:],{})
