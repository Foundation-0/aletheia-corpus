"""In-memory BF16 -> SQ4-E8Y G128. Never serializes a failed candidate.

Use a scale per 128, a 4-bit code per coordinate and a coset bit per
octet. This is a G128 variant of the E8Y lattice, not PCWSC-v2's G32
superblock file layout. Decode one linear at a time for quality tests.
"""
import gc
import hashlib
import math
import time

import torch
from torch import nn
from torch.nn import functional as F


def a3(x):
    """A3 causal scale repair, signed Q1.15 per row on relu² (W4A16)."""
    f = x.float()
    step = f.abs().amax(-1, keepdim=True) / 32767
    step = torch.where(step > 0, step, 1.)
    return ((f / step).round().clamp(-32767,32767) * step).to(x.dtype)


def fwht8(w):
    shape = w.shape
    for width in (1,2,4):
        u,v = w.reshape(-1,2,width).unbind(1)
        w = torch.stack((u+v,u-v),1)
    return w.reshape(shape) * (8**-.5)


def nearest(x, bit):
    """Nearest bounded D8 point. Fix odd parity at minimum squared cost."""
    y = (x + 16 - bit) * .5
    q = y.round().clamp(0,15)
    r = y-q
    delta = torch.where((q == 0) | ((r >= 0) & (q < 15)), 1., -1.)
    idx = (1 - 2*r*delta).argmin(-1, keepdim=True)
    odd = q.sum(-1,keepdim=True).remainder(2)
    q.scatter_add_(-1, idx, delta.gather(-1,idx)*odd)
    return q, (2*q + bit - 16 - x).square().sum(-1,keepdim=True)


def pack(w):
    n,k = w.shape
    rot = fwht8(w.float()).view(n,k//128,128)
    scale = (rot.abs().amax(-1,True)/15.5).clamp_min(1e-9)
    x = (rot/scale).unflatten(-1,(16,8))
    q0,d0 = nearest(x,0)
    q1,d1 = nearest(x,1)
    bit = d1 < d0
    q = torch.where(bit,q1,q0).byte().flatten(-2)
    data = (q[...,::2] | (q[...,1::2]<<4)).contiguous()
    shift = torch.arange(8,device=w.device)
    parity = (bit.reshape(n,k//128,2,8).long()<<shift).sum(-1).byte()
    return data, parity, scale


def unpack(data, parity, scale):
    shift = torch.arange(8, device=data.device)
    bit = ((parity[...,None]>>shift)&1).reshape(*scale.shape[:-1],16,1)
    q = torch.stack((data & 15, data>>4),-1).reshape(*bit.shape[:-1],8)
    rot = (2*q.float()+bit-16)*scale[...,None]
    return fwht8(rot.flatten(1))


class E8Linear(nn.Module):
    def __init__(self, weight, down):
        super().__init__()
        chunks = [pack(w) for w in weight.split(512)]
        for name, parts in zip(('codes','cosets','scale'),zip(*chunks)):
            self.register_buffer(name,torch.cat(parts))
        self.down = down

    def forward(self, x):
        if self.down:
            x = a3(x)
        w = unpack(self.codes,self.cosets,self.scale)
        return F.linear(x,w.to(x.dtype))


class PinnedLinear(nn.Linear):
    def forward(self, x):
        y = F.linear(x.float(),self.weight,self.bias)
        return y if self.keep_output else y.to(x.dtype)


def build(snapshot, device):
    from configuration_dory2 import Dory2Config
    from modeling_dory2 import Dory2ForCausalLM, Dory2RMSNorm
    from safetensors import safe_open
    cfg = Dory2Config.from_pretrained(str(snapshot), local_files_only=True)
    with torch.device('meta'):
        model = Dory2ForCausalLM(cfg)
    expected = set(model.state_dict())
    count = 0
    for path in sorted(snapshot.glob('*.safetensors')):
        with safe_open(str(path), framework='pt',device='cpu') as sf:
            for name in sf.keys():
                expected.remove(name)
                prefix, attr = name.rsplit('.',1)
                mod = model.get_submodule(prefix)
                w = sf.get_tensor(name).to(device)
                if ('.mixer.' in name and isinstance(mod,nn.Linear)
                        and not prefix.endswith(('a_proj','b_proj'))):
                    parent, child = prefix.rsplit('.',1)
                    setattr(model.get_submodule(parent), child, E8Linear(w,child=='down_proj'))
                    count += 1
                else:
                    pin = any(key in name for key in ('norm','beta','b_proj','A_log','dt_bias','embed_tokens','lm_head'))
                    if pin and isinstance(mod,nn.Linear):
                        mod.__class__ = PinnedLinear
                        mod.keep_output = prefix.endswith(('b_proj','lm_head'))
                    setattr(mod,attr,nn.Parameter(w.float() if pin else w, requires_grad=False))
                del w
    if expected or sum(isinstance(m,E8Linear) and m.down for m in model.modules()) != 23:
        raise RuntimeError('missing BF16 tensors or inactive MLP')
    model.model.embed_tokens.register_forward_hook(lambda mod,args,out: out.bfloat16())
    def norm(mod,args,out):
        x = args[0].float()
        return (x * torch.rsqrt(x.square().mean(-1,keepdim=True)+mod.eps) * mod.weight).bfloat16()
    for mod in model.modules():
        if isinstance(mod,Dory2RMSNorm):
            mod.register_forward_hook(norm)
    ledger = {}
    digest = hashlib.sha256()
    for key,t in sorted(model.state_dict().items()):
        dtype = str(t.dtype)
        ledger[dtype] = ledger.get(dtype,0)+t.nbytes
        digest.update(key.encode()+b'\0')
        digest.update(t.contiguous().view(torch.uint8).cpu().numpy().tobytes())
    return model.eval(), dict(modules=count, payload_bytes=sum(ledger.values()), bytes_by_dtype=ledger,
        payload_gib=sum(ledger.values())/2**30, sorted_name_nul_tensor_sha256=digest.hexdigest(),
        codec='E8Y W4 G128, FP32 scale, H8 FWHT, row Q1.15 relu2, BF16 compute')


def hidden(model,ids,device):
    x = torch.tensor(ids,device=device).reshape(1,-1)
    return x,model.model(input_ids=x,num_loops=4)[0]


def ppl(model,ids,device):
    x,h = hidden(model,ids,device)
    nll = 0.
    for start in range(0,len(ids)-1,128):
        end = min(start+128,len(ids)-1)
        logits = model.lm_head(h[:,start:end]).float()
        nll += F.cross_entropy(logits[0],x[0,start+1:end+1],reduction='sum').item()
    return math.exp(nll/(len(ids)-1))


def leakage(model,ids,device):
    records = {}
    for size in (16,256,1024):
        cut = size//2
        x = ids[:size]
        _,a = hidden(model,x,device)
        _,b = hidden(model,x[:cut]+[(i+73)%131072 for i in x[cut:]],device)
        if torch.equal(a[:,cut:],b[:,cut:]):
            raise RuntimeError('inactive suffix')
        changed = 0
        for i in range(0,cut,64):
            u,v = [model.lm_head(h[:,i:min(i+64,cut)]).float() for h in (a,b)]
            if not (torch.isfinite(u).all() and torch.isfinite(v).all()):
                raise RuntimeError('nonfinite')
            changed += (u.view(torch.int32)!=v.view(torch.int32)).sum().item()
        records[size] = changed
    return records


def quality(base,snapshot,ids,prompts,device):
    from dory2_quant_and_bench import load_quantized_model_native_gpu
    windows = {'wt2_256':ids[:256], 'wt2_512':ids[:512], 'wt2_1024':ids[2048:3072],**prompts}
    def evaluate(model):
        out = {}
        for name,seq in windows.items():
            out[name] = ppl(model,seq,device)
            print(name,len(seq),out[name],flush=True)
        return out
    control = load_quantized_model_native_gpu(base,device)
    result = dict(stage1b=evaluate(control))
    del control
    gc.collect()
    torch.cuda.empty_cache()
    t = time.monotonic()
    model,stats = build(snapshot,device)
    result.update(stats)
    result['build_and_digest_s'] = time.monotonic()-t
    print(stats,flush=True)
    result['candidate'] = evaluate(model)
    result['prefix_logit_bit_mismatches'] = leakage(model,ids,device)
    result['staged'] = False
    result['window_lengths'] = {k:len(v) for k,v in windows.items()}
    return result
