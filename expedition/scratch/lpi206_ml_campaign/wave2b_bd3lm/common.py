import os,sys,time,json,resource,hashlib,ctypes,statistics,copy
from pathlib import Path
D=Path(__file__).resolve().parent
W=Path.home()/'.cache/huggingface/wave2b_bd3lm_work'
M=Path.home()/'.cache/huggingface/hub/models--dllm-hub--Qwen3-0.6B-diffusion-bd3lm-v0.1/snapshots/60f77bba67ba94231c16f5fb29bc66c500b038f1'
def require(condition,message):
    if not condition:
        raise RuntimeError(message)
require(os.environ.get('CUDA_VISIBLE_DEVICES')=='' and os.environ.get('ALETHEIA_RESOURCE_GUARD_ACTIVE')=='1','CPU/guard required')
sys.path.insert(0,str(Path.home()/'hf-releases/diffusion/qwen3-0.6b-dssc-exp/deps'))
sys.path.insert(0,str(M))
import torch
torch.set_num_threads(4)
torch.set_num_interop_threads(1)
torch.manual_seed(2101)
from safetensors.torch import load_file,save_file
import transformers
from transformers import AutoTokenizer
from modeling_qwen3 import A2DQwen3LMHeadModel,A2DQwen3Config
from quant import fit4,fit8,unpack
tok=AutoTokenizer.from_pretrained(M,local_files_only=True)
mask=tok.mask_token_id
pad=tok.pad_token_id
eos=tok.eos_token_id
require(mask is not None and mask!=pad,'special IDs')
def read(name):
    return json.loads((D/name).read_text())
def dump(name,value):
    (D/name).write_text(json.dumps(value,indent=2,allow_nan=False)+'\n')
def rss():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
def prompt(s):
    return tok.apply_chat_template([dict(role='system',content='You are a helpful AI assistant.'),dict(role='user',content=s)],enable_thinking=False,add_generation_prompt=True,tokenize=True)
def ref(dtype=torch.float32):
    return A2DQwen3LMHeadModel.from_pretrained(M,config=A2DQwen3Config.from_pretrained(M,attn_implementation='sdpa'),dtype=dtype,local_files_only=True).eval()
def staircase(x):
    valid=x!=pad
    p=torch.where(valid,valid.long().cumsum(-1)-1,0)
    b=torch.where(valid,torch.arange(x.size(1))[None]//32,-1)
    q,k=b[:,None,:,None],b[:,None,None,:]
    return (k<=q)&(q>=0)&(k>=0),p
def forward(m,x,pos):
    x=x.reshape(1,-1)
    a,p=staircase(x)
    return m(x,attention_mask=a,position_ids=p,logits_to_keep=pos,use_cache=False).logits[0]
def kl(a,b):
    p=a.double().log_softmax(-1)
    q=b.double().log_softmax(-1)
    return (p.exp()*(p-q)).sum(-1)
def rtn(w):
    g=w.reshape(len(w),-1,32)
    s=torch.maximum(g.amax(-1)/7,-g.amin(-1)/8).clamp_min(1e-7).half()
    c=(g/s.float()[...,None]).round().clamp(-8,7).reshape_as(w).to(torch.uint8)&15
    return c[:,::2]|(c[:,1::2]<<4),s
def hadamard(x):
    original=x.shape
    x=x.reshape(-1,128)
    for h in (1,2,4,8,16,32,64):
        a,b=x.reshape(len(x),-1,2,h).unbind(2)
        x=torch.stack((a+b,a-b),2).reshape(-1,128)
    return (x*(128**-.5)).reshape(original)
def ridge(H):
    h=H.double()
    h.diagonal().add_(.15*h.diagonal().mean())
    u=torch.linalg.cholesky(torch.cholesky_inverse(torch.linalg.cholesky(h)),upper=True)
    return u.float(),h.diagonal().float()
def gptq(w,H):
    u,d=ridge(H)
    w=w.clone()
    codes=torch.empty_like(w,dtype=torch.uint8)
    scales=[]
    for a in range(0,w.size(1),32):
        b=a+32
        block=w[:,a:b].T.contiguous()
        _,scale=fit4(block.T,d[a:b])
        scales.append(scale)
        s=scale[:,0].float()
        errors=torch.empty_like(block)
        for j in range(32):
            c=(block[j]/s).round_().clamp_(-8,7)
            codes[:,a+j]=c.to(torch.uint8)&15
            errors[j]=(block[j]-c*s)/u[a+j,a+j]
            if j<31:
                block[j+1:].addr_(u[a+j,a+j+1:b],errors[j],alpha=-1.)
        if b<w.size(1):
            w[:,b:].addmm_(errors.T,u[a:b,b:],alpha=-1.)
    return codes[:,::2]|(codes[:,1::2]<<4),torch.cat(scales,dim=1)
def quant_path(arm):
    return W/(arm+'.safetensors')
