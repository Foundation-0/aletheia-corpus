"""R4 offline interpreter, independent numerical oracles and evidence audit."""
import ast
import json
import os
from pathlib import Path
import sys
import struct

sys.path.insert(0,str(Path(__file__).resolve().parent))
os.environ.update(CUDA_VISIBLE_DEVICES="",TRITON_INTERPRET="1",TRITON_DEFAULT_FP_FUSION="1")
import torch
import kernels as k
import ptq
import model as v
import bench
from logic import BATCHES, ROOT, require, sign, compare

torch.set_num_threads(1)
torch.manual_seed(2400)
faults = {key:0 for key in ("unpack","fusion","T1","projection","evidence")}
for path in ROOT.glob("*.py"):
    require(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(path.read_bytes()))),
            "bare assert")


def plant(group,reason,fn,*args):
    try:
        fn(*args)
    except RuntimeError as e:
        require(str(e)==reason,"wrong rejection "+str(e))
        faults[group]+=1
        return
    raise RuntimeError("fault survived "+reason)


probe = k.probe("cpu")
for c,q in enumerate((-3,-1,1,3)):
    require(struct.unpack("<e",struct.pack("<H",0x6400 | (c<<1)))[0]-1027==q,"FP16")
c = torch.randint(4,(384,128),dtype=torch.uint8)
s = torch.randint(1,5,(3,128)).half()/16
op = k.stripe((ptq.pack(c),s))
for i in range(16):
    y = (2*c.float()-3).half()
    y[0,i*8] *= -1
    plant("unpack","unpack",k.check_levels,y,c)
for j in range(8):
    require(int(op[0][0,j])==sum(int(c[0,8*i+j])<<(2*i) for i in range(16)),"stripe")
work = k.scratch("cpu")
for b in BATCHES:
    x = torch.randint(-4,5,(b,384)).half()
    ref = x.float()@((c.float()*2-3)*s.repeat_interleave(128,0))
    for sk in (1,3,5):
        y = k.linear(x,op,work,sk)
        require(torch.equal(y,ref.half()) and not work[1].any(),"projection")
    plant("projection","projection geometry",k.linear,x[:,:-1],op,work,3)

H = v.hadamard("cpu").half()
x = torch.randn(1,1536).half()
g = torch.randn(1536).half()
gu = torch.randn(1,17920).half()
q = x.view(1,12,1,128)
key,val = torch.randn(2,1,2,256,128).half().unbind()
att = torch.nn.functional.scaled_dot_product_attention(
    q,key.repeat_interleave(6,1),val.repeat_interleave(6,1)).view(1,1536)
for name,out,base in [
        ("rms",k.rms(x,g,True),v.norm(x,g)),
        ("rotate",k.rotate(x),x),
        ("swi",k.swi(gu),torch.nn.functional.silu(gu[:,:8960])*gu[:,8960:]),
        ("attention",k.attend(q,key,val,True),att)]:
    ref = bench.had(base,H)
    buf = dict(parity=[])
    bench.check(1,0,name,out,ref,buf)
    out[:,0]+=8
    reason = f"1 0 {name} {bench.error(out,ref)}"
    plant("fusion",reason,bench.check,1,0,name,out,ref,buf)


def check_factor(g,r,p):
    diag = g.diagonal()
    order = sorted(range(3),key=lambda i:-float(diag[i*128:(i+1)*128].sum()))
    gold = [j for i in order for j in sorted(range(128*i,128*i+128),key=lambda j:-float(diag[j]))]
    require(p.tolist()==gold,"pivot order")
    require(torch.allclose(r.T@r,torch.linalg.inv(g[p][:,p]),atol=1e-11,rtol=1e-11),"inverse")


a = torch.randn(512,384,dtype=torch.float64)
a *= torch.tensor([2.,.25,4.]).repeat_interleave(128)
g = a.T@a/512+torch.eye(384)*.01
r,p = ptq.factor(g)
check_factor(g,r,p)
plant("T1","pivot order",check_factor,g,r,p.roll(128))
plant("T1","pivot order",check_factor,g,r,p.view(3,128).flip(1).flatten())
plant("T1","inverse",check_factor,g,r*g.diagonal()[p].sqrt(),p)
plant("T1","inverse",check_factor,g,r.T,p)
codes = torch.randint(4,(2,384),dtype=torch.uint8)
scales = torch.arange(6).view(2,3)
def check_restore(out):
    require(torch.equal(out[0],codes) and torch.equal(out[1],scales),"natural order")
restored = ptq.restore(codes[:,p],scales[:,p[::128]//128],p)
check_restore(restored)
plant("T1","natural order",check_restore,(codes[:,p],scales))
plant("T1","natural order",check_restore,(codes,scales.flip(1)))
plant("T1","mixed groups",ptq.restore,codes,scales,p.roll(1))
# Independent scalar GPTQ oracle, using exactly representable feedback fractions.
a = torch.randint(-16,17,(1,128)).float()/4
r = torch.eye(128)+torch.diag(torch.full((127,),.5),diagonal=1)
codes = torch.empty_like(a,dtype=torch.uint8)
errors = torch.empty_like(a)
ptq._feedback[(1,)](a,r,torch.ones(1).half(),codes,errors,128,num_warps=1)
for i in range(128):
    u = float(a[0,i])
    q = sum(u>=cut for cut in (-2,0,2))
    e = u-(2*q-3)
    require(int(codes[0,i])==q and float(errors[0,i])==e,"feedback")
    a -= e*r[i]
require(sign([1]*8,[2]*8)["p"]==1/128 and sign([1],[1])["p"]==1,"exact sign")
require(not torch.cuda.is_initialized(),"CPU replay opened CUDA")

import audit
from logic import sha
q,s = (audit.read(name+".json") for name in ("quality","speed"))
results = audit.summarize(q,s,probe)
require(s["splits"]=={str(b):bench.g6(b) for b in BATCHES},"schedule")
for row in s["splits"].values():
    require(all(t*n%48==0 for t,n in zip(row,(16,12,140,12))),"SM tail")
require(len(s["compiler"])==16 and all(c["spills"]==0 for b,i,c in s["compiler"] if b==1),
        "GEMV spills")
# Reconstruct both held-out sets from local cache and check all bank hashes.
import quality
from safetensors import safe_open
ref = audit.read("reference.json")
inputs = {}
quality.inputs(inputs,ref)
require(inputs["data"]==q["data"] and sha(v.MODEL/"model.safetensors")==q["model"],"data")
banks = torch.load(ROOT/"banks.pt",map_location="cpu",weights_only=True,mmap=True)
for l in range(28):
    for i in range(7):
        ops = [banks[name][l][i] for name in ("w4","q2","t1")]
        require([list(map(v.digest,op)) for op in ops]==q["matrices"][l*7+i],"matrix digest")
        require(all(a.shape==b.shape and a.dtype==b.dtype and a.stride()==b.stride()
                    for a,b in zip(*ops[1:])),"decode layout")
del banks
for key,bad,reason in (("allocated_exit",1,"exit"),("xids",[17],"Xid"),("nvml_xids",[17],"Xid"),
                        ("sms",47,"device"),("peaks",[],"peaks"),("error","failure","worker"),
                        ("slowdowns",-1,"slowdown count")):
    plant("evidence",reason,audit.health,s|{key:bad})
plant("evidence","lanes",audit.numeric,s|dict(probe={}),probe)
plant("evidence","coverage",audit.numeric,s|dict(parity=s["parity"][:-1]),probe)
for name in ("swi","proj1","rms1","attnH"):
    bad = [r if r[2]!=name else [*r[:3],.001] for r in s["parity"]]
    plant("evidence","rel-L2",audit.numeric,s|dict(parity=bad),probe)
for key,bad,reason in (("nll",[],"chunks"),("ppl",0,"PPL")):
    old = q["quality"]["q23"]["c4"][key]
    q["quality"]["q23"]["c4"][key] = bad
    plant("evidence",reason,audit.quality,q)
    q["quality"]["q23"]["c4"][key] = old
plant("evidence","rotation",audit.timing,s|dict(windows=s["windows"][1:]))
t = s["windows"][0]
samples = s["samples"]
times = [row[0] for row in samples]
plant("evidence","counter",audit.window,t|dict(mj1=t["mj0"]),times,samples)
plant("evidence","replays",audit.window,t|dict(replays=0),times,samples)
i = next(i for i,a in enumerate(times) if a>t["start"])
for bit in (8,64,128):
    copy = samples.copy()
    copy[i] = [*copy[i][:-1],bit]
    plant("evidence","throttle",audit.window,t,times,copy)
require(audit.speed_pass(1.35,1.25) and not audit.speed_pass(1.34999,1.25)
        and not audit.speed_pass(1.35,1.24999),"speed gate")
gold = dict(delta=-1,wins=400,losses=200,holm=.0099)
require(audit.quality_pass(gold) and not audit.quality_pass(gold|dict(holm=.01))
        and not audit.quality_pass(gold|dict(delta=1)),"quality gate")
rows = compare({str(i):dict(nll=[i]*8) for i in range(4)},[("0",str(i)) for i in range(1,4)])
require(all(row["holm"]==3/128 for row in rows.values()),"Holm")
require(not torch.cuda.is_initialized(),"not CPU-only")
print(json.dumps(dict(probe=probe,faults=faults,asserts=0,**results),
                 sort_keys=True,allow_nan=False,separators=(",",":")))
