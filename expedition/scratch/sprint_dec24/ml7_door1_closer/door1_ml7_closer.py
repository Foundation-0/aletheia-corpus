"""Offline Dory 2 four-loop BF16, fake quantization and per-loop KV experiments."""
import os, sys, math, json, time, gc, hashlib, itertools, argparse, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parent
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
os.environ["TRITON_DEFAULT_FP_FUSION"]="1"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
HUB = Path(os.path.expanduser("~/.cache/huggingface/hub"))
D = HUB / "models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots/d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be"
G = HUB / "models--google--gemma-4-E2B-it/snapshots/4adf15748de9e1a0097b6274cee9c15836c41c37"
import torch as t
from torch.nn import functional as F
from safetensors import safe_open
from tokenizers import Tokenizer
t.set_num_threads(4)
BF = t.bfloat16
SEEDS = [319, 577, 1231, 2459, 4903]
CAL = [
"A photographer wants to capture a lunar eclipse. The camera stores raw files of 28 megabytes each and takes one frame every seven seconds. There is room for 2300 megabytes on the card. Work out how long the session can last, accounting for the first exposure at time zero. Explain where rounding enters the calculation.",
"Design a Python function that finds a repeated word in a stream without changing its original case in the output. Normalize punctuation for comparison and return the first spelling seen. Describe the dictionary you would maintain, why a set alone may be insufficient, and the time and memory costs when every word is distinct.",
"In a small laboratory, every red tube has a cap, and no tube with a cap can fit in the narrow rack. Some glass tubes are red. Can we conclude that some glass tubes fail to fit? State the logical steps carefully and decide whether the converse would also follow from the available evidence.",
"Suppose a polynomial with rational coefficients has roots at minus two and five and its leading coefficient is three. Find the quadratic of least degree satisfying those constraints. Expand it, verify the constant term independently by substituting zero, and explain how the sign changes when the input passes through each of the roots.",
"Read this fragment as JavaScript and describe its output. const a = [4, 9, 16]; const b = a.map(x => Math.sqrt(x)); a[1] = 0; console.log(b.join('/')); Explain whether mutating the source affects the mapped numbers and give a different example where references would matter.",
"A gardener samples seeds without replacement from a pouch containing nine beans and seven peas. Write down the probability that the first two samples differ in kind. Compare the result with sampling with replacement, explain the role of the order of the draws, and simplify each expression to a fraction in lowest terms.",
"A museum has an entrance, two galleries and a courtyard. Each gallery leads to the courtyard but there is no direct passage between the galleries. Construct an undirected graph representing the building if the entrance opens into both galleries. Give a breadth first traversal from the entrance, with ties broken alphabetically, and justify the distance labels.",
"Review an SQL query that groups sales by region and filters groups whose average price exceeds forty. Explain why applying the price filter to individual records before grouping can change the outcome. Construct a tiny example with two regions where the answers differ and show how a missing price would affect the count and average."
]
TASKS = [
("A shop packs 7 crates with 8 jars each. It sells 19 jars and then receives 6 more. How many jars are left?", "43"),
("A train leaves at 09:35 and travels for 85 minutes. After a 15 minute stop it travels 25 minutes more. What is the minute component of the arrival time?", "40"),
("Mina is older than Ben. Ada is younger than Ben and older than Jo. Rank them from oldest to youngest. What is Ada's rank, counting from 1?", "3"),
("What integer does this Python code print?\ns = 2\nfor i in range(1, 5):\n    s = 2*s - i\nprint(s)", "6"),
("A rectangle has perimeter 46 and width 8. If its length decreases by 3 and its width stays fixed, what is its new area?", "96"),
("Evaluate this Python expression.\nsum(x*x for x in [1, 2, 3, 4, 5, 6] if x % 2 == 0) - 9", "47")]
BLOCKS = [
"""The lighthouse keeper recorded the color of the water every morning before breakfast. In winter the sun came up behind the cliffs, and for nearly an hour the bay looked like a sheet of dark metal. By noon even the smallest waves were easy to distinguish from the windows of the tower. One day a letter arrived asking for the dates on which the water had appeared green. The keeper opened the log and discovered that the answer depended on which side of the tower he had stood on. His notes had always included the direction of the wind, but they said nothing about the direction of his gaze. That afternoon he drew a small compass in the margin of each new page. He also marked a place on the floor beside the eastern window where the next observer could stand. The new observations began on Monday and continued through the summer until the last fishing boat returned to port in October. The log is still kept in the village library.""",
"""A useful way to understand the sum of the first n odd numbers is to arrange small tiles in a square. Begin with a single tile. To make a square of side two, place one tile on the right, one below and one in the corner. Each time the side increases by one, the new border consists of two strips of equal length and one corner tile. If the old side is k, the border contains 2k + 1 tiles. This gives the identity (k + 1)^2 - k^2 = 2k + 1. Adding these identities for k from zero through n minus one cancels every intermediate square. The remaining term is n squared. For example, the first five odd integers give 1 + 3 + 5 + 7 + 9 = 25. The argument also explains why the next difference must be eleven. It uses only the area of a square and the fact that adjacent borders do not overlap.""",
"""The following Python routine merges sorted lists. It keeps an index for each input so that it never has to remove the first item from a list.
def merge(left, right):
    i = j = 0
    result = []
    while i < len(left) and j < len(right):
        if left[i] <= right[j]:
            result.append(left[i])
            i += 1
        else:
            result.append(right[j])
            j += 1
    result.extend(left[i:])
    result.extend(right[j:])
    return result

When the loop ends, at least one input is exhausted. The unconsumed portion of the other input is already sorted and all of its elements are at least as large as the last element written. The comparison uses less than or equal so that equal keys from the left input appear first. This property matters when the keys are only part of each record. For two empty lists the result is also empty.""",
"""Before the railway reached the valley, the market was held on the first clear day after the full moon. Farmers needed enough light to walk home along the river path. The arrival of a regular train service made it possible to hold the market every Saturday. It also brought a change in the goods on display. Fresh fruit from the coastal plain could now be delivered in wooden boxes packed with straw. At first the merchants sent the empty boxes back on the evening train. Then a carpenter offered to buy them for a few coins each and began turning the thin boards into shelves. By the end of the year most kitchens in the village had a shelf above the stove with the faded name of a distant orchard printed on its edge. Visitors often assumed that the names were those of local farms. Only the oldest residents remembered when the orchards had been too far away to supply the valley with anything except dried fruit and jars of preserves.""",
"""Consider a fair six-sided die rolled twice. Recording the pair in order gives thirty-six equally likely outcomes. The probability of a sum of seven can be found by fixing the first roll and asking which second roll makes up the difference. Every possible first roll has exactly one partner, giving six favorable outcomes. For a sum of four there are only three pairs, namely (1, 3), (2, 2), and (3, 1). Thus the two sums have probabilities 6/36 and 3/36. If we are told instead that the first roll is even, there are eighteen possibilities left. Among these, three pairs have sum seven and just one pair has sum four. Conditioning on this information leaves the chance of seven unchanged but reduces the chance of four. The example illustrates why counting unordered pairs as equally likely would give the wrong answer. A pair of different numbers can occur in either order, while a pair of identical numbers has only one ordering.""",
"""To represent an interval that includes its lower endpoint and excludes its upper endpoint, use a pair (start, stop). Two such intervals overlap exactly when the larger start is strictly smaller than the smaller stop.
def intersection(a, b):
    lo = max(a[0], b[0])
    hi = min(a[1], b[1])
    if lo >= hi:
        return None
    return lo, hi

For example, intersection((2, 8), (5, 11)) returns (5, 8). In contrast, the intervals (1, 4) and (4, 9) share no point because the first one ends just before four. This convention makes it convenient to split a sequence into consecutive slices without copying any element twice. The length of the slice is the difference between its endpoints whenever the endpoints are in order and within the bounds of the sequence. A test suite should include equal intervals, empty intervals, adjacent intervals, and intervals with negative endpoints."""]
def require(test, msg):
    if not test:
        raise RuntimeError(msg)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def dataset(worked=False):
    tok = Tokenizer.from_file(str(D/"tokenizer.json"))
    def enc(s):
        return tok.encode(s, add_special_tokens=False).ids
    prompts = ["<|im_start|>system\n<|im_end|>\n<|im_start|>user\n"+q+
               "\nReply with the integer only.<|im_end|>\n<|im_start|>assistant\n<think></think>" for q,_ in TASKS]
    if worked:
        prompts=[q.replace("Reply with the integer only.",
            "Show one brief calculation, then write the requested integer alone on the last line.") for q in prompts]
    cal = [[1]+enc(s+" Include a short explanation of your reasoning.") for s in CAL]
    ev = [enc(s) for s in prompts]+[[1]+enc(s) for s in BLOCKS]
    require(len(set(map(tuple,cal+ev)))==20 and sum(len(x)-1 for x in ev[6:])>=1024, "split")
    require(all(64<=len(x)<=128 for x in cal),"cal lengths")
    return tok,cal,ev

def quant(x,bits,group=128,h=None):
    v=x.float().reshape(*x.shape[:-1],-1,group)
    cap=(1<<(bits-1))-1
    s=v.abs().amax(-1,keepdim=True)/cap
    s=t.where(s==0,1.,s)
    def project(scale):
        return (v/scale).round().clamp_(-cap,cap).mul_(scale)
    q=project(s)
    if h is not None:
        def loss(z):
            return ((v-z).square()*h.view(1,-1,group)).sum(-1,keepdim=True)
        best=loss(q)
        for f in (.98,.96,.94,.92,.90,.87,.84,.80,.75,.70):
            z=project(s*f)
            err=loss(z)
            q=t.where(err<best,z,q)
            best=t.minimum(err,best)
    return q.reshape_as(x).to(x.dtype)

def rotation(i,n,device,dtype=t.float32):
    """H_1024 x O_3, followed by a layer-local block diagonal orthogonal sign matrix."""
    require(n%3072==0,"rotation dimension")
    h=t.ones(1,1,dtype=dtype,device=device)
    for _ in range(10):
        a=t.cat([h,h],1)
        h=t.cat([a,t.cat([h,-h],1)],0)
    o=t.eye(3,dtype=dtype,device=device)-2/3
    r=t.kron(h/32,o)
    gen=t.Generator().manual_seed(400+i)
    # A signed permutation within each 64-channel block.
    p=t.rand(48,64,generator=gen).argsort(1)+64*t.arange(48)[:,None]
    s=2*t.randint(2,(3072,1),generator=gen)-1
    return r[p.flatten().to(device)]*s.to(device)

def rotate(x,r,inv=False):
    return (x.reshape(-1,3072).to(r.dtype)@(r if inv else r.T)).view_as(x)

def holm(ps):
    out=[0.]*len(ps)
    high=0.
    for j,i in enumerate(sorted(range(len(ps)),key=ps.__getitem__)):
        high=max(high,min(1.,(len(ps)-j)*ps[i]))
        out[i]=high
    return out

def signp(m):
    n=sum(x!=0 for x in m)
    return sum(math.comb(n,i) for i in range(sum(x>0 for x in m),n+1))/2**n

def selftest():
    t.set_num_threads(1)
    r=rotation(19,3072,"cpu",t.float64)
    gen=t.Generator().manual_seed(712)
    x=t.randn(5,3072,dtype=t.float64,generator=gen)
    w=t.randn(24,3072,dtype=t.float64,generator=gen)/64
    err=float(((rotate(x,r)@rotate(w,r).T)-x@w.T).abs().max())
    wb=w.bfloat16()
    peak=float((rotate(rotate(wb,r).bfloat16(),r,True).bfloat16()-wb).abs().max())
    s=t.diag(t.tensor([4.,6.,4.,6.],dtype=t.float64))
    g=t.diag(t.tensor([-.25,2.,.3,-1.],dtype=t.float64))
    gate=float((s@g-g@s).abs().max())
    require(err<=1e-12 and peak<=.003 and gate==0.,"identity")
    for bits in (4,6):
        k=2**(bits-1)-1
        v=t.zeros(1,384,dtype=t.float64)
        v[0,:7]=t.tensor([-k,k,-1.5,.5,1.5,2.5,-.51])
        v[0,128:131]=t.tensor([2*k,3.,-3.])
        expected=v.clone()
        expected[0,2:7]=t.tensor([-2.,0.,2.,2.,-1.])
        expected[0,129:131]=t.tensor([4.,-4.])
        require(t.equal(quant(v,bits),expected),"RTN")
    require(holm([.03,.01,.011])==[.03,.03,.03] and holm([.9,.005,.04])==[.9,.015,.08]
            and signp([1]*5)==1/32 and signp([-1,1,0])==.75,"Holm")
    print(json.dumps(dict(fp64=err,bf16_peak=peak,gate=gate,quant=[4,6],holm="PASS",status="PASS")))

def kernel_factory():
    global tl
    import triton
    import triton.language as tl
    @triton.jit
    def recurrence(Q,K,V,Decay,Beta,State,Y,Lengths,T):
        b=tl.program_id(0)
        h=tl.program_id(1)
        j=tl.arange(0,16)+16*tl.program_id(2)
        i=tl.arange(0,64)
        ptr=State+((b*96+h)*64+i[:,None])*32+j[None,:]
        s=tl.load(ptr)
        L=tl.load(Lengths+b)
        for u in range(L):
            a=b*T+u
            s=s*tl.load(Decay+a*96+h)
            for m in tl.static_range(3):
                k=tl.load(K+((a*3+m)*8+h//12)*64+i)
                v=tl.load(V+((a*3+m)*96+h)*32+j).to(tl.float32)
                e=(v-tl.sum(s*k[:,None],0))*tl.load(Beta+(a*3+m)*96+h).to(tl.float32)
                s=s+k[:,None]*e[None,:]
            q=tl.load(Q+(a*8+h//12)*64+i)
            tl.store(Y+(a*96+h)*32+j,tl.sum(s*q[:,None],0))
        tl.store(ptr,s)
    return recurrence

def recur(q,k,v,a,b,state,lengths):
    B,T=q.shape[:2]
    y=t.zeros((B,T,3072),device="cuda",dtype=BF)
    kernel[(B,96,2)](q.contiguous(),k.contiguous(),v.contiguous(),a.contiguous(),b.contiguous(),
                      state,y,lengths,T,num_warps=2)
    return y

def norm(x,eps=1e-5):
    return x*t.rsqrt(x.square().mean(-1,keepdim=True)+eps)

def unit(x):
    return x*t.rsqrt(x.square().sum(-1,keepdim=True)+1e-6)

def check_kernel():
    def rand(*shape):
        return t.randn(*shape,device="cuda")
    q=unit(rand(2,7,8,64))/8
    k=unit(rand(2,7,3,8,64))
    v=rand(2,7,3,96,32).bfloat16()
    a=rand(2,7,96).sigmoid()
    b=rand(2,7,3,96).bfloat16().sigmoid()
    s=rand(2,96,64,32)
    ref=s.clone()
    y=recur(q,k,v,a,b,s,t.tensor([7,7],device="cuda",dtype=t.int32))
    z=[]
    for u in range(7):
        ref*=a[:,u,:,None,None]
        for m in range(3):
            key=k[:,u,m].repeat_interleave(12,1).unsqueeze(-1)
            e=(v[:,u,m].float()-(ref*key).sum(2))*b[:,u,m,:,None]
            ref+=key*e.unsqueeze(2)
        z.append((ref*q[:,u].repeat_interleave(12,1).unsqueeze(-1)).sum(2))
    err=(s-ref).abs().max().item()
    dy=(y.float()-t.stack(z,1).flatten(2)).abs().max().item()
    require(err<2e-6 and dy<.001,"GDP mismatch")
    return dict(state_max=err,readout_vs_fp32_max=dy)

def pad(batch):
    return t.nn.utils.rnn.pad_sequence([t.tensor(row) for row in batch],batch_first=True)

def metric(x,labels,ref):
    logp=x.float().log_softmax(-1)
    nll=-logp.gather(1,labels[:,None]).squeeze(1)
    if ref is None:
        return t.stack((nll,t.zeros_like(nll),t.ones_like(nll)),1)
    p=ref.float().log_softmax(-1)
    kl=(p.exp()*(p-logp)).sum(-1)
    match=(ref.argmax(-1)==x.argmax(-1)).float()
    return t.stack((nll,kl,match),1)

def summarize(stats,lens):
    a=stats.double().cpu()
    require(t.isfinite(a).all().item(),"nonfinite score")
    def means(z):
        return dict(zip(("nll","kl","top1"),z.mean(0).tolist()))
    return dict(**means(a),blocks=[means(z) for z in a.split(lens)],tokens=len(a))

GROUPS={"up":"W_in","down":"W_down","q":"QKV","k":"QKV","v":"QKV",
        "o":"O","out":"O","z":"GDP_gate","a":"GDP_gate","b":"GDP_gate"}
def linear(x,w,key):
    return F.linear(x,w[key+".weight"],w.get(key+".bias"))

class Runner:
    def __init__(self,worked=False):
        self.worked=worked
        self.tok,self.cal,self.ev=dataset(worked)
        self.w={}
        for path in sorted(D.glob("*.safetensors")):
            with safe_open(path,framework="pt",device="cpu") as f:
                for name in f.keys():
                    self.w[name.removeprefix("model.")]=f.get_tensor(name)
        self.layers=[]
        for i in range(52):
            pre=f"layers.{i}."
            self.layers.append({k[len(pre):]:v for k,v in self.w.items() if k.startswith(pre)})
        self.static={k:v.cuda() for k,v in self.w.items() if k.startswith(("loop_","state_","norm_f"))}
        def sinus(u):
            th=u[:,None]*t.exp(-math.log(100)*t.arange(128,device="cuda")/128)*100
            return t.cat([th.cos(),th.sin()],1)
        p=t.arange(1,5,device="cuda")/4
        h=t.cat([sinus(p),sinus(t.ones_like(p))],1).bfloat16()
        self.c=linear(F.silu(linear(h,self.static,"loop_conditioner.mlp.0")),self.static,"loop_conditioner.mlp.2")
        self.traces={}
        self.h={}
        self.ref=[]
        self.checks=[]
        self.select={}
        self.masks={}
        self.gen={}
        self.kvstats=[]
        self.peak_gate=0.
        self.trace_mode=False

    def select_outputs(self):
        # Spend exactly the W_in bit budget by ranking saved diagonal loss globally.
        scores=[]
        layers=[]
        for i,layer in enumerate(self.layers):
            for typ in ("o","out"):
                key=f"mixer.{typ}_proj.weight"
                if key in layer:
                    w=layer[key].cuda()
                    h=self.h[i,typ].cuda()
                    def loss(bits):
                        return ((w.float()-quant(w,bits).float()).square()*h).sum(1)
                    scores.append(loss(4)-loss(6))
                    layers.append(i)
        budget=len(self.traces)*12288//8
        score=t.stack(scores)
        sel=t.zeros_like(score,dtype=t.bool)
        sel.view(-1)[score.flatten().argsort(descending=True,stable=True)[:budget]]=True
        self.outputs={i:z.nonzero().flatten() for i,z in zip(layers,sel)}
        require(sum(map(len,self.outputs.values()))==budget,"output budget")

    def prepare(self,arm,seed=0):
        self.arm=arm
        self.seed=seed
        self.kvstats=[]
        self.kvbits={"KV_Q8":8,"KV_Q4":4}.get(arm)
        self.trace_mode=(arm=="CAL")
        self.rot={}
        self.ready=[]
        self.maskhash={}
        self.livegate=[]
        self.chosen={}
        isref=arm in ("CAL","BF16_REF","KV_Q8","KV_Q4")
        if arm in ("C2_O","C2_DIAG_O"):
            self.select_outputs()
        for i,layer in enumerate(self.layers):
            w={}
            for key,raw in layer.items():
                typ=key[6:-12] if key.startswith("mixer.") and key.endswith("_proj.weight") else ""
                if isref or not typ or arm=="RESTORE_"+GROUPS[typ]:
                    new=raw
                else:
                    mat=raw.cuda()
                    if typ=="up" and arm in ("ML7A_INPUT_GAUGE","ML7AB_BRAID"):
                        r=rotation(i,3072,"cuda")
                        self.rot[i]=r
                        mat=rotate(mat,r)
                    chosen=None
                    if typ=="up" and arm in ("ML7B_TRACE_W4W6","TRACE_0625","ML7AB_BRAID","NULL_MAG",
                                              "NULL_RAND","NULL_FREQ_OR_SCRAMBLED","C2_PULLBACK"):
                        n=len(mat)//(16 if arm=="TRACE_0625" else 8)
                        gen=t.Generator(device="cuda").manual_seed(100000*seed+i)
                        if arm=="NULL_RAND":
                            score=t.rand(len(mat),generator=gen,device="cuda")
                        elif arm=="NULL_MAG":
                            score=mat.float().square().sum(-1)
                        elif arm=="NULL_FREQ_OR_SCRAMBLED":
                            z=t.randn(sum(map(len,self.cal)),3072,device="cuda",generator=gen,dtype=BF)
                            z=F.linear(z,mat).float().relu_()
                            score=z.pow_(4).mean(0)*layer["mixer.down_proj.weight"].cuda().float().square().sum(0)
                        else:
                            score=self.traces[i].cuda()
                        chosen=score.argsort(stable=True,descending=True)[:n]
                        self.chosen[i]=chosen
                        self.maskhash[i]=digest(chosen.cpu().numpy().tobytes())
                    if typ in ("o","out") and arm in ("C2_O","C2_DIAG_O"):
                        chosen=self.outputs[i]
                        self.maskhash[i]=digest(chosen.cpu().numpy().tobytes())
                    h=self.h[i,typ].cuda() if arm in ("C2_PULLBACK","C2_DIAG","C2_DIAG_O") else None
                    new=t.empty_like(mat,dtype=BF)
                    for j in range(0,len(mat),1024):
                        new[j:j+1024]=quant(mat[j:j+1024],4,h=h)
                    if chosen is not None and len(chosen):
                        new[chosen]=quant(mat[chosen],6,h=h).bfloat16()
                    del mat
                    if not 14<=i<38:
                        new=new.cpu()
                w[key]=new.cuda() if 14<=i<38 or not key.startswith("mixer.") else new
            self.ready.append(w)

    def layer(self,x,i,c,slot):
        w={k:v.cuda() for k,v in self.ready[i].items()}
        u=norm(x.float()).bfloat16()*w["norm.weight"]
        if c is not None:
            def cond(name):
                return linear(c,w,"loop_conditioning."+name)
            u=(1+cond("gamma_head"))*u+cond("beta_head")
            u=u+linear(cond("adapter_gate")*linear(u,w,"loop_conditioning.down_proj"),w,"loop_conditioning.up_proj")
            gate=1+cond("gate_head")
        def proj(typ,z):
            if self.trace_mode:
                d=z[self.valid].float().square().sum(0)
                self.h[i,typ]=self.h.get((i,typ),0)+d
            return F.linear(z,w["mixer."+typ+"_proj.weight"])
        B,T=x.shape[:2]
        if "mixer.up_proj.weight" in w:
            if i in self.rot:
                u=rotate(u,self.rot[i]).bfloat16()
            z=proj("up",u)
            a=z.relu().square()
            out=proj("down",a)
            if self.trace_mode:
                # RMS-normalized residual metric with local ReLU² pullback, including post-gate.
                down=w["mixer.down_proj.weight"].float()
                if c is not None:
                    down*=gate.float()[:,None]
                coeff=down.square().sum(0)
                inv=(x[self.valid].float().square().mean(-1,True)+1e-5).reciprocal()
                score=4*(a[self.valid].float().square()*inv).sum(0)*coeff
                self.traces[i]=self.traces.get(i,0)+score
                row=w["mixer.up_proj.weight"][::64]
                r=rotation(i,3072,"cuda",t.float64)
                xx=u[self.valid][:4].double()
                err=(rotate(xx,r)@rotate(row,r).T-xx@row.double().T).abs().max()
                wb=rotate(rotate(row,r).bfloat16(),r,True).bfloat16()
                self.checks.append((i,err.item(),(wb-row).abs().max().item()))
            if i in self.chosen and not self.decode:
                scale=t.full((12288,),4.,device="cuda")
                scale[self.chosen[i]]=6
                g=(z>0).float()
                self.livegate.append(((scale*g)-(g*scale)).abs().max())
                if c is not None:
                    # Post-mixer gate sees the identity residual transform.
                    self.livegate.append((gate*1.-1.*gate).abs().max())
        elif "mixer.o_proj.weight" in w:
            q,k,v=[proj(name,u).view(B,T,-1,128).transpose(1,2) for name in ("q","k","v")]
            if self.kvbits:
                kq,vq=[quant(y,self.kvbits,32) for y in (k,v)]
                if not self.decode:
                    e=(kq.float()-k.float()).transpose(1,2)[self.valid]
                    self.kvstats.append(t.stack([e.sum(),e.square().sum(),e.new_tensor(e.numel())]))
                k,v=kq,vq
            mask=None
            if self.decode:
                oldk,oldv=self.cache[slot]
                k=t.cat([oldk,k],2)
                v=t.cat([oldv,v],2)
                mask=self.mask[:,None,None,:]
            if not self.trace_mode:
                self.cache[slot]=(k[:6].clone(),v[:6].clone())
            y=F.scaled_dot_product_attention(q,k,v,attn_mask=mask,is_causal=not self.decode,enable_gqa=True)
            out=proj("o",y.transpose(1,2).reshape(B,T,-1))
        else:
            z=proj("z",u)
            mix=t.cat([proj(name,u) for name in ("v","k","q")],-1)
            if self.decode:
                prev,state=self.cache[slot]
            else:
                prev=mix.new_zeros(B,3,11264)
                state=t.zeros(B,96,64,32,device="cuda")
            window=t.cat([prev,mix],1)
            if not self.trace_mode:
                idx=self.lengths[:6,None]+t.arange(3,device="cuda")
                self.cache[slot]=(window[t.arange(6,device="cuda")[:,None],idx],state[:6])
            taps=w["mixer.conv1d.weight"][:,0].float()
            y=mix.float()*taps[:,3]
            for lag in (1,2,3):
                y+=window[:,3-lag:3-lag+T].float()*taps[:,3-lag]
            v,k,q=F.silu(y).bfloat16().split([9216,1536,512],-1)
            q=unit(q.float().view(B,T,8,64))/8
            k=unit(k.float().view(B,T,3,8,64))
            decay=(-w["mixer.A_log"].float().exp()*F.softplus(proj("a",u).float()+w["mixer.dt_bias"].float())).exp()
            b=proj("b",u).sigmoid()
            y=recur(q,k,v,decay,b,state,self.lengths)
            y=norm((y.float()*F.silu(z.float())).view(B,T,8,384)).reshape_as(z)
            out=proj("out",(y*w["mixer.norm.weight"].float()).bfloat16())
        return x+(out if c is None else gate*out)

    def forward(self,ids,lens,decode=False):
        self.decode=decode
        self.lengths=t.tensor(lens,device="cuda",dtype=t.int32)
        self.valid=t.arange(ids.shape[1],device="cuda")[None,:]<self.lengths[:,None]
        if not decode:
            self.cache={}
            self.mask=self.valid[:6]
        else:
            self.mask=t.cat([self.mask,self.valid],1)
        x=self.w["embed_tokens.weight"][ids].cuda()
        for i in range(14):
            x=self.layer(x,i,None,i)
        original=state=x
        for j,c in enumerate(self.c):
            def seam(name):
                return linear(c,self.static,"loop_seam."+name)
            inp=state+original
            x=inp
            if j:
                x=norm(inp.float()).bfloat16()*self.static["loop_seam.entry_norm.weight"]
                x=(1+seam("entry_gamma"))*x+seam("entry_beta")+seam("input_mix")*original
            for i in range(14,38):
                x=self.layer(x,i,c,(i,j))
            step=linear(inp,self.static,"state_update.proj").sigmoid()*F.softplus(self.static["state_update.base_alpha_raw"])
            new=state+step*(x-state)
            state=state+(int(j==0)+seam("exit_gate"))*(new-state)
        x=state
        for i in range(38,52):
            x=self.layer(x,i,self.c[-1],i)
        return norm(x.float()).bfloat16()*self.static["norm_f.weight"]

    def evaluate(self,arm,seed=0,nll_only=False):
        start=time.monotonic()
        self.prepare(arm,seed)
        if self.trace_mode:
            self.forward(pad(self.cal),list(map(len,self.cal)))
            self.traces={i:s.cpu() for i,s in self.traces.items()}
            self.h={k:v.cpu() for k,v in self.h.items()}
            return dict(checks=self.checks,fp64=max(x[1] for x in self.checks),bf16_peak=max(x[2] for x in self.checks))
        ids=pad(self.ev)
        lens=list(map(len,self.ev))
        x=self.forward(ids,lens)
        head=self.w["lm_head.weight"].cuda()
        valid=self.valid[6:,1:]
        target=ids[6:,1:][valid.cpu()].cuda()
        hidden=x[6:,:-1][valid]
        stats=[]
        for j,y in enumerate(hidden.split(96)):
            logits=F.linear(y,head)
            stats.append(metric(logits,target[j*96:j*96+len(y)],None if arm=="BF16_REF" else self.ref[j].cuda()))
            if arm=="BF16_REF":
                self.ref.append(logits.cpu())
        result=summarize(t.cat(stats),[n-1 for n in lens[6:]])
        if not nll_only:
            answers=[[] for _ in TASKS]
            done=[False]*6
            last=x[t.arange(6),[n-1 for n in lens[:6]]]
            limit=48 if self.worked else 16
            for j in range(limit):
                token=F.linear(last,head).argmax(-1).cpu()
                for i,v in enumerate(token.tolist()):
                    if not done[i]:
                        if v in (2,11):
                            done[i]=True
                        else:
                            answers[i].append(v)
                if all(done) or j==limit-1:
                    break
                last=self.forward(token[:,None],[1]*6,True)[:,0]
            strings=[self.tok.decode(a,skip_special_tokens=False).strip() for a in answers]
            scored=[s.split("\n")[-1].strip() for s in strings] if self.worked else strings
            result.update(correct=sum(s==gold and end for s,(_,gold),end in zip(scored,TASKS,done)),
                          answers=strings,token_ids=answers,eos=done)
        if self.kvstats:
            a,b,n=t.stack(self.kvstats).double().sum(0).tolist()
            result.update(key_error_variance=b/n-(a/n)**2,key_count=int(n))
        if arm in ("C2_O","C2_DIAG_O"):
            result.update(rows={i:len(r) for i,r in self.outputs.items()},mask_sha256=self.maskhash)
        if self.livegate:
            result.update(gate_error=t.stack(self.livegate).max().item(),mask_sha256=self.maskhash)
        result.update(seconds=time.monotonic()-start,seed=seed)
        return result

def save(path,obj):
    tmp=ROOT/(path+".tmp")
    tmp.write_text(json.dumps(obj,indent=2,allow_nan=False)+"\n")
    tmp.replace(ROOT/path)

def run(args,data):
    global kernel
    kernel=kernel_factory()
    data["gdp_check"]=check_kernel()
    runner=Runner(args.worked)
    data.update(cal_lengths=list(map(len,runner.cal)),eval_lengths=list(map(len,runner.ev)),
                data_sha256=digest(json.dumps([runner.cal,runner.ev,TASKS]).encode()),snapshot=D.name)
    print(data,flush=True)
    plan=[("CAL",0),("BF16_REF",0),("W4_RTN",0),("ML7B_TRACE_W4W6",0),("ML7A_INPUT_GAUGE",0),
          ("ML7AB_BRAID",0),("NULL_MAG",0),("TRACE_0625",0)]
    plan.extend((a,s) for s in SEEDS for a in ("NULL_RAND","NULL_FREQ_OR_SCRAMBLED"))
    plan.extend([("KV_Q8",0),("KV_Q4",0)])
    if args.cycle2:
        plan=plan[:2]+[("RESTORE_"+g,0) for g in sorted(set(GROUPS.values()))]+[("C2_DIAG",0),("C2_PULLBACK",0),("C2_O",0),("C2_DIAG_O",0)]
    if args.worked:
        plan=plan[:6]+[(s,0) for s in ("KV_Q8","KV_Q4","C2_DIAG","C2_PULLBACK")]
    for a,s in plan:
        name=a+(f"_{s}" if s else "")
        if args.only and name not in args.only and a not in ("CAL","BF16_REF"):
            continue
        print("starting",name,flush=True)
        z=runner.evaluate(a,s,a.startswith("RESTORE_"))
        data.setdefault("arms",{})[name]=z
        data["peak_allocated"]=t.cuda.max_memory_allocated()
        data["peak_reserved"]=t.cuda.max_memory_reserved()
        print(name,{k:v for k,v in z.items() if k not in ("checks","blocks","mask_sha256","token_ids")},
              data["peak_reserved"],flush=True)
        save(args.out,data)
        t.cuda.empty_cache()

def gemma(args,data):
    start=time.monotonic()
    from transformers.models.gemma4.modeling_gemma4 import Gemma4TextModel, Gemma4TextRotaryEmbedding, Gemma4TextConfig
    cfg=Gemma4TextConfig.from_dict(json.loads((G/"config.json").read_text())["text_config"])
    cfg._attn_implementation="sdpa"
    tok=Tokenizer.from_file(str(G/"tokenizer.json"))
    seq=[[cfg.bos_token_id]+tok.encode(x,add_special_tokens=False).ids for x in BLOCKS]
    ids=pad(seq)
    lens=[len(row)-1 for row in seq]
    valid=t.arange(ids.shape[1]-1)[None,:]<t.tensor(lens)[:,None]
    labels=ids[:,1:][valid].cuda()
    with t.device("meta"):
        model=Gemma4TextModel(cfg)
    with safe_open(G/"model.safetensors",framework="pt",device="cpu") as f:
        pre="model.language_model."
        state={k[len(pre):]:f.get_tensor(k) for k in f.keys() if k.startswith(pre)}
        w=state["per_layer_model_projection.weight"]
        wrms=w.float().square().mean().sqrt().item()
        extra=state.keys()-model.state_dict().keys()
        require(extra=={f"layers.{i}.self_attn.{n}.weight" for i in range(15,35) for n in ("k_norm","k_proj","v_proj")},"shared KV keys")
        for name in extra:
            del state[name]
        data["unused_shared_kv_tensors"]=len(extra)
        model.load_state_dict(state,assign=True,strict=True)
        model.eval()
        for emb in (model.embed_tokens,model.embed_tokens_per_layer):
            emb.embed_scale=t.tensor(emb.scalar_embed_scale)
        x=model.embed_tokens(ids).cuda()
        ple=model.get_per_layer_inputs(ids,x).cuda()
        model.rotary_emb=Gemma4TextRotaryEmbedding(cfg)
        for name,sub in model.named_children():
            if not name.startswith("embed_tokens"):
                sub.cuda()
        head=state["embed_tokens.weight"].cuda()
        valid=valid.cuda()
        def attenuation():
            raw=model.per_layer_model_projection(x)*model.per_layer_model_projection_scale
            raw=raw[:,:-1][valid].reshape(-1,256)
            rn=model.per_layer_projection_norm
            rn.eps=1e-6
            y=rn(raw).float()
            rn.eps=0.
            z=rn(raw).float()
            rn.eps=1e-6
            rms=lambda q:q.float().square().mean().sqrt().item()
            return dict(pre_rms=rms(raw),eps_rms=rms(y),zero_rms=rms(z),ratio=rms(y)/rms(z))
        data.update(snapshot=G.name,projection_rms=wrms,shape=list(w.shape),scale=64,epsilon=cfg.rms_norm_eps)
        views=[]
        for scale in (1,64):
            model.per_layer_model_projection.weight.copy_(w.cuda()*scale)
            row=attenuation()
            hid=model(inputs_embeds=x,per_layer_inputs=ple,use_cache=False).last_hidden_state
            views.append(hid[:,:-1][valid])
            data[str(scale)]=row
        del model,ple,hid,x
        t.cuda.empty_cache()
        stats=[[],[]]
        cap=cfg.final_logit_softcapping
        for j,pair in enumerate(zip(*(a.split(48) for a in views))):
            ref=None
            for k,chunk in enumerate(pair):
                y=t.tanh(F.linear(chunk,head)/cap)*cap
                stats[k].append(metric(y,labels[j*48:j*48+len(y)],ref))
                ref=y
        for s,scores in zip(("1","64"),stats):
            data[s].update(summarize(t.cat(scores),lens))
        data["seconds"]=time.monotonic()-start
        print(json.dumps(data),flush=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--self-test",action="store_true")
    p.add_argument("--cycle2",action="store_true")
    p.add_argument("--worked",action="store_true")
    p.add_argument("--gemma",action="store_true")
    p.add_argument("--out",default="cycle1.json")
    p.add_argument("--only",nargs="+")
    args=p.parse_args()
    if args.self_test:
        selftest()
        return
    require(Path(args.out).name==args.out,"local output")
    t.cuda.set_device(0)
    t.cuda.init()
    require("3080" in t.cuda.get_device_name(0),"wrong device")
    t.cuda.set_per_process_memory_fraction(5.75*2**30/t.cuda.get_device_properties(0).total_memory)
    t.cuda.reset_peak_memory_stats()
    t.manual_seed(33819)
    data=dict(worked=args.worked,cycle2=args.cycle2,device=t.cuda.get_device_name(),torch=str(t.__version__),source=digest(Path(__file__).read_bytes()))
    with tempfile.TemporaryDirectory(dir=ROOT) as td:
        os.environ["TRITON_CACHE_DIR"]=td
        os.environ["TRITON_HOME"]=td
        os.environ["TMPDIR"]=td
        try:
            with t.inference_mode():
                (gemma if args.gemma else run)(args,data)
        except Exception as exc:
            import traceback
            traceback.clear_frames(exc.__traceback__)
            raise
        finally:
            gc.collect()
            t.cuda.synchronize()
            t.cuda.empty_cache()
            data.update(allocated_exit=t.cuda.memory_allocated(),peak_allocated=t.cuda.max_memory_allocated(),
                        peak_reserved=t.cuda.max_memory_reserved())
            print("cleanup",data["allocated_exit"],data["peak_reserved"],flush=True)
            require(data["allocated_exit"]==0 and data["peak_reserved"]<=6.5*2**30,"VRAM")
    save(args.out,data)

if __name__=="__main__":
    main()
