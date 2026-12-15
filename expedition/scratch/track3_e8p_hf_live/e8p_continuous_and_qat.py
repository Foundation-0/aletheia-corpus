"""Wave 4. --unit is stdlib-only; --gpu requires the remote CUDA environment."""
import ast
import hashlib
import itertools
import json
import math
import os
import random
import sys
import threading
import time
from pathlib import Path


SEED = 71512
MODEL = "HuggingFaceTB/SmolLM2-360M"
MODEL_REV = "f8027fd0eaeea54caa13c31d31b9fdc459c38b49"
DATA_REV = "b08601e04326c79dfdd32d625aee71d232d685c3"
MASKS = (241, 242, 244, 248, 55, 87, 103, 151, 167, 199, 59, 91, 107, 155, 171,
         203, 61, 93, 109, 157, 173, 206, 62, 94, 110, 158, 174, 236, 115)
HASHES = {16: "75e970f6e8438d913c4b32623a0823bdd86a8ce08c3aab6d747cbd2d56844880",
          12: "bc5cead96e103c0b0c8a2fd1b38354a136f0c3eacfd8e6c1b60f4614ee01f923"}


def check(cond, message):
    if not cond:
        raise ValueError(message)


def table(bits):
    base = ([x for x in itertools.product((1, 3, 5), repeat=8) if sum(t*t for t in x) <= 40]
            if bits == 16 else [(1,)*8])
    masks = MASKS if bits == 16 else [1 << j for j in range(8)] + [3 << j for j in range(7)]
    base.extend(tuple(1+2*((m >> j) & 1) for j in range(8)) for m in masks)
    return [r[:7]+(r[7]*(1-2*((sum(r)//2) % 2)),) for r in base]


def decode(t, w):
    s = w & 127
    signs = s | ((s.bit_count() % 2) << 7)
    return [2*v*(1-2*((signs >> j) & 1)) + (1 if not w & 128 else -1)
            for j, v in enumerate(t[w >> 8])]


def ihad(row):
    x = list(row)
    h = 1
    while h < len(x):
        for i in range(0, len(x), 2*h):
            for j in range(i, i+h):
                a, b = x[j], x[j+h]
                x[j], x[j+h] = a+b, a-b
        h *= 2
    return x


def unit():
    check(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "local GPU must be hidden")
    check(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(Path(__file__).read_text()))),
          "bare assert in script")
    hashes = {}
    for bits, expected in HASHES.items():
        t = table(bits)
        check(len(t)*8 == (1 << (bits-5)), "decoder footprint")
        raw = bytes(c % 256 for w in range(1 << bits) for c in decode(t, w))
        hashes[bits] = hashlib.sha256(raw).hexdigest()
        check(hashes[bits] == expected, "Wave-2/3 wire mismatch")
    for d in (256, 512):
        for i in range(d):
            e = [int(j == i) for j in range(d)]
            check(ihad(ihad(e)) == [d*z for z in e], "H^T H != dI")
    print(json.dumps(dict(books=hashes, fwht_exact=[256, 512], bare_asserts=0), sort_keys=True))


# Each warp chooses one wire word. For fixed representative and shift, the best
# sign pattern is separable except for parity: repair the cheapest single flip.
ENCODER = r'''
extern "C" __global__ void nearest(const float* x, const signed char* t, float* out,
                                    int n, int reps) {
  int lane=threadIdx.x&31, g=(blockIdx.x*blockDim.x+threadIdx.x)>>5;
  if(g>=n) return;
  float best=1e30f; int win=0;
  for(int r=lane;r<reps;r+=32) for(int sh=0;sh<2;sh++){
    float cost=0, least=1e30f; int mask=0, idx=0;
    #pragma unroll
    for(int j=0;j<8;j++){
      float a=x[g*8+j]-(1-2*sh), b=2*t[r*8+j];
      float prod=a*b, delta=fabsf(a)-fabsf(b); cost+=delta*delta;
      mask|=(prod<0)<<j;
      if(fabsf(prod)<least){least=fabsf(prod);idx=j;}
    }
    if(__popc(mask)&1){cost+=4*least;mask^=1<<idx;}
    int word=(r<<8)|(sh<<7)|(mask&127);
    if(cost<best || (cost==best && word<win)){best=cost;win=word;}
  }
  for(int off=16;off;off>>=1){
    float v=__shfl_down_sync(0xffffffff,best,off);
    int w=__shfl_down_sync(0xffffffff,win,off);
    if(v<best || (v==best && w<win)){best=v;win=w;}
  }
  win=__shfl_sync(0xffffffff,win,0);
  if(lane<8){int s=win&127, neg=lane==7?(__popc(s)&1):((s>>lane)&1);
    out[8*g+lane]=2*t[(win>>8)*8+lane]*(1-2*neg)+(win&128?-1:1);}
}
'''


def widths(d):
    result = []
    for w in (512, 256, 128, 64, 32, 16, 8):
        result.extend([w]*(d//w))
        d %= w
    check(d == 0, "incomplete 8-vector")
    return result


def fwht(x):
    parts, start = [], 0
    for w, ws in itertools.groupby(widths(x.shape[-1])):
        total = w*len(list(ws))
        v = x[..., start:start+total].contiguous()
        shape = v.shape
        h = 1
        while h < w:
            a, b = v.reshape(-1, 2, h).unbind(1)
            v = torch.stack((a+b, a-b), dim=1)
            h *= 2
        parts.append(v.reshape(shape)*(w**-0.5))
        start += total
    return parts[0] if len(parts) == 1 else torch.cat(parts, dim=-1)


def euclid(x, kind):
    if kind == "int2":
        return (x/2+1.5).round().clamp(0, 3)*2-3
    if kind == "ternary":
        return x.round().clamp(-1, 1)
    if kind == "rect":
        shape = x.shape
        v = x.reshape(-1, 8)
        best = None
        for off in (-2, -3):
            f = (v-off)/2
            a = f.round().clamp(0, 3)
            e = a-f
            up = (1+2*e).masked_fill(a == 3, float("inf"))
            dn = (1-2*e).masked_fill(a == 0, float("inf"))
            j = torch.minimum(up, dn).argmin(1, keepdim=True)
            repair = a.sum(1, keepdim=True).remainder(2)*torch.where(up < dn, 1., -1.).gather(1, j)
            a.scatter_add_(1, j, repair)
            q = 2*a+off
            if best is None:
                best = q
            else:
                best = torch.where(((v-q).square().sum(1) < (v-best).square().sum(1))[:, None], q, best)
        return best.reshape(shape)
    v = x.contiguous()
    out = torch.empty_like(v)
    reps = lut[kind]
    n = v.numel()//8
    with cp.cuda.ExternalStream(torch.cuda.current_stream().cuda_stream):
        nearest(((n+3)//4,), (128,), (cp.asarray(v.detach()), reps, cp.asarray(out),
                                       np.int32(n), np.int32(len(reps))))
    return out


def pc_round(v, H):
    """Exhaustive FP32 score over all 65536 words; H is the measured 8x8 block, not its diagonal."""
    rows, d = v.shape
    ans = torch.empty_like(v)
    b = book16
    for lo in range(0, d//8, 16):
        h = H[lo:lo+16]
        g = len(h)
        u = v[:, 8*lo:8*(lo+g)].reshape(rows, g, 8).transpose(0, 1)
        lin = (2*torch.bmm(u.contiguous(), h)).contiguous()
        quad = ((b @ h)*b).sum(-1).contiguous()
        ix = pc_min(lin, quad, b)
        ans[:, 8*lo:8*(lo+g)] = b[ix].transpose(0, 1).reshape(rows, -1)
    return ans


def quant(w, kind, rotate=True, H=None, mult=None):
    v = fwht(w.float()) if rotate else w.float()
    rms = v.square().mean(1, keepdim=True).clamp_min(1e-16).sqrt()
    u = v/rms
    if mult is None:
        # Same deterministic weight-only scale search, no eval text used.
        sub = u[::max(1, len(u)//8)][:8]
        base = {"ternary": 1.22, "int2": .50, "rect": .55, 16: .26, 12: .36}[kind]
        grid = [base*k for k in (.70, .85, 1., 1.15, 1.35)]
        errs = torch.stack([(sub-euclid(sub/s, kind)*s).square().mean() for s in grid])
        mult = grid[int(errs.argmin())]
    scale = (rms*mult).half().float().clamp_min(2**-24)
    u = v/scale
    if H is None:
        # Bound temporary buffers, particularly for rectangular parity repair.
        q = torch.cat([euclid(t, kind) for t in u.split(max(1, 1048576//u.shape[1]))])
    else:
        q = pc_round(u, H)
    out = q*scale
    return (fwht(out) if rotate else out).to(w.dtype)


def emit(tag, obj):
    print(tag+" "+json.dumps(obj, sort_keys=True, allow_nan=False), flush=True)


class Meter:
    def __enter__(self):
        torch.cuda.synchronize()
        self.samples = []
        self.stop = threading.Event()
        self.start = time.monotonic()
        self.sample()
        def loop():
            while not self.stop.wait(.05):
                self.sample()
        self.worker = threading.Thread(target=loop)
        self.worker.start()
        return self

    def sample(self):
        self.samples.append((time.monotonic(), nv.nvmlDeviceGetPowerUsage(handle)/1000))

    def __exit__(self, *_):
        torch.cuda.synchronize()
        self.stop.set()
        self.worker.join()
        self.sample()

    def result(self, n):
        secs = self.samples[-1][0]-self.samples[0][0]
        energy = sum((b-a)*(x+y)/2 for (a,x),(b,y) in zip(self.samples,self.samples[1:]))
        return dict(wall_s=secs, nvml_avg_power_w=energy/secs, energy_j_per_tok=energy/n,
                    tokens_per_s=n/secs, nvml_samples=len(self.samples), tokens=n)


def corpus(tokenizer, split):
    from huggingface_hub import hf_hub_download
    import pyarrow.parquet as pq
    path = hf_hub_download("Salesforce/wikitext", f"wikitext-2-raw-v1/{split}-00000-of-00001.parquet",
                           repo_type="dataset", revision=DATA_REV)
    text = "\n\n".join(pq.read_table(path, columns=["text"]).column(0).to_pylist())
    return torch.tensor(tokenizer.encode(text, add_special_tokens=False), device="cuda")


def windows(tokens, count, length, seed):
    ids = random.Random(seed).sample(range(len(tokens)//length), count)
    return tokens[:len(tokens)//length*length].view(-1, length)[ids]


def budget(entries, total):
    # Ternary is physically packable at 5 trits/byte with row padding. Scale: fp16/row.
    data = scales = count = 0
    for rows, cols, k in entries:
        count += rows*cols
        if k == "ternary":
            data += rows*((cols+4)//5)
        else:
            bits = {16: 16, 12: 12, "int2": 16, "rect": 16}[k]
            data += rows*((cols//8*bits+7)//8)
        scales += 2*rows
    lookup = sum({16: 2048, 12: 128, "rect": 524288}.get(k, 0) for k in {e[2] for e in entries})
    return dict(parameters=total, quantized=count, code_bytes=data, scale_bytes=scales,
                decoder_lut_bytes=lookup, dense16_bytes=2*(total-count),
                effective_all_bpw=8*(data+scales+lookup+2*(total-count))/total,
                code_bpw=data*8/count if count else None)


def experiment_a(model, test, train):
    model.eval()
    mats = [(n,m) for n,m in model.named_modules() if isinstance(m, torch.nn.Linear)]
    check(any(n == "lm_head" for n,m in mats), "missing tied head")
    check(model.lm_head.weight.data_ptr() == model.model.embed_tokens.weight.data_ptr(), "untied head")
    master = {n:m.weight.detach().clone() for n,m in mats}
    total = sum(p.numel() for p in model.parameters())
    test = windows(test, 128, 65, SEED)
    calib = windows(train, 16, 64, SEED+1)
    hs, hooks = {}, []
    for n,m in mats:
        def hook(_m, args, name=n):
            x = fwht(args[0].float()).reshape(-1, args[0].shape[-1]//8, 8).transpose(0,1)
            gram = torch.bmm(x.transpose(1,2), x)/1024
            hs[name] = hs.get(name, 0)+gram
        hooks.append(m.register_forward_pre_hook(hook))
    for b in calib.split(4):
        model(b, use_cache=False)
    for h in hooks:
        h.remove()
    for n in hs:
        hs[n] += .15*torch.eye(8, device="cuda")
    ref = []
    result = {}
    for arm in ("fp16", "ternary", "int2", "rect", "e8p16", "none", "hybrid", "pc"):
        entries = []
        start = time.monotonic()
        if arm != "fp16":
            for n,m in mats:
                k = (12 if ".mlp." in n else 16) if arm == "hybrid" else (
                    arm if arm in ("ternary","int2","rect") else 16)
                w = master[n]
                m.weight.copy_(quant(w, k, arm != "none", hs[n] if arm == "pc" else None))
                entries.append((*w.shape, k))
        torch.cuda.synchronize()
        setup = time.monotonic()-start
        sums = torch.zeros(3, device="cuda", dtype=torch.float64)
        with Meter() as meter:
            for i,b in enumerate(test.split(4)):
                z = model(b[:, :-1], use_cache=False).logits.float().log_softmax(-1)
                if arm == "fp16":
                    ref.append(z.cpu())
                p = ref[i].to("cuda") if arm != "fp16" else z
                sums[0] -= z.gather(-1, b[:,1:,None]).sum(dtype=torch.float64)
                sums[1] += (p.exp()*(p-z)).sum(dtype=torch.float64)
                sums[2] += (z.argmax(-1) == p.argmax(-1)).sum()
        nll, kl, match = (sums/(128*64)).tolist()
        result[arm] = dict(nll=nll, ppl=math.exp(nll), kl=kl, top1_match=match,
                           quant_wall_s=setup, budget=budget(entries,total), **meter.result(128*64))
        emit("A", {arm:result[arm]})
    return result


def experiment_b(train, val, vocab):
    from transformers import LlamaConfig, LlamaForCausalLM
    import torch.nn.functional as F
    cfg = LlamaConfig(hidden_size=256, intermediate_size=1024, num_hidden_layers=3,
                      num_attention_heads=4, num_key_value_heads=4, vocab_size=vocab,
                      tie_word_embeddings=True, attention_dropout=0., use_cache=False)
    batches = windows(train, 300*4, 65, SEED+2).view(300,4,65)
    valid = windows(val, 128, 65, SEED+3)
    results = {}
    for arm in ("dense","ternary","e8p16"):
        torch.manual_seed(SEED)
        model = LlamaForCausalLM(cfg).cuda()
        # Identical FP32 master initialization; BF16 matmuls in all arms.
        digest = hashlib.sha256()
        for p in model.parameters():
            digest.update(p.detach().cpu().numpy().tobytes())
        entries = []
        if arm != "dense":
            for n,m in model.named_modules():
                if not isinstance(m,torch.nn.Linear) or n == "lm_head":
                    continue
                def forward(x, layer=m):
                    w = layer.weight
                    with torch.no_grad():
                        if arm == "ternary":
                            s = w.abs().mean(1,keepdim=True).half().float().clamp_min(2**-24)
                            q = (w/s).round().clamp(-1,1)*s
                        else:
                            q = quant(w,16,mult=.26)
                    return F.linear(x, w+(q-w).detach())
                m.forward = forward
                entries.append((*m.weight.shape, "ternary" if arm=="ternary" else 16))
        opt = torch.optim.AdamW(model.parameters(), lr=.001, fused=True)
        with Meter() as meter:
            for step,b in enumerate(batches):
                opt.zero_grad(set_to_none=True)
                with torch.autocast("cuda", dtype=torch.bfloat16):
                    z = model(b[:,:-1]).logits
                    loss = F.cross_entropy(z.float().flatten(0,1), b[:,1:].reshape(-1))
                loss.backward()
                torch.nn.utils.clip_grad_norm_(model.parameters(),1.)
                opt.step()
                if (step+1)%100==0:
                    print("TRAIN",arm,step+1,flush=True)
        model.eval()
        with torch.no_grad(), torch.autocast("cuda",dtype=torch.bfloat16):
            losses = []
            for b in valid.split(4):
                z = model(b[:,:-1]).logits
                losses.append(F.cross_entropy(z.float().flatten(0,1), b[:,1:].reshape(-1),
                                              reduction="none").double())
            loss = torch.cat(losses).mean().item()
        results[arm] = dict(val_loss=loss, val_ppl=math.exp(loss), init_sha256=digest.hexdigest(),
                            train_steps=300, val_tokens=8192,
                            budget=budget(entries,sum(p.numel() for p in model.parameters())),
                            **meter.result(300*4*64))
        emit("B",{arm:results[arm]})
        del model, opt
    return results


def gpu():
    global torch, np, cp, nv, handle, nearest, lut, book16, pc_min
    import ctypes
    from importlib.metadata import distribution

    # The CUDA wheels keep NVRTC outside the system loader's search path.
    nvrtc_dir = distribution("nvidia-cuda-nvrtc-cu12").locate_file("nvidia/cuda_nvrtc/lib")
    ctypes.CDLL(str(nvrtc_dir / "libnvrtc.so.12"), mode=ctypes.RTLD_GLOBAL)
    import torch
    import numpy as np
    import cupy as cp
    import pynvml as nv
    import triton
    import triton.language as tl_local
    global tl
    tl = tl_local
    from transformers import AutoTokenizer, AutoModelForCausalLM
    check(torch.cuda.is_available(), "GPU required")
    torch.backends.cuda.matmul.allow_tf32 = False
    nv.nvmlInit()
    handle = nv.nvmlDeviceGetHandleByIndex(0)
    nearest = cp.RawKernel(ENCODER, "nearest")
    lut = {k:cp.asarray(table(k),dtype=cp.int8) for k in (12,16)}
    book16 = torch.tensor([decode(table16,w) for table16 in [table(16)] for w in range(65536)],
                          device="cuda", dtype=torch.float32)

    @triton.jit
    def search(L, Q, B, V, I, NR:tl.constexpr, M:tl.constexpr, N:tl.constexpr):
        # Each tile reduces its words before writing; no rows x 65536 score tensor.
        r = tl.program_id(0)*M + tl.arange(0,M)
        c = tl.program_id(1)*N + tl.arange(0,N)
        g = tl.program_id(2)
        k = tl.arange(0,16)
        x = tl.load(L+(g*NR+r[:,None])*8+k[None,:], (r[:,None]<NR)&(k[None,:]<8), other=0.)
        y = tl.load(B+c[None,:]*8+k[:,None], k[:,None]<8, other=0.)
        score = tl.load(Q+g*65536+c)[None,:]-tl.dot(x,y,input_precision="ieee")
        off = (g*NR+r)*(65536//N)+tl.program_id(1)
        tl.store(V+off,tl.min(score,1),r<NR)
        tl.store(I+off,tl.argmin(score,1)+tl.program_id(1)*N,r<NR)

    def search_all(lin, quad, b):
        g,r,_ = lin.shape
        # Head has 49152 rows; bound the tile-reduction buffers.
        if r>1024:
            return torch.cat([search_all(x.contiguous(),quad,b) for x in lin.split(1024,dim=1)],dim=1)
        val = torch.empty((g,r,512),device="cuda")
        idx = torch.empty_like(val,dtype=torch.int32)
        search[(triton.cdiv(r,16),512,g)](lin,quad,b,val,idx,r,16,128)
        return idx.gather(-1,val.argmin(-1,keepdim=True)).squeeze(-1).long()

    pc_min = search_all
    torch.manual_seed(SEED)
    x = torch.randn(16,8,device="cuda")*4
    check(torch.equal(euclid(x,16),book16[torch.cdist(x,book16,compute_mode="donot_use_mm_for_euclid_dist").argmin(-1)]),
          "remote encoder vs exhaustive")
    h = torch.randn(1,8,8,device="cuda")
    h = h.transpose(1,2)@h+.15*torch.eye(8,device="cuda")
    u = (x[:,None,:]-book16)
    oracle = ((u@h[0])*u).sum(-1).argmin(-1)
    check(torch.equal(pc_round(x,h),book16[oracle]), "remote PC vs exhaustive")
    print("GPU_PREFLIGHT",torch.cuda.get_device_name(),flush=True)
    tok = AutoTokenizer.from_pretrained(MODEL, revision=MODEL_REV)
    train, val, test = [corpus(tok,s) for s in ("train","validation","test")]
    model = AutoModelForCausalLM.from_pretrained(MODEL,revision=MODEL_REV,torch_dtype=torch.float16).cuda()
    with torch.no_grad():
        a = experiment_a(model,test,train)
    del model
    torch.cuda.empty_cache()
    b = experiment_b(train,val,len(tok))
    emit("RESULT",dict(A=a,B=b,seed=SEED,model_revision=MODEL_REV,data_revision=DATA_REV))


if __name__ == "__main__":
    if sys.argv[1:] == ["--unit"]:
        unit()
    elif sys.argv[1:] == ["--gpu"]:
        gpu()
    else:
        sys.exit("specify --unit or --gpu")
