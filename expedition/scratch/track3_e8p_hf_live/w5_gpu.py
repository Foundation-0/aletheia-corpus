"""Full-Hessian block GPTQ. Only main() reads model weights, on the HF worker."""
import ctypes
import hashlib
import itertools
import math
import os
import time
from importlib.metadata import distribution

import torch


def require(ok, why):
    if not ok:
        raise ValueError(why)


def factors(h, a):
    """Conditional 8D metrics and exact compensators for a left-to-right pass."""
    d = h.size(0)
    ha = h.double().clone()
    ha.diagonal().add_(a * ha.diagonal().mean())
    # Reverse Cholesky: H_a = U U^T, not U^T U. The trailing problem
    # after freezing a block has the trailing triangular factor of U.
    u = torch.linalg.cholesky(ha.flip((0, 1))).flip((0, 1))
    v = torch.linalg.solve_triangular(u, torch.eye(d, device=h.device, dtype=u.dtype), upper=True)
    ub = u.unfold(0, 8, 8).unfold(1, 8, 8).diagonal(dim1=0, dim2=1).permute(2, 0, 1)
    metric = ub @ ub.mT
    feedback = (-ub @ v.view(-1, 8, d)).reshape(d, d)
    return metric.float(), feedback.float()


def solve(w, metric, fb, select, tile=128):
    """select(i, target, metric_i) returns one legal vector per row."""
    work = w.clone()
    q = torch.empty_like(work)
    for lo in range(0, w.size(1), tile):
        end = min(lo + tile, w.size(1))
        residual = torch.empty_like(work[:, lo:end])
        for j in range(lo, end, 8):
            x = work[:, j:j+8]
            picked = select(j//8, x, metric[j//8])
            q[:, j:j+8] = picked
            e = x - picked
            residual[:, j-lo:j-lo+8] = e
            if j+8 < end:
                work[:, j+8:end].addmm_(e, fb[j:j+8, j+8:end])
        if end < w.size(1):
            work[:, end:].addmm_(residual, fb[lo:end, end:])
    return q


def books(w4, device):
    word = torch.arange(65536, device=device)
    j = torch.arange(8, device=device)
    digits = (word[:, None] >> (2*j)) & 3
    off = (word >> 15)[:, None]
    rect = digits.clone()
    rect[:, 7] = ((word >> 14) & 1)*2 + digits[:, :7].sum(1).remainder(2)
    rep = torch.tensor(w4.table(16), device=device)[word >> 8]
    bits = ((word[:, None] & 127) >> j) & 1
    bits[:, 7] = bits.sum(1).remainder(2)
    e8 = 2*rep*(1-2*bits) + (1-2*((word >> 7) & 1))[:, None]
    tern = torch.tensor(list(itertools.product((-1, 0, 1), repeat=8)), device=device)
    return {"int2": (2*digits-3).float(), "rect": (2*rect-2-off).float(),
            "ternary": tern.float(), 16: e8.float()}


def project_setup(book):
    # Cache b_i*b_j once. Only 36 coefficients vary with the conditional metric.
    ii, jj = torch.triu_indices(8, 8, device=book.device)
    prod = (book[:, ii]*book[:, jj]).T.contiguous()
    twice = torch.where(ii == jj, 1., 2.)
    return lambda m: (m[:, ii, jj]*twice) @ prod


def cuda_selector(book, kernel, metrics, quadratic):
    rows_per_tile, words_per_tile = 16, 128
    cols = math.ceil(len(book)/words_per_tile)
    # Compute one quadratic penalty per word and block; it does not depend on rows.
    costs = quadratic(metrics).contiguous()
    def select(i, x, h):
        lin = (2*x @ h).contiguous()
        rows = x.size(0)
        v = torch.empty((rows, cols), device=x.device)
        ix = torch.empty_like(v, dtype=torch.int32)
        kernel[(math.ceil(rows/rows_per_tile), cols)](
            lin, costs[i], book, v, ix, rows, len(book), cols,
            M=rows_per_tile, N=words_per_tile)
        winners = ix.gather(1, v.argmin(1, keepdim=True)).flatten().long()
        return book[winners]
    return select


def make_kernel():
    import triton
    import triton.language
    global tl
    tl = triton.language

    @triton.jit
    def best(L, Q, B, V, I, rows, words:tl.constexpr, cols:tl.constexpr,
             M:tl.constexpr, N:tl.constexpr):
        r = tl.program_id(0)*M + tl.arange(0,M)
        c = tl.program_id(1)*N + tl.arange(0,N)
        k = tl.arange(0,16)
        x = tl.load(L+r[:,None]*8+k[None,:], (r[:,None]<rows)&(k[None,:]<8), other=0.)
        b = tl.load(B+c[None,:]*8+k[:,None], (c[None,:]<words)&(k[:,None]<8), other=0.)
        s = tl.load(Q+c, c<words, other=float("inf"))[None,:]-tl.dot(x,b,input_precision="ieee")
        dest = r*cols+tl.program_id(1)
        tl.store(V+dest,tl.min(s,1),r<rows)
        tl.store(I+dest,tl.argmin(s,1)+tl.program_id(1)*N,r<rows)
    return best


def scaled(w4, w, kind):
    # Same row scales and deterministic weight-only grid as the previous RTN run.
    v = w4.fwht(w.float())
    rms = v.square().mean(1, keepdim=True).clamp_min(1e-16).sqrt()
    unit = (v[::max(1,len(v)//8)][:8] / rms[::max(1,len(v)//8)][:8])
    base = {"int2": .50, "ternary": 1.22, "rect": .55, 16: .26}[kind]
    grid = [base*t for t in (.70, .85, 1., 1.15, 1.35)]
    err = torch.stack([(unit-w4.euclid(unit/t, kind)*t).square().mean() for t in grid])
    scale = (rms*grid[int(err.argmin())]).half().float().clamp_min(2**-24)
    return v/scale, scale


def groups(model):
    # Only exact shared-input projections are grouped; do not average layer Hessians.
    from transformers.models.llama.modeling_llama import LlamaDecoderLayer
    out = []
    for layer in model.model.layers:
        require(isinstance(layer, LlamaDecoderLayer), "unexpected architecture")
        at, mlp = layer.self_attn, layer.mlp
        out.extend([(at.q_proj, at.k_proj, at.v_proj), (at.o_proj,),
                    (mlp.gate_proj, mlp.up_proj), (mlp.down_proj,)])
    out.append((model.lm_head,))
    actual = [m for m in model.modules() if isinstance(m, torch.nn.Linear)]
    flat = [m for ms in out for m in ms]
    require(len(flat) == len(set(flat)) and set(flat) == set(actual), "projection coverage")
    require(model.lm_head.weight.data_ptr() == model.model.embed_tokens.weight.data_ptr(), "tied head")
    return out


def calibrate(w4, model, gs, calib):
    hs = [torch.zeros((ms[0].in_features,)*2, device="cuda") for ms in gs]
    counts = [0]*len(gs)
    def hook(i):
        def collect(mod, args):
            x = args[0].reshape(-1, mod.in_features).float()
            hs[i].addmm_(x.T, x)
            counts[i] += len(x)
        return collect
    handles = [ms[0].register_forward_pre_hook(hook(i)) for i,ms in enumerate(gs)]
    try:
        for b in calib.split(4):
            # The final normalized states are the head inputs; skip unused vocab logits.
            h = model.model(b, use_cache=False).last_hidden_state
            hook(len(gs)-1)(model.lm_head, (h,))
    finally:
        for handle in handles:
            handle.remove()
    require(all(n == 128*512 for n in counts), "missing calibration tokens")
    for i,h in enumerate(hs):
        # R^T (X^T X / N) R equals measuring (XR)^T (XR) / N.
        rot = w4.fwht(w4.fwht(h/counts[i]).T.contiguous())
        hs[i] = ((rot+rot.T)*.5).contiguous()
    return hs


def score(model, test, ref, baseline):
    sums = torch.zeros(3, device="cuda", dtype=torch.float64)
    for i,b in enumerate(test.split(4)):
        z = model(b[:, :-1], use_cache=False).logits.float().log_softmax(-1)
        if baseline:
            ref.append(z.cpu())
        p = z if baseline else ref[i].to(z.device)
        sums[0] -= z.gather(-1, b[:, 1:, None]).sum(dtype=torch.float64)
        sums[1] += (p.exp()*(p-z)).sum(dtype=torch.float64)
        sums[2] += (p.argmax(-1) == z.argmax(-1)).sum()
    nll, kl, matches = sums.tolist()
    n = test.numel()-len(test)
    require(n == 8192 and all(map(math.isfinite, (nll, kl, matches))), "invalid scores")
    return dict(ppl=math.exp(nll/n), kl=kl/n, top1=int(matches), targets=n)


def measured(w4, fn):
    with w4.Meter() as meter:
        result = fn()
    m = meter.result(1)
    return result, dict(seconds=m["wall_s"], watts=m["nvml_avg_power_w"],
                        wh=m["energy_j_per_tok"]/3600, samples=m["nvml_samples"])


@torch.inference_mode()
def main():
    import wave4 as w4
    import numpy as np
    import cupy as cp
    import pynvml as nv
    from transformers import AutoModelForCausalLM, AutoTokenizer
    require(os.environ.get("HF_HUB_DISABLE_XET") == "1" and torch.cuda.is_available(), "remote CUDA only")
    nvrtc = distribution("nvidia-cuda-nvrtc-cu12").locate_file("nvidia/cuda_nvrtc/lib")
    ctypes.CDLL(str(nvrtc/"libnvrtc.so.12"), mode=ctypes.RTLD_GLOBAL)
    nv.nvmlInit()
    w4.nv, w4.handle, w4.torch, w4.cp, w4.np = nv, nv.nvmlDeviceGetHandleByIndex(0), torch, cp, np
    w4.nearest = cp.RawKernel(w4.ENCODER, "nearest")
    w4.lut = {16: cp.asarray(w4.table(16), dtype=cp.int8)}
    torch.manual_seed(w4.SEED)
    torch.backends.cuda.matmul.allow_tf32 = False
    kernel = make_kernel()
    code = books(w4, "cuda")
    require(hashlib.sha256(code[16].char().cpu().numpy().tobytes()).hexdigest() == w4.HASHES[16],
            "decoder digest")
    quads = {k: project_setup(b) for k,b in code.items()}
    for k,b in code.items():
        x = torch.randn(17, 8, device="cuda")
        h = torch.randn(8, 8, device="cuda")
        h = h.T @ h + .15*torch.eye(8, device="cuda")
        picked = cuda_selector(b,kernel,h[None],quads[k])(0,x,h)
        err = x[:,None,:]-b
        oracle = ((err@h)*err).sum(2).amin(1)
        require(torch.allclose((((x-picked)@h)*(x-picked)).sum(1),oracle,rtol=2e-5,atol=2e-5),
                f"weighted GPU encoder {k}")
    print("GPU_PREFLIGHT", torch.cuda.get_device_name(), flush=True)
    tok = AutoTokenizer.from_pretrained(w4.MODEL, revision=w4.MODEL_REV)
    calib = w4.windows(w4.corpus(tok, "train"), 128, 512, w4.SEED+1)
    test = w4.windows(w4.corpus(tok, "test"), 128, 65, w4.SEED)
    model = AutoModelForCausalLM.from_pretrained(w4.MODEL, revision=w4.MODEL_REV,
                                                torch_dtype=torch.float16).cuda().eval()
    gs = groups(model)
    master = {m:m.weight.clone() for ms in gs for m in ms}
    count = sum(w.numel() for w in master.values())
    require(count == 361758720, "different quantized scope from RTN")
    ref = []
    fp, sm = measured(w4, lambda: score(model, test, ref, True))
    w4.emit("ARM", dict(arm="fp16", quant=None, score=sm, **fp))
    require(abs(fp["ppl"]-36.965) < .05, "FP16 baseline mismatch")
    hs, cm = measured(w4, lambda: calibrate(w4, model, gs, calib))
    w4.emit("CALIBRATION", dict(sequences=128, length=512, meter=cm,
                                train_sha=hashlib.sha256(calib.cpu().numpy().tobytes()).hexdigest(),
                                test_sha=hashlib.sha256(test.cpu().numpy().tobytes()).hexdigest()))
    for name, kind, a in [("int2", "int2", .01), ("rect", "rect", .01), ("e8p01",16,.01),
                          ("ternary","ternary",.01), ("e8p15",16,.15), ("e8pTiny",16,1e-6)]:
        def quantize():
            for ms, h in zip(gs, hs):
                metric, fb = factors(h, a)
                select = cuda_selector(code[kind], kernel, metric, quads[kind])
                pairs = [scaled(w4,master[m],kind) for m in ms]
                q = solve(torch.cat([u for u,_ in pairs]),metric,fb,select)
                for m, p, (_,s) in zip(ms, q.split([m.out_features for m in ms]), pairs):
                    m.weight.copy_(w4.fwht(p*s))
        _, qm = measured(w4, quantize)
        scores, sm = measured(w4, lambda: score(model, test, ref, False))
        w4.emit("ARM", dict(arm=name, a=a, quant=qm, score=sm, code_bpw=2., **scores))
    print("COMPLETE", flush=True)


if __name__ == "__main__":
    main()
