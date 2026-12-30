"""Immutable protocol and input provenance. No torch dependency."""
import hashlib, json, os, time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
HOME=Path.home()
GUARD=HOME/'.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py'
LF=HOME/'.cache/huggingface/hub/models--LiquidAI--LFM3-1.7B/snapshots/f72dfe953f534820b0cbbbff63b003fd2d43ced5'
A16=ROOT.parent/'astra16_gpu_promotion'
T=(64,128,256,512)
D=(1,2,4,8,16,32)
C=.325
SEEDS=[18013,18041,18077]
ONE=['DilatedDiff-PyTorch','DilatedDiff-Triton','DilatedMultiScale-Triton','CausalAttn-Matched']
TWO=['H-Base','H-Adaptive-UnprecondTol','H-Direct2x2','H-Adaptive-Loose','C-Base','C-Adaptive']
ENV=dict(HF_HUB_OFFLINE='1',HF_HUB_DISABLE_TELEMETRY='1',WEIGHTS='0',PYTHONDONTWRITEBYTECODE='1',NVIDIA_TF32_OVERRIDE='0',CUDA_VISIBLE_DEVICES='0',CUBLAS_WORKSPACE_CONFIG=':4096:8',PYTORCH_CUDA_ALLOC_CONF='expandable_segments:True',TRITON_DEFAULT_FP_FUSION='1')
def need(b,msg):
    if not b: raise ValueError(str(msg))
def sha(p):
    with open(p,'rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def enc(x):
    return json.dumps(x,allow_nan=False,separators=(',',':'),sort_keys=True).encode()
def digest(x):
    return hashlib.sha256(enc(x)).hexdigest()
def read(p):
    return json.loads(Path(p).read_bytes())
def write(p,x,pretty=False):
    p=Path(p)
    tmp=p.with_suffix(p.suffix+'.tmp')
    tmp.write_bytes((json.dumps(x,allow_nan=False,indent=2,sort_keys=True).encode() if pretty else enc(x))+b'\n')
    tmp.replace(p)
def plan():
    p=read('PREREGISTRATION.json')
    h=sha('PREREGISTRATION.json')
    need(Path('PREREGISTRATION.sha256').read_text()==h+'  PREREGISTRATION.json\n','seal')
    need(p['protocol']==sha('protocol.py') and p['guard']==sha(GUARD),'protocol pins')
    return p,h
def make():
    need(not Path('PREREGISTRATION.json').exists(),'already sealed')
    pins=read(A16/'PREREGISTRATION.json')['sources']
    for key in list(pins): need(sha(HOME/key)==pins[key],key)
    for f in ['config.json','model.safetensors','tokenizer.json','tokenizer_config.json','chat_template.jinja']:
        pins[str((LF/f).relative_to(HOME))]=sha(LF/f)
    need(pins[str((LF/'model.safetensors').relative_to(HOME))]=='135922caef64e81e52af88ede8b7c3ddaa9d6da220a9737fb3065275dbfb4330','weights')
    p=dict(study='ASTRA18',protocol=sha(__file__),guard=sha(GUARD),sources=pins,
        windows=sha(A16/'windows.json'),env=ENV,seeds=SEEDS,c=C,
        hardware='RTX 3080 Laptop GPU; torch 2.15.0+cu132, Triton 3.9.0; TF32 off. Guard each invocation --exec --min-mem-gib 8 --require-gpu-idle --timeout-seconds 900. Local files only. No weight writes or Lean.',
        kill='Invalid run if missing or nonfinite data, changed pins, allocation leak, post >50 MiB, peak RSS >=4 GiB, board or reserved >=6.5 GiB (E3 >=5), uncensored residual failure by tick 64, any measured span <250 ms or <20 readings. Keep failure logs. Infrastructure/code repairs permitted with same plan and documented restart, never select completed runs or reseal.',
        meter='NVML polling ~125Hz plus endpoints; synchronized trapezoidal GPU-board J, includes idle, excludes host. Extend fast decode/query blocks by whole repetitions until >=.32s and >=24 samples. Wall includes host dispatch. Warm up each workload. Store raw traces.',
        train='FP32 math SDPA, width 128 x 4 layers x 4 heads. AdamW fused lr .002 betas .9/.999 eps 1e-8 decay .01 clip global 1. No dropout. Paired initial seeds, rotate arm order by seed. Discard 4 warmup steps, exclude initialization, evaluation and data staging. Include forward, implicit adjoint, loss, optimizer. Mean byte CE nats. All arms independent training. No checkpoint selection.',
        E1=dict(arms=ONE,times=T,d=D,steps=128,batch_tokens=2048,
        data='WikiText-2 raw UTF8 nonblank rows joined by newline per split. Each seed + T via Python Random(1000*seed+T), uniform offsets T+1 bytes train then 32 validation then 64 test. Fresh model per T. Decode batch 1 rolling T, first test prefix, 16 greedy bytes per repetition recomputing prefix, same context policy.',
        arch='Common RoPE theta 10000, causal MHA. Diff retains ASTRA16 attention context plus mix, 64 paired coefficients a=1+.05 tanh(first), b=.19+.07 tanh(current), pre-output norm, SiLU and output projection. Attention uses standard two residual pre-LN MHA and width-128 SiLU MLP. Same parameters. Layers delays 1,2,4,8 vs 1,2,(4,8),(16,32) equal halves. ASTRA16 shift-doubling vs fused solve for each CN step x <- solve(2x+2cr)-x. Fixed 24 steps for equilibrium and implicit transpose VJP throughout, zero init, no global stopping.',
        numeric='For each T,d CPU Random(180001+100*T+d), 4 lanes iid uniform y,g in [-1,1], a in [.6,1.4], b in [-.8,.8], c=.325. Dense FP64 triangular autograd oracle. Max per-lane relative infinity error (max absolute discrepancy / max absolute reference within lane). <1e-5 forward, <1e-4 all VJP y,a,b. One launch per direction, no spilling.',
        gate='PASS requires numerical gate and at every seed x T PyTorch ms/step divided by Triton >=2, Triton/PyTorch train tok/J >=1.8 and absolute test NLL gap <.005. Else FALSIFIED. Separately multi vs attention all four metrics strict wins every cell PASS, else report by metric and no blanket win.'),
        E2=dict(arms=TWO,steps=512,times=T[:3],
        data='ASTRA16 exact Wiki windows and oscillator recipe. Torch CPU RNG seed+10000, 4 randperm(2048) epochs then 8192 T64 oscillator phase [0,31], odd speed 1..15, then 512 per evaluation length. Each step 16 Wiki+16 oscillator sum CE. ASTRA16 model D128 no RoPE, 471584 parameters. Test Wiki 256/64/64 windows, oscillator 512 each T. Same trained states also rescore with direct reference for sensitivity.',
        setup='H a=1+.05 tanh(first), b=a*(1.55+.95 tanh(current)). K=aI+bJ. gamma=-bu/(a+sqrt(a^2+b^2 u)), u=1+1/(c^2*(a^2+b^2)), Cayley midpoint as ASTRA16. True unpreconditioned relative Frobenius residual <1e-4 Base and Loose, <1e-6 Adaptive-UnprecondTol forward AND adjoint, same rule eval. Direct analytic conjugate over norm squared, zero ticks. Extra Loose tests attribution. Coupled C uses grounded (S-S^T)/2 on 128 hidden channels per token (no future time leakage), scalar mean a and b/a=1.63+.2 mean tanh; unitary sine modes signed b_eff, same gamma per mode, charge transforms and check physical residual. C-Base 1e-4 vs C-Adaptive 1e-6.',
        gate='H strict vs Base PASS iff all 3 seeds fewer ticks, time <=.8x and tok/J >=1.2x and abs test NLL change <.005 on both tasks all T. Otherwise FALSIFIED. Direct speed win iff faster and more tok/J than strict all seeds; quality separate .005 vs Base. C PASS iff fewer ticks and higher tok/J and same .005 drift gate all seeds. Loose diagnostic only.'),
        E3=dict(model=str(LF.relative_to(HOME)),seed=18091,depths=[4,8,16,32,64],tasks=['reach','distance','cycle','S4'],modes=['canonical','S_perm','S_relabel','S_interleave'],
        cases='7 contrast pairs/task/depth (280 distinct instances, 1120 serialized). Seeded path swaps preserving directed degrees and weight bag; DAG vs directed cycle; adjacent noncommuting S4 swaps. Compare canonical to each other serialization on parsed value (invalid=one null symbol). Contrast requires both correct per rendering. Independent certificate checks. Host exact typed ASCII only at byte zero, entire input consumed; else live BF16 LFM3 fallback.',
        base='Local BF16 eval, native tokenizer chat template thinking off. Task instruction plus two examples, greedy cached batch 1 up to 12 new tokens or EOS/newline; exact stripped decimal answer, S4 four digits images. Include prompt encoding, generation, parsing; router includes parsing solving and verification. One suite per arm, repeat short blocks. Board-only energy. No generated witness requested from base; record answer correctness separately.',
        text='First 32 Wiki and first 32 MBPP test rows from ASTRA16 windows, batched by 4, full logits including padding, bitwise compare separate paired calls. Time 16 paired blocks per corpus alternating AB/BA with identical resident inputs after warmup; equal call counts within pair, >=16 calls, aggregate ratio of sums over both corpora. Includes header check, excludes common encoding.',
        fuzz='512 unique payloads, 16 families x32 including truncation, bounds, weights, huge N, prose, comment, string, controls, invalid bytes, duplicate keys, empty graph and loop. Check all fallback logits vs standalone, all valid results independently certified.',
        gates='3a PASS iff no bit mismatches and pooled overhead <.02 (stretch <.01), PARTIAL latency-only miss. 3b PASS iff 100% certified, 0 flips, 100% contrasts, accuracy lift >=.30 and J/query ratio >=20. 3c PASS iff 512/512 handled, no false intercepts, no invalid witness, exact fallback logits. Other misses FALSIFIED.'),
        replay='CPU offline audit, >=80 semantic mutations all killed; -I -B / -I -O -B / -I -B -W error identical bytes. Raw receipts pinned. 2400 s cap; incomplete evidence PARTIAL.')
    p['sealed_ns']=time.time_ns()
    write('PREREGISTRATION.json',p,True)
    Path('PREREGISTRATION.sha256').write_text(sha('PREREGISTRATION.json')+'  PREREGISTRATION.json\n')
    for f in ['PREREGISTRATION.json','PREREGISTRATION.sha256','protocol.py']: Path(f).chmod(0o444)
    print(plan()[1])
if __name__=='__main__': make()
