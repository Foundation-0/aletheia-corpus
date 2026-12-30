"""One-time CPU-only registration. Never overwrite an existing study."""
import hashlib
import json
import time
from pathlib import Path

home = Path.home()
previous = Path('../astra18_triton_lfm3_graph')
sources = json.loads((previous/'PREREGISTRATION.json').read_text())['sources']
files = {k:v for k,v in sources.items() if 'wikitext' in k}
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
if len(files)!=3 or any(sha(home/k)!=v for k,v in files.items()):
    raise RuntimeError('WikiText split mismatch')
for p in ['.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py',
          '.cache/uv/archive-v0/X8UZq4GYaYf9MKdl/pynvml.py']:
    files[p]=sha(home/p)
block = (3*128+128)*129+256*129+128*257+2*256
wiki = 256*128+4*block+256+256*129
plan = dict(
    study='ASTRA-21', sealed_ns=time.time_ns(), home_sha256=files,
    inspected_sha256={str(previous/k):sha(previous/k) for k in ['triton_dilated_solve.py','e1.py','e2.py','ASTRA18_GPU_REPORT.md']},
    seeds=[21017,21043,21089], lengths=[64,128,256,512,1024], delays=[1,2,4,8,16,32],
    arms=['CausalAttn-SDPA','RealDilated-1Step','ComplexSpinor-1Step','Hybrid-Spinor+LocalAttn'],
    params_per_arm=dict(wiki=wiki,joint=wiki+32*128+32*129),
    architecture=[
      'Independent models per seed and Wiki length, and one joint model per arm and seed. Same CPU torch.manual_seed(seed), default initialization and identical named tensors per comparison. Untied 256 x 128 input, 128 to 256 output. Joint adds 32 input rows and a separate 128 to 32 output. Affine biases throughout.',
      '4 pre-LN residual blocks width 128. Linear 128 to 384 Q,K,V, mixer then 128 to 128 output, separate pre-LN 128 to 256 to 128 SiLU MLP. Final LN. No dropout.',
      'A: four 4-head causal Flash SDPA layers, head width 32, RoPE base 10000. R and C: no attention. Delays by channel half within each layer [(1,2),(4,8),(16,32),(1,1)]. H: first three C layers then one full causal A layer (LocalAttn label only).',
      'R: independent channel w=.999 sigmoid(1+k). C: adjacent pairs w=.999 sigmoid(1+k_even) exp(i*pi*tanh(k_odd)). Both use v=V, z=w*z[t-d]+v with zero history, mixer output SiLU(Q)*z. Fixed-size ring per layer. One Triton scan launch per entire layer bank and direction. Projections, layouts, coefficient generation, gating, cache handling are separate.',
      'FP32 parameters, autocast BF16 linear layers, BF16 Flash SDPA, FP32 scan, RoPE arithmetic, loss and optimizer. TF32 off. No compile or graphs. Fused AdamW .002, (.9,.999), eps 1e-8, decay .01, global grad norm clip 1. Discard 4 warmup updates on a throwaway model. Reset, use last update only. Rotate arm order left by (length index + seed index) mod 4 (joint length index 5).'],
    wiki=dict(steps=128, tokens_per_step=2048,
      data='WikiText-2 raw v1 official parquet splits. Discard blank text rows and newline-join within split, UTF-8. Python Random(1000*seed+T), randrange(len(split)-T) offsets of T+1 consecutive bytes, 128*2048/T train, 32 validation, 64 test, in order. Next-byte CE in nats, equally weighted window means. Same resident batches across arms.'),
    joint=dict(steps=512,train_length=64,test_lengths=[64,128,256,512],
      data='Same corpora. Random(1000*seed+7) Wiki 8192 train windows T=64 then 32 validation and 64 test per T in increasing order. Independent Random(seed+10000), 8192 pairs phase=randrange(32), speed=2*randrange(8)+1. x[t]=(phase+t*speed)%32, inputs +256. Sum Wiki and oscillator mean CE, 16+16 rows per update. Test all 256 phase-major pairs each T. Report teacher-forced CE including ambiguous first target, correct/total after first target, and closed-loop greedy exact sequences from 2 symbols through x[T]. No unseen-frequency claim.'),
    decode=dict(lengths=[512,1024],steps=32,
      method='First Wiki test row. Batch 1, prime first T-1 positions outside timing, input position T-1 then feed argmax back, 32 bytes at context lengths T..T+31. Full growing per-attention-layer K,V stored in preallocated buffers, one new query with SDPA over written prefix only, no causal mask on single query. Per-scan-layer ring updated in place. Prefix and allocation excluded for all. Warm up one block. Repeat from identical primed state, synchronize each measured block, accumulate active time >=0.65 s. Include host dispatch, exclude copies to host. Compare first cached logit vector to parallel full-context eval as a diagnostic.'),
    numerical=dict(
      input='For each T,d homogeneous complex case, NumPy default_rng(210000+100*T+d), four pairs. Draw uniform [-.2,.2] v, uniform [.05,.999] radius, uniform [-pi,pi] angle, uniform [-1,1] cotangent g in order, pair-major, time, component last. Set last pair radius .999 and phase 2pi/32. Cast v,w,g to FP32. Also cover mixed banks and real paths.',
      reference='CPU complex128 (double components) explicit dense triangular solve and autograd with real and imaginary inputs. Independent CPU sequential FP64 replay including analytic adjoint and ring. Relative infinity = maximum absolute error divided by maximum absolute reference per lane and component (floor 1e-30). Full Triton incremental rollout vs parallel max absolute. Record compiled register/spill/shared counts.'),
    telemetry='Guard each GPU worker with requested python, flags, 12 GiB idle GPU timeout 900. Triton 3.9.0. pynvml GPU0 board power polls ~5 ms plus synchronized interval endpoints, trapezoid on monotonic ns, no idle subtraction. Train includes forward, backward, clipping, optimizer. Record raw traces, interval J, W, J/token, tokens/J and Wh. Aggregate tokens/J by sums. Whole-worker telemetry separate. Require finite results, all intervals observed, allocation zero after cleanup, nvidia-smi <50 MiB after worker exit. Keep failed attempts, allow implementation or infrastructure fixes with no changed design or completed-cell selection.',
    gates={
      'A.forward':'All homogeneous T,d vs both references <1e-5 per real and imaginary relative infinity.',
      'A.vjp':'All homogeneous T,d vs both references <1e-4 each of dv.real, dv.imag, dw.real, dw.imag.',
      'A.ring':'All homogeneous T,d full GPU incremental and independent CPU ring vs GPU scan max absolute <1e-5.',
      'A.resources':'One scan per bank per direction, 0 spills and 0 shared bytes for every compiled scan/VJP including model banks.',
      'B.match':'All cells complete, finite, parameter counts exactly as planned, identical initial parameters, embeddings and batches within comparisons, valid telemetry and cleanup.',
      'B.race':'For each R,C,H vs A separately, each of Wiki test NLL, train ms/step, train tok/J, decode ms/byte, decode tok/J passes only on strict wins at every seed and measured T. Overall dominance per arm requires all five plus A and B.match. T* per metric = smallest measured T with strict paired wins on all seeds there and at every larger measured T. Also report joint five-metric T* on intersection of lengths. No interpolation.',
      'B.osc_exact':'Per arm, all 256 greedy sequences correct at every test length on all 3 seeds.',
      'B.osc_unique':'C exact and both R and A miss at least one sequence at T=512 on each seed.',
      'C.audit':'Independent CPU receipt, input and numerical replay plus unrounded verdict audit. Byte-identical audit output for -I -B, -I -O -B, -I -B -W error. >=100 targeted negative controls, 100% killed, 0 survivors.'})
f=Path('PREREGISTRATION.json')
with f.open('x') as stream:
    json.dump(plan,stream,indent=2,sort_keys=True)
    stream.write('\n')
with Path('PREREGISTRATION.sha256').open('x') as stream:
    print(sha(f),'',f,file=stream)
print(plan['params_per_arm'],sha(f),plan['sealed_ns'])
