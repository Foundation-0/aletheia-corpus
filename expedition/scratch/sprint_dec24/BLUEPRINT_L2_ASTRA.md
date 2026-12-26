# L2 ASTRA | Can one vocabulary read verify a token and draft the next one?

Independent engineering proposal · 24 Dec 2026 · decision before spending · no new GPU measurements, training, charges or uploads. The numbers below are reproducible conditional targets. Only the explicitly attributed V5 and S52 numbers are local observations.

**Fund one falsification experiment.** Freeze a dense W4A16 Qwen2.5-1.5B-Instruct. For every possible verification exit, project the target and four draft basis vectors through the *same resident tile* of the tied FP16 output matrix. After the target chooses a token, condition the draft by combining four vectors of scores. Verify that draft on the next round. This moves the dependency on an unknown discrete token past a 466,747,392-byte matrix read. It does not move it past verification. Call the method **late conditioning** here.

The candidate is N1. The bet is a useful scheduling identity under a small learned rank constraint, with testable savings on top of good W4. It has a hard two-token limit. A win at low concurrency would matter for small local agents. There is no evidence of strict dominance across all batches, no reason to promise 8–11×, and no basis to claim N2 today. Release a negative result if the idea loses.

**Read this first.** At batch one, laptop / L40S / H200 decode targets are 232.1 / 510.7 / 1,571.5 tok/s and .33601 / .50912 / .31180 gross J/token at 55% draft acceptance. At 960 input and 128 output tokens that falls to 174.9 / 429.6 / 1,302.6 output tok/s including prefill. The highest-risk assumption is learning enough next-token behavior with a rank-four conditional effect. Spend at most $2 on that test before any teacher generation. Section 3 fixes the entire gate in advance.

## 1. Comparative matrix and physical ceilings

### What survived inspection

Under `gpu_async_hardware_mcp/`, I checked the following against the brief.

* `kernels_v5.py:67–158` (SHA-256 `d73241f99fd7e1855875bbedc531ed938fa16a1bc232ff97a2028ddb21d812ea`) stripes 128 outputs into 16 words per input row. The actual B=1 loop steps K by 16 per split, with **two warps** and eight 16×16 FP32 accumulators. B>1 uses BN=64, BK=32, two warps except four at B=32. Group size 128, output tile 128 and K tile are distinct. Lines 161–179 fuse activation, threshold and optional compaction. Down projection is another launch. `bench_v5.py:15–27` routes at B≤2. BK=128/four warps is an ablation below.
* `qwen_v5.py:15–55,71–100,131–159` (SHA-256 `e2dce7fc7086a22674e37f94f0c4d0853fd23ff00aeb67205c7c67933c35ac23`) and `kernels_v5.py:195–212` implement real column feedback. With block Hadamard H, Z=XH, G=ZᵀZ/n+0.01 mean(diag(ZᵀZ/n))I=UUᵀ by reverse Cholesky, R=U⁻¹. On rotated weights WH, refit s six times starting at 1.5 mean absolute value, keeping |w|>s/2. Quantize to −s,0,s. For column i subtract ((wᵢ−qᵢ)/Rᵢᵢ)Rᵢ,: including all later panels via addmm. Codes 0,1,2 pack four consecutive inputs per byte. The eval decodes weights and uses F.linear. A native packed ternary speed result cannot be inferred. W4 uses a separate clip search in `qwen_v4.py:37–57`.
* `GPU_ASYNC_HARDWARE_MCP_V5_REAL_QWEN_REPORT.md` records **overall FAIL** despite genuine projection wins. B=1 FP16 / dense W4 / routed W4 took 8.04449 / 3.75524 / 2.65137 ms. Dense effective bandwidth was 179.90 GB/s. 3.03409× and 9.7812× EDP exclude attention, head, norms, embeddings and residuals. The 600 shuffled-mask draws concern quality, not timing. The packed KL, Cool saving and paired overhead gates failed. Dense / full W4 / routed-35 / protected ternary PPL were 15.3002 / 17.9422 / 19.9486 / 84.5502 on the base-model fixture. The new Instruct run inherits none of those scores.
* Treat co-activation and union results as empirical exclusions for this sprint. No universal neuron slicing, no remask scheduler, no frame pooling or ungated decay. Keep the laptop exclusive, with no heavy CPU co-run.

### Rank the bets before seeing data

N0 denotes a known mechanism, N1 an engineering or empirical advance worth testing, N2 a genuinely distinct mechanism with evidence after checking prior art. Scores are ordinal 1–5 in order of potential useful throughput/energy, retained quality, and likelihood of completing the comparison on budget. They are judgments. Exactness always specifies a reference.

| Candidate | Novelty and nearest challenge | Scores | Adversarial verdict and proposed HF artifact if successful |
|---|---|---|---|
| D1 protected rotational ternary | N0 components, N1 if a deployable accuracy/bit frontier | 2/1/2 | W4 at 0,26,27, ternary elsewhere gives 2.3393 physical projection bits. Closing ln(84.55/17.94)≈1.55 nats in hours is implausible. Keep as `ahrazzle/Qwen25-1p5B-Protected-T2` research control. |
| D2 quantized-target EAGLE-3 | N0 speculation, N1 if matching W4 features causally helps | 4/5/4 | Strongest rival. With identical verifier semantics a different drafter changes cost only. No assumption of a feature mismatch. Train `ahrazzle/Qwen25-1p5B-W4-Eagle3` as the positive control. |
| D3 gated hybrid | N0 conversion, possible N1 systems result | 2/2/1 | Replace 21 layers, retain every fourth attention. Real long-context capacity benefit, weak 1K case, quality and training risk. Defer `ahrazzle/Qwen25-1p5B-Gated21`. A trained block router also needs a new quality and load-balance study. |
| RB shared high planes | N0 shared representation | 1/5/2 | Can share storage. Exact repair by reading only low planes fails. No standalone weights. Ship a counterexample and traffic test. |
| D4 late conditioning | N1 candidate under explicit rank, tile and target constraints | 4/5/4 | Prefer at B=1,4 for smaller incremental memory and one target head scan. Lose to D2 in the central B=8,32 scenario. Ship the paired weights, draft, kernels and same-GPU receipts specified below. |

[BitNet 2B4T](https://arxiv.org/abs/2504.12285) trains natively at scale. [ParetoQ](https://arxiv.org/abs/2502.02631), [QuIP#](https://arxiv.org/abs/2402.04396) and [AQLM](https://arxiv.org/abs/2401.06118) make a bit-count-only D1 claim untenable. At 1.5B, the FP16 tied table alone costs 466.75 MB. An ideal infinitely fast conversion from our W4 body to protected T2 removes only 292.45 MB per pass. [EAGLE-3](https://arxiv.org/abs/2503.01840) already learns from multiple levels with training-time rollout. [LayerSkip](https://arxiv.org/abs/2404.16710) trains early exits. [QSpec](https://arxiv.org/abs/2410.11305) exploits complementary quantization, [SpecQuant](https://arxiv.org/abs/2609.21704) routes across precision variants, and [BitNest](https://arxiv.org/abs/2610.02800) explicitly nests the low-precision draft and residual target. [BS-Spec](https://arxiv.org/abs/2610.22877) also addresses bit sharing. Their existence does not imply free residual verification. [RADLADS](https://arxiv.org/abs/2505.03005) and [LoLCATs](https://arxiv.org/abs/2410.10254) precede D3.

For D4, [Medusa](https://arxiv.org/abs/2401.10774), [Hydra](https://arxiv.org/abs/2402.05109), [rank-r joint probability prediction](https://arxiv.org/abs/2410.17765), [SlimSpec](https://arxiv.org/abs/2605.10453) and [Sequoia](https://arxiv.org/abs/2402.12374) foreclose broad novelty claims about heads, conditioning, factorization or hardware awareness. Our narrow hypothesis is that signed **logit** bases for *both exits*, projected together with the unmodified verifier and contracted after exact token choice, outperform both serial conditioning and an independently optimized small-vocabulary head. A competent implementation could arrive here by GEMM batching. An equivalent published schedule would downgrade this to N0. N2 would require a distinct result beyond this composition.

### Kill the residual-only bandwidth claim

For a V5 nibble c∈[0,14], write H=floor(c/4), L=c mod 4. For example use W₀=s(4H−5.5), Δ=s(L−1.5), W=W₀+Δ. Even giving the draft exact arithmetic, saved y₀=W₀x₀ gives

```
Wx = y₀ + Δx + W₀(x−x₀).
```

A one-dimensional witness with s=2,c=10,x₀=1,x=2 gives W₀=5, Δ=1, y₀+Δx=7, Wx=12. In a network the first differing residual stream, RMSNorm, attention scores/KV or SwiGLU makes x−x₀ generally dense. The first projection on an identical input is a real exception. Even exact token agreement does not imply equal internal inputs. Saving products on x₀ does not determine the operator on an independent direction. Algebraic repair also changes rounding. Group rotations, independently optimized ternary scales and Cholesky feedback do not equal dropping two bits. Reusing low-precision KV changes the target unless revalidated.

Separated planes can share scales and storage. Interleaved nibbles usually fetch the full cache lines anyway. The high payload alone is 327,548,928 bytes, far beyond this laptop's 4 MiB L2. The next autoregressive draft depends on the last layer. A CTA cannot retain the model across those steps. Reading the high operator on the correction is another high-plane pass unless the inputs or operator have exploitable structure. An exact, simultaneous same-input split is just one W4 matmul.

For k serial drafts let d be draft pass time / AR time, v the whole verification pass / AR time, and aᵢ conditional prefix survival. Speedup is (1+Σⱼ∏ᵢ≤ⱼ aᵢ)/(kd+v+other). Even with equal bandwidth, no catch-up and v=1, one all-W2 draft with the FP16 head at B=1,T=1024 costs 0.72052 AR streams. It needs >72.05% acceptance, peaks at 1.1624× with perfect acceptance, and tends toward 1/0.72052 at perfect long chains. Even projection-only d=17/33 gives <1.942× asymptotically. These are conditional stream bounds, not universal impossibility results for all hardware. **Kill residual-only verification.** A cheap independent proposal could still win. A B=1 target with no speculation is the denominator, never an already accelerated sparse surrogate.

### Byte ledger and scenario model

Use one saturated synchronized decode round with B independent live sequences, T=1024 old positions, one read of old GQA KV shared across verifier rows, FP16 caches, no prefix sharing. Count accepted outputs including the correction/bonus. Decimal bytes, FLOPs counting FMA twice. “Roof” means an optimistic one-stream bandwidth/compute bound **under this ledger and stated acceptance**, excluding caches across rounds, internal activation spills, scalar work and scheduling. Actual DRAM counts can differ. The separate wall estimate prices those omissions approximately. It is a falsifiable planning scenario, not a confidence interval.

* The cached Instruct safetensors header gives P=1,310,195,712 projection weights, V=151,936, h=1536, E=2hV=466,747,392 bytes, U=289,792 bytes of biases/norms, W=P×33/64=675,569,664 W4 bytes. W+E+U=1,142,606,848 bytes, **5.9213 bits per whole parameter**. The tied embedding needs one row gather, charged to activation allowance. K=28×2×2×128×2=28,672 KV bytes per sequence position. Base leading work A=2P+2hV+4×28×T×h=3,263,299,584 FLOP/row.
* D2 proxy has one FP16 layer, 3h→h fusion, 2h→2048 QKV, h→h O, three 8960-wide FFN matrices and a 32,768-row draft vocabulary. Count two serial passes, one three-row verify, conditional acceptance .60 each. RB uses one W2 proposal at .70 and two target rows. These generous simplifications omit draft catch-up, small norm/map arrays and minor triangular attention work. D2 measured controls must pay them. Probe reduced/quantized drafts too.
* D3 models 12 FP32 128² states per converted layer, shared K/V across six queries, 24 new scalar gate outputs per layer, state read plus write. At every token use learned α,β=sigmoid(linears), normalized keys, M'=αM, M←M'+β(v−M'k)kᵀ, o=Mq. Extra state traffic crosses saved KV reads near 1,536 old tokens, state capacity near 768, before launch overhead. At 32K B=8 full W4 plus KV is 8.064 GiB before workspace. This is D3's strongest case. Do not extrapolate beyond native 32K.
* D4 uses two verifier rows and eight basis rows per sequence in the head, one draft acceptance .55. Store eight FP16 score vectors, reread four, gather one bonus embedding. Exact token argmax uses block partials. No target logit dump in production. Conservative work includes two complete adapter evaluations. FP16 unembedding FLOPs per row numerically equal E. No reward for padding, rejections or warm-up. B=32 includes forced speculation to expose the loss.

For a fixed-byte term a, per-sequence bytes k, work f per sequence per round and mean progress g, bytes/output x=(a/B+k)/g and AI=(f/g)/x. The table gives **roof tok/s / modeled wall decode tok/s / gross target J per committed token**. Aggregate tok/s. Each J entry is modeled mean board W divided by unrounded wall rate. Different cards can draw materially different power, especially at low load. These are targets for NVML to test.

| Path | B | MB/output | FLOP/B | RTX 3080 Laptop | L40S | H200 SXM |
|---|---:|---:|---:|---:|---:|---:|
| FP | 1 | 3116.817 | 1.05 | 123.2 / 85.9 / 0.90757 | 277.2 / 194.6 / 1.33622 | 1540.0 / 671.8 / 0.72937 |
| FP | 4 | 801.246 | 4.07 | 479.3 / 333.8 / 0.23368 | 1078.3 / 756.4 / 0.34373 | 5990.7 / 2622.1 / 0.18688 |
| FP | 8 | 415.317 | 7.86 | 924.7 / 642.7 / 0.12136 | 2080.3 / 1458.1 / 0.17831 | 11557.4 / 5079.8 / 0.09646 |
| FP | 32 | 125.871 | 25.93 | 3051.2 / 2100.8 / 0.03713 | 6864.2 / 4792.3 / 0.05425 | 38134.3 / 17103.2 / 0.02865 |
| W4 | 1 | 1171.996 | 2.78 | 327.7 / 158.6 / 0.49185 | 737.2 / 349.7 / 0.74360 | 4095.6 / 1085.0 / 0.45163 |
| W4 | 4 | 315.041 | 10.36 | 1219.1 / 589.2 / 0.13239 | 2742.5 / 1304.3 / 0.19934 | 15236.1 / 4110.6 / 0.11920 |
| W4 | 8 | 172.215 | 18.95 | 2230.1 / 1076.2 / 0.07248 | 5017.0 / 2393.5 / 0.10863 | 27872.2 / 7680.1 / 0.06380 |
| W4 | 32 | 65.095 | 50.13 | 5900.0 / 2831.6 / 0.02755 | 13272.9 / 6404.8 / 0.04059 | 73738.1 / 22024.4 / 0.02225 |
| D1 | 1 | 879.541 | 3.71 | 436.7 / 172.5 / 0.45224 | 982.3 / 374.9 / 0.69350 | 5457.4 / 1104.6 / 0.44362 |
| D1 | 4 | 241.927 | 13.49 | 1587.5 / 627.2 / 0.12437 | 3571.3 / 1372.0 / 0.18950 | 19840.7 / 4136.3 / 0.11846 |
| D1 | 8 | 135.658 | 24.06 | 2831.1 / 1118.7 / 0.06973 | 6369.0 / 2464.4 / 0.10550 | 35383.1 / 7624.2 / 0.06427 |
| D1 | 32 | 55.956 | 58.32 | 6863.6 / 2713.6 / 0.02874 | 15440.7 / 6117.6 / 0.04250 | 85781.6 / 20741.0 / 0.02362 |
| D2 | 1 | 818.137 | 6.38 | 469.4 / 210.6 / 0.37044 | 1056.1 / 465.6 / 0.55839 | 5867.0 / 1461.1 / 0.33536 |
| D2 | 4 | 216.607 | 24.10 | 1773.1 / 787.0 / 0.09911 | 3988.8 / 1746.5 / 0.14887 | 22160.0 / 5556.5 / 0.08819 |
| D2 | 8 | 116.352 | 44.87 | 3300.9 / 1447.4 / 0.05389 | 7425.8 / 3225.2 / 0.08061 | 41254.2 / 10427.9 / 0.04699 |
| D2 | 32 | 41.160 | 126.83 | 9330.8 / 3444.1 / 0.02265 | 20991.0 / 7823.7 / 0.03323 | 116616.9 / 27409.9 / 0.01788 |
| D3 | 1 | 1184.532 | 2.67 | 324.2 / 146.7 / 0.53154 | 729.4 / 321.5 / 0.80867 | 4052.2 / 974.6 / 0.50275 |
| D3 | 4 | 326.416 | 9.70 | 1176.6 / 533.3 / 0.14627 | 2646.9 / 1175.2 / 0.22124 | 14705.2 / 3639.6 / 0.13463 |
| D3 | 8 | 183.397 | 17.26 | 2094.1 / 950.6 / 0.08206 | 4711.1 / 2108.0 / 0.12334 | 26172.8 / 6687.2 / 0.07327 |
| D3 | 32 | 76.132 | 41.58 | 5044.6 / 2301.2 / 0.03390 | 11348.7 / 5209.2 / 0.04991 | 63048.2 / 17975.6 / 0.02726 |
| RB | 1 | 1186.159 | 4.85 | 323.8 / 144.0 / 0.54156 | 728.4 / 316.3 / 0.82195 | 4046.7 / 967.3 / 0.50655 |
| RB | 4 | 322.484 | 17.86 | 1190.9 / 527.3 / 0.14793 | 2679.2 / 1164.0 / 0.22336 | 14884.5 / 3629.3 / 0.13501 |
| RB | 8 | 178.538 | 32.26 | 2151.1 / 947.5 / 0.08232 | 4839.3 / 2103.7 / 0.12359 | 26885.1 / 6704.0 / 0.07309 |
| RB | 32 | 70.578 | 81.59 | 5441.6 / 2154.8 / 0.03620 | 12241.7 / 4890.7 / 0.05316 | 68009.5 / 17069.3 / 0.02871 |
| D4 | 1 | 765.608 | 8.67 | 501.6 / 232.1 / 0.33601 | 1128.5 / 510.7 / 0.50912 | 6269.5 / 1571.5 / 0.31180 |
| D4 | 4 | 207.402 | 31.99 | 1851.8 / 851.2 / 0.09163 | 4165.8 / 1881.9 / 0.13816 | 23143.4 / 5900.3 / 0.08305 |
| D4 | 8 | 114.368 | 58.01 | 3358.1 / 1387.4 / 0.05622 | 7554.6 / 3098.6 / 0.08391 | 41969.8 / 10108.7 / 0.04847 |
| D4 | 32 | 44.592 | 148.79 | 8612.7 / 2782.4 / 0.02803 | 19375.6 / 6926.5 / 0.03754 | 107642.3 / 24648.7 / 0.01988 |

The S52 local report `track-s52-aletheion-silicon-kernel-foundry/ALETHEION_SILICON_FOUNDRY_REPORT.md` gives 384.06 GB/s peak and 356.68 GB/s triad. Use this GA104M, not desktop 3080 specs. Use [L40S](https://www.nvidia.com/en-us/data-center/l40s/) 864 GB/s and [H200 SXM](https://www.nvidia.com/en-us/data-center/h200/) 4,800 GB/s. TF ceilings below are rounded dense scenarios excluding 2:4 sparsity, with 60 TF/s a nominal laptop clock assumption. The peak bandwidth branch binds throughout. Each device tuple below uses a single effective mixed rate for a deliberately simple sensitivity test. 201 GB/s allows faster head reads on top of V5's 179.90 body rate. Cloud efficiencies, graph floors, extra-M-tile read fraction .35, 3 MB proxy per backbone row for intermediate traffic, path factors c,j and watts are assumptions. Refuse to fit them using the final test. Measure each term on validation, including page indirections, split reductions, tensor-core padding, register spills and actual L2 hits. A warm W4 head quantized to four bits would remove much of the opportunity and also change the reference.

The following standard-library Python reproduces the table. For the full-request estimate at other operating points replace T, prompt length, output cap and rates consistently. Track actual board energy with and without prefill. The variable `spill` prices extra weight reads across M tiles assuming partial L2 reuse. It does not measure register spilling.

```python
h,V,P,L,T = 1536,151936,1310195712,28,1024
E = 2*h*V
U = 2*(87552+57344)
W = P*33//64
Q = W-25*(P//L)//4
K = 4*2*128*L
A = 2*P+E+4*L*T*h
G = 21*24*h
S = 21*12*128**2*4
D = 3*h*h + 2*h*2048 + h*h + 3*h*8960 + h*32768
R = 3*h*512 + 512*4*h + 3*h
def count(i,b):
    # time-model multipliers on streamed bytes and fixed delay
    a,k,f,m,g,c,j = W+E+U,K*(T+1),A,1,1,1,1
    if i=='FP': a,c=2*P+E+U,.72
    if i=='D1': a,c,j=Q+E+U,1.20,1.15
    if i=='D2':
        a+=4*D
        k=K*(T+3)+2*(K//L)*(T+3)
        f,m,g=3*A+2*(2*D+4*h*T),3,1+.60+.60**2
        c,j=1.08,1.40
    if i=='D3':
        a+=2*G
        k=k//4+2*S
        f=A-4*21*T*h+2*G+8*21*12*128**2
        c,j=1.06,1.20
    if i=='RB':
        a+=P*17//64+E+U
        k=K*(2*T+3)
        f,m,g=3*A,3,1.70
        c,j=1.08,2
    if i=='D4':
        a+=2*R
        k=K*(T+2)+12*V*2+2*h
        f,m,g=2*A+8*E+4*R+8*V,2,1.55
        c,j=1.04,1.10
    return a,k,f,m,g,c,j
# peak GB/s, dense TF/s scenario, useful GB/s, useful TF/s,
# graph floor ms, gross W, prefill tok/s
chips=[(384.06,60,201,19,.46,78,5200),
       (864,362,470,75,.36,260,19500),
       (4800,989,1890,215,.30,490,55000)]
def predict(i,b,chip):
    peak,tc,bw,eff,delay,w,pf=chip
    a,k,f,m,g,c,j=count(i,b)
    x=(a/b+k)/g
    roof=min(peak*1e9/x,tc*1e12*g/f)
    spill = .35*(max(0,(m*b-1)//64)*W+((10*b-1)//64)*E) if i=="D4" else 0
    if i in ("D2","RB") and b==32: spill=.35*(W+E)
    ms=delay*j+max(c*(a+spill+b*(k+m*3000000))/(bw*1e6),b*f/(eff*1e9))
    rate=1000*b*g/ms
    return x,f/g/x,roof,rate,w/rate
for i in ['FP','W4','D1','D2','D3','RB','D4']:
    for b in (1,4,8,32):
        x,ai,*_=predict(i,b,chips[0])
        row=[i,str(b),f'{x/1e6:.3f}',f'{ai:.2f}']
        for chip in chips:
            _,_,r,v,e=predict(i,b,chip)
            row.append(f'{r:.1f} / {v:.1f} / {e:.5f}')
        print('| '+' | '.join(row)+' |')
```

The B=1 D4 model saves 34.67% of counted bytes vs W4. The three B=1 wall targets imply 2.976 / 1.964 / 3.207 tok/J and about 31.7 / 31.5 / 31.0% lower J/token at equal power. For any measured round-time ratio ρ to W4 and power ratio π, require acceptance >ρ−1 for speed and >πρ−1 for energy. To beat another speculator with progress g' and time t', require a > g' t₄/t'−1. At H200 B=1 this gives .070 vs AR and .441 vs D2, rising to .724 vs D2 at B=32. At a=.35, H200 B=1 becomes 1,368.8 tok/s, already behind D2. An extra full head read adds at least 97.24 μs at H200 peak if serialized. A faster baseline or stronger trained EAGLE can reverse the ranking. Large-batch work should dispatch by *measured* goodput and J/token on disjoint validation, including AR, then freeze. Always report forced D4 too.

**Resident payload in GiB** includes weights, live KV capacity for the round, recurrent state where relevant and D4 score scratch. D2 includes a shared input embedding and separate draft weights. RB has distinct draft/target caches. Excludes graph pools, logits for diagnostics, partials, maps, RoPE, allocator slack and driver. Record peak and incremental NVML used plus framework allocated/reserved deltas separately. No packing duplication in steady state.

| Path | Static bytes | Per sequence bytes | B1 | B4 | B8 | B32 |
|---|---:|---:|---:|---:|---:|---:|
| FP | 3087428608 | 29388800 | 2.9028 | 2.9849 | 3.0944 | 3.7512 |
| W4 | 1142606848 | 29388800 | 1.0915 | 1.1736 | 1.2831 | 1.9400 |
| D1 | 850152448 | 29388800 | .8191 | .9012 | 1.0107 | 1.6676 |
| D2 | 1357302784 | 30497792 | 1.2925 | 1.3777 | 1.4913 | 2.1730 |
| D3 | 1144155136 | 23862272 | 1.0878 | 1.1545 | 1.2434 | 1.7767 |
| RB | 1142606848 | 58834944 | 1.1189 | 1.2833 | 1.5025 | 2.8176 |
| D4 | 1153626112 | 31848448 | 1.1041 | 1.1930 | 1.3117 | 2.0236 |

**Prefill changes the ranking.** For a 960-token prompt, 128 outputs including the first from prefill, use effective prefill rates p=5,200 / 19,500 / 55,000 prompt tok/s. Assume identical prefill with final-row gather, negligible initial proposal overhead in this illustration, and continuous saturated decode near T=1024. For every path the illustrative full-request rate is 128B/(960B/p+127B/r), r its wall rate above. Price at the same W only for planning. At constant p the high-B TTFT grows linearly. Real prefill is batch-dependent. Include the first proposal, scheduling and tail drain in measurements.

| W4 → forced D4 | Laptop tok/s, J/tok | L40S tok/s, J/tok | H200 tok/s, J/tok |
|---|---|---|---|
| 1 | 129.9,.6005 → 174.9,.4459 | 310.3,.8378 → 429.6,.6051 | 951.6,.5149 → 1302.6,.3762 |
| 4 | 319.9,.2439 → 383.5,.2034 | 873.1,.2978 → 1096.7,.2371 | 2647.3,.1851 → 3283.8,.1492 |
| 8 | 423.0,.1844 → 463.5,.1683 | 1251.3,.2078 → 1418.8,.1833 | 3765.7,.1301 → 4264.1,.1149 |
| 32 | 557.8,.1398 → 555.9,.1403 | 1853.5,.1403 → 1894.4,.1372 | 5512.3,.0889 → 5662.0,.0865 |

## 2. Winning experiment and implementation contract

### Model and target lock

Use [Qwen/Qwen2.5-1.5B-Instruct](https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct) revision `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`. Cached model blob ID `dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee`, tokenizer.json blob ID `443909a61d429dff23010e5bddd28ff530edda00`. Rehash before use. Same geometry as V5, instruct prompts for task evaluation, tied table accounts for 40.85% of W4 static bytes, and real FP16 comparisons fit individually on the 8 GiB device at short lengths. A 7B FP16 reference would not. A 3B/4B transfer is future work. Do not claim representativeness for smaller vocabularies or large servers.

Use identical tokenizer, official template, RoPE θ=10⁶, RMS ε=10⁻⁶, 12 query heads, two KV heads of width 128, 28 layers. Freeze all projections as **dense** symmetric W4, FP16 biases/norm weights/embedding/head, FP32 reductions and FP16 KV. Per layer calibrate on 32 independent 1024-token WikiText-2 train chunks in file order (join raw lines with LF, no specials, skip incomplete tail), dense causal activations. For each output n and group g of 128 inputs choose first minimizing scale from clip multipliers 1−.025j, j=0..8 times max(max|w|,1e−7)/7, rounded to FP16 and floored at 2⁻²⁴. Minimize Σᵢ mean(xᵢ²)(wᵢ−s clamp(roundEven(wᵢ/s),−7,7))². Use V5 FP16 dequant rounding. Hash each pack. Independent scale and code round-trip for all 196 matrices. Do this once before fitting the draft and EAGLE controls.

For the primary greedy contract override sampling and repetition penalties, use lowest-ID tie break, EOS {151645,151643}, fixed maximum length, same valid-ID mask in all arms. Padded vocabulary rows cannot win. Specify tokenizer-derived emitted ID set in the manifest. The reference is the single-row AR graph with the same W4, causal visibility, KV rounding, reduction tree and token policy. Matching this target says nothing about KL to FP16, a different batch kernel or Marlin.

### Move the dependency, with no guessed branch

For a valid row i let uᵢ concatenate parameter-free RMS-normalized residuals after blocks 6, 16, 27 (zero-based). hᵢ is the true final normalized target vector. Let E₀∈ℝ^(V×h) denote the unchanged tied matrix. All adapter matrices are bias-free.

```
zᵢ = SiLU(Auᵢ),                     A ∈ ℝ^(512×4608)
[bᵢ₀…bᵢ₃] = reshape(Czᵢ,4,h),       C ∈ ℝ^(6144×512)
bᵢ₀ ← bᵢ₀ + hᵢ
c(y) = [1, tanh(F RMS(E₀[y]))],      F ∈ ℝ^(3×1536)
ℓᵢ = E₀ hᵢ                         true next-token logits
Zᵢᵣ = E₀ bᵢᵣ                       four score vectors
qᵢ(v | y) ∝ exp(Σᵣ cᵣ(y) Zᵢᵣ[v])    only the proposed token depends on q
```

R=5,509,632 trainable parameters, 11,019,264 FP16 bytes. Initialize A,C,F with independent Xavier uniform draws, scale C by .1, F by .5. For a given context the conditional score matrix over y and v has rank ≤4 before softmax. A token-dependent full transformer will often fit better. The saving follows from E₀Σ cᵣbᵣ=Σ cᵣE₀bᵣ. Training can contract first and score once. Deployment projects first to avoid a second E₀ stream. No nonlinear norm may be moved through this identity. FP16 score storage changes the proposal slightly. Evaluate both paths and train with deployment rounding on the final tranche. This identity never substitutes a draft score for a target score.

After prefill let x be the already emitted, uncached next token and d the draft *after x*, computed from the last prompt row conditioned on x. Each round performs the following.

```
Verify [x,d] with old prefix KV, using a lower triangular two-row mask.
y0 = argmax ℓ0                      # true successor of x
if y0 != d:
    commit KV(x), discard KV(d), emit y0
    i = 0, y = y0
else:
    commit KV(x,d), emit d
    if still live: emit y1 = argmax ℓ1
    i = 1, y = y1 if still live
if still live:
    x = y                           # new uncached token
    d = argmax_v sum_r c_r(y) Z_ir[v]
```

Check stop and remaining slots on **every** emission, including prefill. On the last single slot run AR or truncate correctly. Rejection writes no length increment for d. Keep explicit per-sequence accepted length, absolute RoPE position, scratch pages and a committed page table. No rejected KV can be read on reuse. On acceptance row 1 has exactly the causal inputs of the second AR step. On rejection row 0 is independent of d. Induction gives greedy identity provided the target kernel is invariant to row batching. Compare full output IDs and selected layer KV/logit bytes across shapes, force every mismatch branch, mask invalid lanes before reductions, test ties and page boundaries. If arithmetic differs, withhold exactness. Never use a measured KL rounded to zero as a proof.

Optional sampling uses deterministic d, sample y0 from the processed target with an RNG keyed by request and output index, take row 1 only if d=y0, draw y1 with the next index and correct history. This couples directly to AR sampling by the same induction. No approximate accept threshold, no RNG advances on discarded rows. Materializing target scores and sampling is a separate timed mode. If a stochastic proposal is introduced use [the standard acceptance and residual algorithm](https://arxiv.org/abs/2211.17192) with the actual filtered distributions. The performance contract here is greedy.

### Kernel map

1. Store K-major uint32 words w[k,n//8]=Σⱼ (q[k,n+j]+7)<<(4j) for n divisible by eight, little endian, scale[g,n] FP16. Only 0…14 valid. Reuse V5 mantissa conversion (0x6400 OR nibble as half minus 1031). Fuse QKV to 2048 outputs and gate/up to 17920. Keep O and down separate. SwiGLU rounds SiLU then multiply as in V5, with no threshold. For a B=1 striped control, word lane i=0..15 in each output tile stores columns 128t+i+16j. Repack offline per benchmark. Do not allocate two permanent copies.
2. W4 verifier uses M=2B physical rows. Candidate CUDA/ Triton tile BM=16 for M≤16 else 64, BN=64, BK=128, four warps. Each warp owns 16 columns for the small tile, a 32×32 quadrant for the large. Split K into four contiguous group-aligned ranges for N≤2048, one otherwise, same order for matching AR. Reduce partial FP32 sums in fixed order, then cast once. Budget double-buffered FP16 X and packed W, scales, and one dequantized half tile. Explicit shared bytes = 2(2 BM×128+128×64/2+2×64)+2×128×64 = 33,024 or 57,600 bytes. Tile scale is per output and K group. In a register-unpack variant remove 16,384 bytes. Allocate opt-in shared memory if needed. Validate actual ptxas output, bank conflicts and occupancy. FP32 split buffer upper bound 4×64×2048×4=2,097,152 bytes, reused layerwise. Compare actual V5, this variant and Marlin independently. Do not silently give AR the slower reference graph to win.
3. Attention fuses bias/RoPE and KV appends where profitable. One group of six queries per KV head, both rows share prefix tiles, fixed 64-token traversal, FP32 online softmax with the same traversal and tail masking as AR. Maintain separately masked speculative tail. A four-warp CTA can stage one FP16 K,V tile in 32,768 bytes, keep query/output accumulators in registers, parallelize long prefixes with identical split boundaries across AR and verify. Test for hidden rereads by attention kernels that map rows to separate CTAs.
4. Head stacks rows by sequence and exit into [10B,1536]. Tile M=16/64, N=128 vocab entries, K=64, four warps, two stages. One CTA per (M tile,vocab tile), 1,187 vocabulary tiles. FP16 tensor inputs and FP32 accumulator, shared input bytes 2×2×64(BM+128)=36,864 or 49,152 plus up to 1,024 bytes for argmax partials. Warp assigns 32 columns, keeps rows in fragments. Use fixed MMA K order across shape variants. No giant fusion across 28 layers. Emit per-tile FP32 max and int32 ID for true rows, FP16 Z for the rest. A second reduction selects exit and y. Gather one E₀[y], compute c, read just selected Z and contract in FP32, then deterministic max reduction. For B=1 this writes 2,430,976 score bytes and reads 1,215,488. B=4 fits one M tile. B=8,32 need two and five, so a single physical DRAM scan is no longer assured. Try inserting sequence-contiguous CTAs adjacent in launch order for L2 reuse. Count actual read amplification.
5. Capture fixed-shape GPU graphs and device-side cursor updates, one graph per B and mode. Use 16-token paged KV, scratch for both tentative rows with rollback. Pad completed lanes and count drain time, also test continuous replacement. Freeze validation choices before testing. Check kernel time in CUDA events, synchronized host wall, CUPTI/Nsight DRAM read/write bytes and L2 sectors, registers, occupancy and local-memory traffic in separate untimed profiles when accessible. If counters are locked, disclose that the byte claim is analytical. Never substitute nominal bytes/time as DRAM evidence.

### Learning objective and controls

At position t in a causal stream use the actual next token y=x[t+1]. From the frozen W4 target after consuming y obtain teacher logits ℓ[t+1] for x[t+2]. The draft sees u[t], h[t] and y only. Distill p=softmax(ℓ[t+1]/τ), q from conditional scores at τ=1. Use loss .65 KL(p∥q)+.30 CE(argmax p,q)+.05 CE(x[t+2],q). Mask padding, cross-document labels and final two positions. Compute full-vocabulary terms in chunks of 128 rows in FP32 with a streaming log-sum-exp and recompute blocks in backward. Cache neither full logits nor all hidden states on disk. W4 hidden taps and teacher logits are computed locally on GPU. API text gives contexts, never privileged teacher states. Teacher-forced text creates a prefix shift. Include W4 greedy continuations, evaluate genuine rollouts, and report acceptance per domain and after each exit. Use no gold next-next token in the forward draft. Train matched unconditioned and FP16-feature controls. Report matched vs mismatched draft effects in a 2×2 feature-source × inference-target crossover. A null effect kills the feature-mismatch narrative independently of throughput.

## 3. Exact $129.19 allocation and stopping rules

This is a ceiling allocation, not a promise that variable usage bills will land on a cent. No jobs or synthesis are authorized by this document. `cartography/COMPUTE_CREDITS.md` also reserves Nebius for overflow and Modal for novel work. Reconcile the proposed experimental allocation with that ledger before execution. The supplied $7.19 supersedes the older HF snapshot for planning. Verify available balances, model IDs, billing units, spending limits, data terms and rate cards at launch. A changed price triggers a new integer ledger before dispatch.

| Wallet | Allocation | Metered envelope including host resources | Remaining inside line |
|---|---:|---|---:|
| Nebius corpus after pass | $87.00 | 13M input + 22M output | $0 at planned tariff |
| Modal S1 | $2.00 | 1,200 s × .00144772 = $1.737264 | $.262736 |
| Modal S2 | $30.00 | 19,000 s × .00150944 = $28.679360 | $1.320640 |
| Modal S3 | $3.00 | 1,800 s × .00150944 = $2.716992 | $.283008 |
| HF Jobs L40S | $7.19 | 238 min × $.03 = $7.14 | $.05 |
| **Total** | **$129.19** | **$127.273616 before incidentals** | **$1.916384** |

[Modal Functions pricing](https://modal.com/pricing) used here is H200 SXM $.001386/s, CPU $.0000131/physical core-s, RAM $.00000222/GiB-s, egress $.04/GiB, paid volume $.09/GiB-month. Use one ordinary non-premium Function container at a time, capped CPU and memory (2 cores/16 GiB for S1, 4/32 thereafter), no retries, concurrency one, no warm pool, no extra replicas or background GPU. Count startup, downloads, compilation, failed time, artifacts and teardown. Use prebuilt pinned images. Start an external stopwatch at submit and an independent in-worker deadline. Hard task timeout below each billable envelope, never add retries on timeout. Cap egress at 1/6/1 GiB by stage, use local ephemeral scratch and a bounded 12 GiB checkpoint volume for ≤24 hours including cleanup (≤$.04 at 30 days). Count costs even if included usage would cover them. Reserve the rest for billed lifecycle, build, logging and rounding. Never launch if any unavoidable maximum exceeds a line. Stop if a hard resource cap cannot be enforced, if another job draws this allocation, or if telemetry goes missing. Provider bills can lag. A polling process is not a hard dollar limit.

The maximum planned usage above plus 8 GiB egress and $.04 volume is $127.633616. Keep the remaining $1.556384 distributed inside the original caps. Unused money stays unspent.

### S0 and S1 · one pass/fail decision for the entire slate

At $0 implement and hash the proposed runner and independent verifier locally. The CLI below is a **specification for a future script**. Verify the V5 fixtures and serialized weights, index sets and GPU capability. Precompute the cheap algebra and branch tests below. Use an exclusive laptop slot, V5 4,096 MiB interlock, pause at 78°C and resume ≤75°C, abort on hardware/thermal slowdown or power brake. Run one resident format at a time. Report memory-infeasible cells, never silently shrink B. No heavy CPU work during a laptop run.

Reject RB's residual-only path at $0 on the scalar witness and test all 15 codes against full reconstruction, including different inputs. Screen D1 at $0 on V5's unaltered 1,024-target fixture against full W4 and dense FP16. Require protected PPL ≤1.25× W4 and static bytes ≤.80× W4 for this short-budget launch. It fails quality by a wide margin. D3 must save ≥20% total per-sequence traffic at T=1024 vs the identical full-attention block count including state reads and writes. The traffic actually rises by 10,988,544 B. The $0 D3 null is full GQA. Both failures reject funding for these operating points, not their potential after long training or at 32K. D2 and D4 share the following paid probe. No separate probes consuming another $2 each.

```bash
modal run astra_s1.py --gpu H200 --seed 325241 --dtype fp16 \
  --revision 989aa7980e4cf806f80c7fef2b1adb7bc71aa306 --w4-group 128 \
  --calib-wt-train 32 --calib-length 1024 --taps 6,16,27 --rank 4 \
  --train-rows 262144 --steps 256 --micro-batch 4 --seq 256 \
  --gate-prompts 128 --new 128 --prompt-length 960 --batches 1,4 \
  --nulls ar,serial,unconditional,shuffle,ngram,eagle3 --tie lowest \
  --window-seconds 6 --blocks 8 --bootstrap 10000 --timeout 1120
```

Use a Function timeout of 1,120 s, worker stop at 1,080 s, external cancel by 1,140 s even if still initializing, lifecycle envelope 1,200 s (20 min). At quoted rates plus 1 GiB egress and $.04 volume even that envelope is $1.817264. Do not authorize an automatic retry. The following cumulative wall deadlines include GPU warm-up.

* 0–150 s. Load pre-staged hashes, run packed vs reference sentinels, verify cache rollback and telemetry. Run prefill and 8,192 randomized two-exit fixtures including chains, prefix poisoning, near ties, EOS, final-slot and cross-page cases. Check deterministic AR independence of row and leading dimension. Reject any drift. Probe head at M=10/40, repeatedly cold with cache eviction outside timing. Compare joint head, matched separate target+bases, and true serial target then one conditioned head scan. Optional profiler in separate replay.
* 150–450 s. Fit D4, a matched unconditional arm (same arithmetic and capacity, replace bonus embedding by a fixed nonzero training mean), and the one-block EAGLE-3 proxy for 256 updates each. Same train stream, split, seed, target, optimizer as S2 with warm-up 16, length 256. Last 25% of D4 updates use deployed score rounding. Use the first 512 nonoverlapping 256-token WT train chunks after calibration and 512 synthetic training prompts each yielding 256 tokens of W4 continuation with EOS masked only for this training fixture. Interleave 1:1. Mask cross-document boundaries. Use no paid corpus here. A pilot EAGLE loss cannot establish final superiority.
* 450–610 s. Collect paired ID and acceptance traces, profile controls, fit no more parameters. Generate gate prompts by four equal template strata, IDs 0…31 per stratum. Training IDs 10,000…10,127. For ID i define n=101+37i. Use literal requests “Write Python with tests to count divisors of n”, “Show the steps for n times (n+17)”, “Write a travel vignette in n words” (use 100+n mod 100 for length), “Return JSON with keys city, count, ids for n items from the passage”. Substitute computed numerals. For context use successive 1,536-token spans of WT validation for gate and WT train after training chunks for fit, wrap only within split, stride 257 by global index 4i+stratum. Prepend as passage, trim passage tokens from left to exactly 960 including template, preserve the query. Pin Salesforce/wikitext `b08601e04326c79dfdd32d625aee71d232d685c3` config wikitext-2-raw-v1. No validation examples enter S2 training. This is a mechanism screen, not independent task evidence. Add a bonus-ID derangement among same-domain examples, preserving the multiset, and longest matching suffix up to 8 tokens with one-token copy as cheap control. Record forced accept/reject and natural greedy rollouts separately.
* 610–1,050 s. Eight paired randomized blocks × two batches × four arms × six synchronized seconds = 384 s, leaving 56 s for switching and warm-up. Arms are fastest validated W4 AR, D4, serial conditional and real EAGLE-3 pilot. Disable EOS identically for fixed-length timing only. Cycle the same prompt stream from prefilled caches per arm, account for rollback, length maintenance, draft, synchronization and host handoff. Measure distinct decode and full-request counters. Brief paired full requests are included in the prior trace phase. The serial control forms the same b and c, contracts in hidden space after y and makes one extra head scan. Its different rounding must be logged. Also use a split-GEMM identical-Z control in the trace phase to isolate fusion from proposal changes.
* 1,050–1,080 s. Flush hash-anchored manifests, compact traces and charges, release GPU. Any unfinished mandatory check means **no promotion**. Replay and resampling on CPU after release. All deadlines include startup in the respective clock. A slow JIT or unavailable monitor is a failed feasibility test. A watchdog timeout closes the whole stage, even if GPU time alone would have fit.

**Conjunctive pass rule.** Both B=1 and 4 need zero naturally emitted ID mismatches vs locked W4, zero forced-case failures, finite norms and no committed KV mismatch. Require ≥8,192 total natural decisions, lower confidence bound (LCB) on accepted/attempted ≥.45 in each batch, no stratum point estimate <.25, and LCB on paired acceptance gain ≥.03 absolute over both unconditional and shuffled bonus, ≥.05 over n-gram. Exclude bonus and forced outcomes from acceptance. Require joint head+conditioner median time ≤.80× serial head pipeline, D4 total round time ≤1.18× AR step, LCB on synchronized **decode** tok/s ratio ≥1.20 vs fastest AR and ≥1.05 vs serial, upper bound (UCB) gross J/token ratio ≤.90 vs AR, and point full-request rate ≥1.05× AR. No more than 64 MiB extra peak vs matched AR at each batch, measured with unrelated pilot models unloaded or identical common allocations subtracted. Require D4 decode point speed ≥1.02× the pilot EAGLE-3 with no worse J/token. If counters accessible also require cold joint head DRAM reads ≤1.25E at B=1 and 4, excluding the later Z contraction. Without counters a wall/energy pass authorizes training only, withhold physical read validation.

D2 is an active rival. Mark it independently viable if exact, LCB decode ≥1.15× AR and UCB J/token ≤.95× AR for both batches. A D2 win blocks a D4 victory statement. No automatic S2 pivot if D4 fails. These criteria intentionally make a zero-spend-after-pilot outcome likely. A faster pilot cannot be selected retrospectively as a new primary experiment.

Use a randomized balanced Latin square for timed arm order with PCG64 seed 325241 and 10,000 paired resamples with seed 325242, by prompt within domain for acceptance and by whole timed block for performance. Ratios of sums, count ties against promotion, use 5th/95th percentiles as one-sided bounds. Also require ≥7/8 speed wins in each AR comparison. Treat the pilot as a conjunction screen with few independent blocks, not a significance discovery. Pre-register primary final contrasts, apply Holm to paired block randomization tests across B=1,4 × speed and energy × devices × primary rivals, report effect sizes and intervals including failures.

**R4 receipts.** Before launch hash model, tokenizer, quantized artifacts, prompt IDs, split membership, kernels, compiler flags, image digest, source and preregistration separately. Store device UUID, clocks, throttling, exact schedules, randomization, per-request IDs/lengths, attempted/accepted mask, cursor transitions, logits/KV sentinel hashes, per-block monotonic timestamps, synchronized wall and event time, raw NVML trace, power method, peak memory, and provider usage. Ground raw receipt hashes outside the file being checked. Deterministic independent CPU verifier recomputes the ledger and every decision using explicit exceptions, zero Python asserts. Run `python -I -B`, `python -I -O -B`, `python -I -B -W error` offline. Require identical verdict and ≥24/24 planted faults caught per mode, including rehashed semantic mutations. Mutate a code, scale, word order, model ID, split leak, prompt duplication, ignored EOS, accepted mismatch, bonus count, rollback cursor, position, page reuse, tie, nonfinite logit, clock reversal, NVML units, missing energy, dropped slow block, batch divisor, work count, VRAM, overrun, bootstrap seed and verdict. Publish CPU replay time separately, aim <15 s on sufficient statistics. Replay does not regenerate omitted model trajectories.

<details>
<summary>Small independent CPU controls for the pack, score identity and cursor invariant</summary>

Run in a separate Python process. These passing integer examples cover 15 codes, both word layouts, 256 linearity fixtures and 1,088 capped greedy streams. They exercise the equations only. The device still owes every S1 parity, EOS and R4 check.

```python
import random, struct
rng = random.Random(325241)
def require(ok):
    if not ok:
        raise ValueError("fixture failed")
for code in range(15):
    hi, lo = divmod(code,4)
    require(8*hi-11+2*lo-3 == 2*(code-7))
    require(struct.unpack('<e',struct.pack('<H',0x6400|code))[0]-1031 == code-7)
for _ in range(128):
    row = [rng.randrange(15) for _ in range(128)]
    for stride in (1,16):
        for i in range(16):
            ids = [i*(8 if stride==1 else 1)+stride*j for j in range(8)]
            word = sum(row[n]<<(4*j) for j,n in enumerate(ids))
            require(all(((word>>(4*j))&15)==row[n] for j,n in enumerate(ids)))
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def vector(n):
    return [rng.randint(-7,7) for _ in range(n)]
for _ in range(256):
    b,c,e = [vector(16) for r in range(4)], vector(4), vector(16)
    require(dot(e,[dot(c,k) for k in zip(*b)]) == dot(c,[dot(e,k) for k in b]))
def target(prefix):
    return (3+sum((i+7)*v for i,v in enumerate(prefix)))%17
for n in range(1,65):
    for seed in range(17):
        gold, cache = [seed], [seed]
        while len(gold)<n+1:
            gold.append(target(gold))
        out = [target(cache)]
        while len(out)<n:
            x = out[-1]
            d = (target(cache+[x])+rng.randrange(2))%17
            y0,y1 = target(cache+[x]),target(cache+[x,d])
            cache.append(x)
            out.append(y0)
            if d==y0 and len(out)<n:
                cache.append(d)
                out.append(y1)
            require(cache == [seed]+out[:-1])
        require(out == gold[1:])
print("scalar controls passed")
```
</details>

### Nebius Token Factory · $87.00 only after promotion

Use one public teacher [Qwen/Qwen3.5-397B-A17B](https://nebius.com/services/token-factory/models/qwen-models-inference) at the published $.60/M input and $3.60/M output. Standard uncached pricing, no batch discount assumed. Pin the returned ID and route, verify the catalog and a metered first response against this quote. Include that response in the ledger. Do not assume exact requested output lengths, hidden states, logits, tokenization equivalence or free thinking tokens.

| Prompt family | Billed input | Billed output | Cost |
|---|---:|---:|---:|
| Python, edits, unit tests, structured code | 4,550,000 | 7,700,000 | $30.45 |
| Arithmetic and short verifiable derivations | 3,250,000 | 5,500,000 | $21.75 |
| Grounded QA, extraction, tool JSON | 2,600,000 | 4,400,000 | $17.40 |
| Prose, multilingual dialogue, summaries | 2,600,000 | 4,400,000 | $17.40 |
| Total | 13,000,000 | 22,000,000 | $7.80 + $79.20 |

Generate disjoint parameterized training tasks, temperature .7, top_p .95, max 1,024 billable output tokens/request including reasoning where applicable, request non-thinking mode only if supported. Ask for one final answer and optional executable tests. Store JSONL fields id, family, source/license, prompt, response, model, parameters, request ID, finish reason, paid usage, billed cost, hashes and validation results. Keep only final visible responses for fitting. Deduplicate normalized hashes and 13-grams against all evaluation items, split by source/template before filtering, validate execution offline in an isolated no-network sandbox. Retokenize with the student. Hold back 5% by source hash for development. Broker reserves worst-case input including template and output before dispatch, counts paid failures/retries, reconciles actual usage before releasing reservations, shrinks tail requests and stops below a quota if exact fill is impossible. Tighten concurrency to one near the cap. No useless padding to hit $87. Require enough valid material for the text tranche below or stop and declare the shortfall. No cross-wallet transfers.

### S2 · $30.00 H200 flagship

A single H200 SXM. Ceiling 19,000 billable seconds. Function timeout 18,600 s, worker exit by 18,300 s, cancel externally by 18,750 s, reserve lifecycle remainder. Cold start and validation 900 s, W4 rollout construction 1,800 s, D4 training 5,400 s, EAGLE-3 control 6,300 s, ablations 2,400 s, final checks and exports 1,500 s. No overlapping workers. Check remaining seconds and accrued ancillary costs before each 50-step group. At step 100 extrapolate the slower of recent and cumulative rate with 20% cushion. If projected completion exceeds its slice, checkpoint and stop. A partial run cannot pass as an equal-token comparison.

* For each main arm use **2,048 optimizer steps × 8 sequences × 1,024 positions = 16,777,216 positions**. Microbatch two, accumulate four. Use seven packed text sequences plus one W4 rollout sequence per step (14,680,064 and 2,097,152 positions). Rollouts concatenate independent greedily generated responses on disjoint synthetic train prompts with resets, no loss across boundaries. Collect on the real W4 at B=32, require ≥1,166 usable positions/s for that slice. Train on the same frozen streams in both arms. D4 needs ≥3,107 training positions/s and EAGLE ≥2,664 before safety margin. Check values on hardware. Optimizer AdamW β=(.9,.95), ε=1e−8, wd=.01, FP32 state, clipped global norm 1, BF16 adapter compute with FP32 loss, frozen FP16 deployment taps, seed 325241. LR 3e−4, 100-step linear warm-up then cosine to 3e−5. Last 256 D4 updates simulate FP16 Z storage with a straight-through cast. Test exported FP16 adapter anew.
* Train a real one-layer [EAGLE-3](https://docs.vllm.ai/projects/speculators/en/latest/user_guide/algorithms/eagle3/) using a pinned [SpecForge](https://github.com/sgl-project/SpecForge) implementation or its verified W4-tap adapter. Match feature layers, vocab mapping of most frequent 32,768 train IDs, GQA geometry and draft width to the ledger. Use native three-step training-time rollout with weights 1,.8,.64 normalized over valid positions, distill mapped W4 distributions, log covered mass and out-of-map rate. Tune linear depth 1,2,3 and an 8-node top-k tree on dev with actual topology masks, rollback and KV catch-up. Time the fastest conforming one. Quantize the draft separately as a dev ablation, include it if better. A hand-built proxy or unavailable runtime is a missing control. Do not label it a deployed win.
* For ablations run 512 steps each of matched W4 and FP16-source D4 on identical examples and schedule, swapping tap and label source together. Cross-evaluate against both targets, repeat with fixed labels if the gap matters. Keep S1 unconditional and train-length-matched 512-step unconditioned D4 if within the ablation slice. Predeclare incomplete ablations as such. No extra QAT of the reference. Save every 128 steps plus final, model/optimizer/RNG, token cursor, target SHA and metered totals. Keep last two resumable snapshots and best adapter by dev committed tok/s under parity. Rotate within the volume cap. Export only portable inference weights and receipts, remove scratch volume after verification.

### S3 · $3.00 Modal, $7.19 HF, local $0

**H200 replay.** Use a 1,700 s task timeout, 1,640 s worker stop, 1,740 s external cancel and 1,800 s billable ceiling. Budget 300 s startup, graph capture and warm-up, 960 s timed windows, 300 s parity and short quality sentinels, 80 s flush. Five mandatory arms × (12+12+4+4) paired blocks for B=1,4,8,32 × six seconds. Time complete requests in repeated windows and instrument prefill/decode separately. If initialization or draining the final request exceeds slack, mark cells missing.

**L40S independent check.** One [HF Jobs l40sx1](https://huggingface.co/docs/huggingface_hub/v1.25.0/guides/jobs) at $1.80/h, 238 min ceiling, job timeout 235 min with in-worker exit by minute 230. Allocate 15 min startup and correctness, 65 min paired timing including extra deployed engines and a separate decode-only pass, 120 min task quality, 20 min long-context checks and 10 min upload staging. Time all arms on the same card serially. On L40S and laptop use 12 paired blocks per primary B with ≥6 s per arm when the energy counter is available, otherwise ≥30 s for sampled energy with a reduced secondary grid if necessary. Keep the upload destination private until validated. Retain ledger and partial artifacts after failure.

**Local RTX.** Run the same fixtures and timing protocol without paid time. Stream one engine at a time. Preflight actual peak plus driver under the inherited 4 GiB interlock. The 3.7512 GiB FP16 B=32 payload leaves very little headroom. If needed use prompt chunking and a single reusable KV/workspace pool for all arms. Report infeasible FP16 or runtime allocations and no corresponding speedup. Do not loosen safety limits to complete a table.

**Matched arms and primary endpoints**

1. Optimized torch.compile FP16 with fused SDPA, static KV and graphs. Also time BF16 when supported. Same prompts and output constraints.
2. Deployed GPTQ-Marlin W4 A16 group 128, vLLM or SGLang. Try lossless V5-to-Marlin repack with offset recoding and bitwise decoded checks. Independently include a published AWQ/GPTQ checkpoint when compatible. Different weights or logits make this a quality/performance point only. Pin engine/version, flags, scheduler, memory pool, tensor parallelism one and model hash. Do not equate a slow custom W4 implementation with the deployment frontier.
3. Locked W4 AR with the fastest valid no-spec kernels including dense V5. Record the deterministic reference separately if slower. Compare against the fastest valid AR for speed.
4. Real EAGLE-3 trained above paired with the same W4 target, both in the common harness and a supported deployed engine where possible. Verify the tap indices, map, logits, target KV and exact greedy contract. If only another checkpoint works, report it separately. A missing matched EAGLE result blocks the headline.
5. Forced D4 and its preregistered dev dispatch policy. Profile conditional vs rank-one, extra head scan vs joint projection, randomized conditioning, naive draft, prompt lookup and equal-token controls on L40S. Keep arm 5 forced in the primary H200 grid. Record the policy separately. Include any available compatible native MTP baseline. No claims against BitNet or long-context hybrids without comparable real rows.

Use same GPU UUID per paired panel, clocks/power settings, compiler caches, input/output policy, graph warm-up, context lengths and scheduling constraints. Keep fast native kernels enabled. Test synchronized closed batches and separate continuous replacement. Primary workload has held-out 960-token requests and 128 fixed outputs, four balanced domains, EOS disabled for fixed-work timing only. Include 128→128 and 4096→128 stress rows plus natural EOS on L40S where feasible. Hash the disjoint inputs before timing. Reset all KV, count tokenization, queueing and detokenization in a separate client measurement. Primary wall starts at host submission of ready input IDs and ends after last emitted ID reaches host and device sync. Report cold-start separately. Report prefill prompt tok/s, p50/p95 TTFT, decode-only committed tokens excluding first divided by decode wall, aggregate outputs/full wall, per-user inter-token latency, p95, padded lanes, acceptance by position, live batch histogram, tails and OOMs. Record both synchronized fixed-length and actual completion lengths. Never divide by proposed tokens. For continuously batched windows include all work spanning the boundary by draining complete cohorts and logging elapsed time.

Use [NVML device queries](https://docs.nvidia.com/deploy/nvml-api/latest/api/group__nvmlDeviceQueries.html) on an exclusive GPU. Prefer cumulative energy mJ differences/1000, reject counter resets, guard with UUID, timestamp and load checks. Otherwise log timestamped gross board power in mW at ≥20 Hz, allow for repeated moving averages, integrate by trapezoid with bracketing samples over steady ≥30 s windows per arm, include idle baseline separately. Never sum duplicated readings as distinct energy quanta. S1 and short H200 blocks require a validated cumulative counter, otherwise fail S1 or mark H200 energy missing. Longer fallback windows are feasible on HF/local. Report gross J/committed token, reciprocal tok/J, average watts, source, integrated seconds, server vs card scope, idle-subtracted secondary and peak VRAM. Flag throttling and gaps >250 ms for sampled power, reject contaminated paired blocks symmetrically and preserve reasons. Do not replace dropped blocks outside budget. A missing primary block prevents a win.

**Quality and release.** FP16, W4, Marlin, EAGLE and D4 on identical task IDs, templates, stop rules and decoding lengths. Prefer full GSM8K test 1,319 (fixed 5-shot, max 256 generated, numeric exact match), HumanEval 164 (zero-shot, 512, pass@1, isolated tests), ARC-Challenge test 1,172 (zero-shot normalized choice log-likelihood), WikiText-2 raw test and 256 hashed C4 validation windows of 2,048 tokens (FP32 summed next-token NLL, no cross-document targets, unique denominators). Record code pass counts, truncations and Wilson intervals, paired differences by ID and document-bootstrap PPL ratios. Score AR likelihood directly with packed target kernels and verify identical D4/EAGLE target logits on the same prefixes. Never score proposal perplexity as final output. Use 8K and 32K retrieval needles on cloud, 32 seeds × four insertion depths per length, exact answer match and measured KV slope. Keep 32K total including output within 32,768. No 128K claim. Run extra task evaluation locally if the HF timebox is short. Publish coverage denominators and suppress any incomplete benchmark headline.

Promotion to flagship requires zero D4↔locked-W4 output differences on all greedy fixtures and tasks, no KV faults, W4/FP16 PPL ≤1.25 on each corpus and no >3 pp absolute task regression by point estimate. Report uncertainty, particularly where 164 examples cannot establish noninferiority. At both B=1 and 4 on at least the laptop and one cloud card require ≥1.10× full-request committed tok/s and ≤.90× gross J/token vs the best quality-matched AR, ≥1.05× throughput and ≤.98× J/token vs matched deployed EAGLE-3, with corrected one-sided evidence for improvements over parity. Preselect rivals on dev. No Pareto claim if another point dominates or uncertainty spans parity. No batch-universal headline unless also won at 8 and 32. These bars are deliberately above some central projections. For example the H200 B=4 modeled advantage over D2 narrows under prefill. The correct outcome may be a small-batch research release.

Release targets are `ahrazzle/Qwen2.5-1.5B-Instruct-ASTRA-W4` with safetensors, exact quantizer metadata, calibration recipe and target digest, `ahrazzle/ASTRA-Qwen2.5-1.5B-LateHead-R4` with the 11 MB adapter and an explicit dependency on that digest, and `ahrazzle/ASTRA-Kernels` with CUDA/Triton source, PyTorch fallback, pack converters, deterministic replay, one-command benchmark, raw anonymized traces, wheel build, hardware matrix and failure report. Include the EAGLE checkpoint/control recipe. Provide base attribution, license and redistribution review, no teacher dumps by default. Expose greedy generation and automatic opt-out at losing shapes. The reason to download is an independently swappable small adapter and a fair one-card comparison. If killed, publish a reproducer and candidate label only, with no winning model claim.

## 4. Three ways this fails before the flagship spend

| Failure mode | Mechanism and matched challenge | S1 kill switch |
|---|---|---|
| 1 · Wrong target masquerades as exact | Different GEMM reduction trees, stale speculative KV, invalid vocabulary rows, EOS off-by-one, or a label shifted into the draft. Force d correct and incorrect against AR, poison inactive pages and vary batching, compare IDs, sentinels and cursor logs. | One mismatched output or committed cache entry, future dependence, nonfinite score, unverified pack or failed R4 mutation stops the project. |
| 2 · Rank four cannot use the bonus | Basis predicts common syntax regardless of y. Teacher-forced acceptance collapses on sampled prefixes. Separate this from quantization mismatch with identical-training unconditioned, deranged and n-gram controls plus the EAGLE pilot. | Either B fails .45 acceptance LCB, .03 conditional lift, .05 lookup lift, domain floor or EAGLE comparison. Do not buy a corpus to rescue a failed mechanism. |
| 3 · Bandwidth saved on paper only | Padded MMA, Z writes, M tiling, quantized rival head, separate launches, cache repair or measured power eat the saved scan. Compare the same conditioned function in the two schedules, include every GPU/host step and gross joules. | Joint head >.80× serial, round >1.18× AR, wall or J/token gate miss, excess memory, stale telemetry, timeout or budget breach. Fall back to the best verified AR. |

**Decision discipline.** The real frontier test is a joint win against fast W4 and a competent conditional drafter on decoded work after prefill. A beautiful byte roof with no such win is a useful systems result and an unsuccessful acceleration claim.
