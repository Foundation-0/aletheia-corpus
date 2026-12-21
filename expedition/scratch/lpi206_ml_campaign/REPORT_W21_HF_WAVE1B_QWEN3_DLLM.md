# Wave 1B · Qwen3 masked diffusion · 21 December 2026
**2.03× faster at cap 16, 3.70× smaller on disk, 0/3 gates passed. No HF release staged or published.**  
**KG-DLLM-1 FAIL.** Every arm wrote once per slot with zero committed changes or revocations. Stock already latches. Strict improvement is impossible here.  
**KG-DLLM-2 FAIL.** A2 at 16 used 7.50 forwards and beat stock 32, stock 16 and random 16 on teacher NLL. All four scored 8/9 keys. Both preregistered routes require strictly beating random on keys too.  
**KG-DLLM-3 FAIL.** Compression passed. KL exceeded 0.05 at two mask rates. Quantised prose and teacher scores degraded.  
**Paper 3 v2** can cite a real compute saving and a negative control. This small, padding-heavy run cannot anchor a general churn, quality or deployment claim.  

## Model and controls
`dllm-hub/Qwen3-0.6B-diffusion-mdlm-v0.1` · `c8d24a3f4adaeef46881b450e1bf7d1005203bd7` · Apache-2.0.  
`A2DQwen3LMHeadModel` has 28 layers, width 1,024, SwiGLU 3,072, 16 Q / 8 KV heads of width 128, vocab 151,936. Bidirectional 4D padding-only attention, mask 151669, EOS 151645, pad 151643, no KV cache.  
The checkpoint stores 751,632,384 BF16 values. Identical embedding/head tensors tie at load, leaving 596,049,920 unique parameters. Imported pinned module directly because HF scans a demo-only dllm import.  
i9-11900H, four CPU threads, Torch 2.15.0, Transformers 4.57.0, FP32 SDPA. Warm 64-token full forward median 365.64 ms (3 runs). README greedy 8-step Berlin pilot 2.896 s, instrumented token IDs identical.  
12 held-out chats, three each in QA, arithmetic, Python and prose. Two disjoint calibration chats. Thinking off, greedy single 32-slot block. With 32 slots a 64-step schedule would spend 32 steps idle.  
Stock MDLM (A0) ranks masked sites by top probability. A1 uses seeded random ranks. All arms project only unresolved sites. Each cycle reads one frozen input and commits simultaneously.  
DSSC (A2) locks p₁≥.90 and margin≥.80, or the same proposal with p₁≥.60 and margin≥.45 twice. Fill by margin to 32/cap per scan or all remaining. Stop when full. Damped DSSC (A3) uses a logit EMA. Prior weight .45 yielded 21 calibration flips versus 24 at .20 with equal hits.  
Means over 12 prompts. The main sweep through scoring took ~18m25s before R4. Seconds include scan decisions and tracking, exclude load and scoring. Changing host load, rotated arm order. Flips are uncommitted top-1 changes per generated slot.  
Teacher NLL averages per-prompt masked CE in nats through first EOS, alternating even/odd masks under the FP model. It measures self-consistency and can reward false or repetitive answers.  
Keys count literal answer hits /9. EM counts normalised whole replies /12. Py counts parseable target functions or return fragments /3, exploratory after seeing a spurious hit. No generated Python answer ran.  

| Model | Cap | NFE | s/chat | Flips | NLL | Keys | EM | Py |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| FP A0 | 32 | 32.00 | 13.369 | 0.716 | 0.3353 | 8 | 2 | 3 |
| FP A1 | 32 | 32.00 | 13.950 | 0.646 | 0.5142 | 7 | 0 | 2 |
| FP A2 | 32 | 9.50 | 3.927 | 0.547 | 0.1118 | 8 | 1 | 3 |
| FP A3 | 32 | 10.58 | 4.892 | 0.513 | 0.1318 | 8 | 1 | 3 |
| FP A0 | 16 | 16.00 | 6.386 | 0.622 | 0.1537 | 8 | 1 | 3 |
| FP A1 | 16 | 16.00 | 6.545 | 0.576 | 0.3531 | 8 | 1 | 1 |
| FP A2 | 16 | 7.50 | 3.147 | 0.534 | 0.1341 | 8 | 1 | 3 |
| FP A3 | 16 | 8.25 | 3.323 | 0.464 | 0.2209 | 8 | 1 | 3 |
| FP A0 | 8 | 8.00 | 3.367 | 0.479 | 0.9096 | 8 | 1 | 3 |
| FP A1 | 8 | 8.00 | 3.286 | 0.544 | 0.5839 | 5 | 1 | 1 |
| FP A2 | 8 | 5.67 | 2.368 | 0.461 | 0.9579 | 7 | 0 | 3 |
| FP A3 | 8 | 6.08 | 2.611 | 0.401 | 0.8897 | 7 | 1 | 3 |
| Q4 A0 | 16 | 16.00 | 6.033 | 0.714 | 0.4058 | 8 | 1 | 3 |
| Q4 A2 | 16 | 7.42 | 3.006 | 0.625 | 0.6784 | 8 | 1 | 3 |

A2 at 16 ran 4.25× faster than A0 at 32. Pad tokens occupied 241/384 A2 slots at 16, so savings may shrink on longer answers. Mean NFE was 6 on the nine keyed tasks and 12 on prose.  
At 16, A3 reduced A2’s 205 proposal changes to 178 but worsened NLL. At 8 it dropped the number in “There are now  pens pens remaining in the box”.  
A0 and A2 at 16 both answered “The Red Planet is Red.” A1 earned a square-function hit despite invalid Python. A2 produced the correct square function but wrote “the lighthouse keeper turned the waves”.  

## Packed checkpoint and paired fidelity
Group-32 signed INT4 transformer matrices, group-128 INT8 shared embedding/head, FP16 scales, BF16 norms. Scale fit used diagonal activation second moments with ridge, without a full Hessian or PC-WSC implementation.  
Calibration head weighted relative MSE was 0.003870 INT4 vs 0.00002754 INT8. Final SwiGLU top 1% of channels held 88.68% of energy, max/median RMS 302×. Median final RMSNorm radial/tangent gain before learned scaling was 2.27e−9 (195 sites). These are local diagnostics.  

| Format | Payload bytes | File bytes | Payload ratio | Peak RSS KiB | KL at .2 / .5 / .8 | Top-1 matches |
|---|---:|---:|---:|---:|---:|---:|
| BF16 stored / FP32 runtime | 1,503,264,768 | 1,503,300,328 | 1× | 5,028,952 | reference | reference |
| Mixed Q4 / FP32 runtime | 405,870,592 | 405,926,920 | 3.704× stored, 2.937× unique | 3,583,416 | .035381 / .130754 / .109968 | 18/18, 40/44, 61/68 |

Separate process peaks include loading. Q4 expands once to FP32. RSS improved 1.40×. Combined A2 ran 2.12× faster than FP A0 at 16, with worse NLL and 240 vs 239 flips. No demonstrated packed-kernel gain.  
Full-vocabulary KL(FP‖Q4) on seeded nested masks of the same 12 canonical answers including EOS, rounded counts, minimum one.Means weight each masked position equally in nats.  
Tokyo’s short answer repeated the same two-site mask at .5 and .8 (KL 1.646 and 2.986). Omitting it post hoc gives .02668 and .04311. Both original failures stand.  
Q4 vs FP at 16 for A0 / A2 matched 343 / 346 final slots of 384, 262 / 284 token-and-step pairs, 0 / 0 whole commit trajectories and 6 / 7 visible replies of 12. Q4 A2 called the Red Planet Jupiter and generated “lighthouseighthouse”.  

## Receipts
`[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/qwen3-0.6b-dssc-exp/` holds protocol, suite, scripts, raw samples, traces and research checkpoint. Only this report went into expedition.  
R4 `-I -B`, `-I -O -B`, `-I -B -W error` verified all 168 generation receipts and reran representative real-model probes, with zero bare assertions. The full timed sweep ran once.  
Identical R4 SHA-256 `03f6635c28522502d6efb1305ab1b01bf1fef0eff28f58b00dbd76e622a6160e`. `SHA256SUMS` covers every script and receipt, digest `b27e08763e66cd9b964bc9ff9e30a4eabd1035f59aec1b57419f990b6052fd55`.
