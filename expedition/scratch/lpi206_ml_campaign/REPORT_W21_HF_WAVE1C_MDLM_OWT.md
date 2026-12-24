# Wave 1C · MDLM-OWT · CPU benchmark · 21 December 2026

**1/3 kill gates passed.** 6.38× packed compression, 3.31× faster A2/32 vs stock/64, but diversity and KL gates fail. **Do not stage or publish `ahrazzle/mdlm-owt-DSSC-4bit-mlabs`.**
**Pinned model** [kuleshov-group/mdlm-owt](https://huggingface.co/kuleshov-group/mdlm-owt/tree/d0958fa851335ece6c15260ce0025f030673c0fb) `d0958fa851335ece6c15260ce0025f030673c0fb`, Apache-2.0, OpenWebText. 169,627,218 trainable parameters + 32 rotary buffer values = 169,627,250 stored FP32 values.
12 DDiT blocks, width 768, 12 heads, GELU MLP 3072, adaptive LayerNorm modulation, untied input/output matrices, bidirectional RoPE, time conditioning disabled, context 1024. GPT-2 vocabulary 50,257 plus absorbing mask 50257. Tokenizer revision `607a30d783dfa663caf39e06633721c8d4cfcd7e`.
Official log-linear SUBS/DDPM-cache sampler from [upstream code](https://github.com/kuleshov-group/mdlm/tree/22cd7e54c2f27c21971297ca6186c26896de8bb8), Apache license copied to NOTICE. CPU port uses FP32 SDPA and equivalent non-interleaved RoPE. Pilot 64-token forward 0.1485 s, masked-only head max difference 0.0 vs full forward.
Four CPU threads, i9-11900H, isolated Python, GPU hidden. Protocol and suite hashed at 07:05:42 UTC before outputs, no tuning. 12 fixed 64-token sequences (4 unconditional, 8 conditioned, 726 generated slots). Six separate authored prose passages, training overlap unknown.
A0 stock cached categorical DDPM with one reserved cleanup step. A1 uniform random positions with linear cumulative quota. A2 high-margin or two-scan stable latch plus margin-ranked quota fallback. A3 adds previous-logit EMA 0.30. A1–3 sample categorical tokens. All scans freeze input then commit simultaneously.
FP32 conditional masked NLL sums exact full-vocabulary CE on two complementary masks of generated suffix (mask class excluded). PPL = exp(NLL), not sequence likelihood. D2/D3 pooled distinct n-gram ratios, repeat = fraction of tokens beyond first occurrence within each sequence. Flips are precommit top-1 changes per slot.

## Axis A · FP32 generation (12-sequence batch, speed relative to stock/64)

| Cap | Arm | Actual NFE | s/batch | Speed× | NLL | PPL | D2 | D3 | Repeat | Flips/slot |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | A0 | 63 | 104.57 | 1.00 | 3.420 | 30.57 | 0.672 | 0.766 | 0.503 | 5.435 |
| 64 | A1 | 64 | 90.79 | 1.15 | 2.514 | 12.36 | 0.574 | 0.641 | 0.572 | 5.814 |
| 64 | A2 | 64 | 61.09 | 1.71 | 2.920 | 18.54 | 0.409 | 0.487 | 0.697 | 5.088 |
| 64 | A3 | 64 | 57.04 | 1.83 | 3.299 | 27.08 | 0.451 | 0.568 | 0.668 | 5.025 |
| 32 | A0 | 31 | 36.38 | 2.87 | 3.441 | 31.21 | 0.723 | 0.823 | 0.461 | 4.910 |
| 32 | A1 | 32 | 33.22 | 3.15 | 2.871 | 17.65 | 0.706 | 0.812 | 0.453 | 5.025 |
| 32 | A2 | 32 | 31.59 | 3.31 | 2.562 | 12.96 | 0.508 | 0.598 | 0.620 | 5.222 |
| 32 | A3 | 32 | 30.08 | 3.48 | 3.048 | 21.07 | 0.608 | 0.697 | 0.573 | 4.990 |
| 16 | A0 | 15 | 19.39 | 5.39 | 3.525 | 33.95 | 0.804 | 0.906 | 0.376 | 3.299 |
| 16 | A1 | 16 | 21.01 | 4.98 | 3.911 | 49.95 | 0.850 | 0.926 | 0.335 | 3.583 |
| 16 | A2 | 16 | 21.95 | 4.76 | 4.267 | 71.30 | 0.598 | 0.708 | 0.570 | 3.890 |
| 16 | A3 | 16 | 19.51 | 5.36 | 5.234 | 187.51 | 0.839 | 0.920 | 0.377 | 3.821 |
| 8 | A0 | 7 | 9.86 | 10.61 | 5.059 | 157.46 | 0.884 | 0.970 | 0.321 | 1.820 |
| 8 | A1 | 8 | 12.61 | 8.29 | 4.446 | 85.29 | 0.835 | 0.922 | 0.340 | 2.080 |
| 8 | A2 | 8 | 18.18 | 5.75 | 5.466 | 236.42 | 0.842 | 0.929 | 0.376 | 2.277 |
| 8 | A3 | 8 | 9.15 | 11.42 | 6.293 | 540.56 | 0.891 | 0.970 | 0.314 | 1.843 |

All 18 cells made exactly 726 commits, 1.000/slot, 0 committed flips and 0 revocations. Stock already absorbs. Realized NFEs are whole-batch counts, no DSSC early exit occurred. Timings include decisions, exclude scoring/loading, single run under variable host load.
A3 reduced proposal flips vs A2 at every cap (at 8, 2.277→1.843), with worse NLL at every cap. Repetition was lower. At 16, A2 lighthouse output loops “boy boy wheel wheel wheel boy” and A0 also generates repetitive fragments.

## Axis B · packed UINT4 and combined generation

Affine group32 on all eligible matrices including untied embedding/head, uint8 packed low nibble first, FP16 scale/min and other floating tensors. Exact file 678,522,728→106,282,484 bytes (6.384×), ~109 MB with GPT-2 tokenizer. Reload expands to FP32. No native INT4 kernel measured.
| t / masking | Sites | KL(FP‖Q4) nats | Top-1 agreement | Prose FP NLL | Q4 NLL | FP/Q4 s |
|---:|---:|---:|---:|---:|---:|---:|
| 0.2 | 71 | 0.133171 | 80.28% | 2.3819 | 2.4404 | 0.865/0.789 |
| 0.5 | 179 | 0.144081 | 79.89% | 4.0652 | 4.1275 | 0.671/0.599 |
| 0.8 | 287 | 0.232669 | 66.90% | 6.1762 | 6.2446 | 0.850/0.789 |

| Precision/arm at cap 16 | NFE | s/batch | NLL | PPL | D2 | D3 | Repeat | Flips/slot |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| fp32 A0 | 15 | 19.39 | 3.525 | 33.95 | 0.804 | 0.906 | 0.376 | 3.299 |
| fp32 A2 | 16 | 21.95 | 4.267 | 71.30 | 0.598 | 0.708 | 0.570 | 3.890 |
| int4 A0 | 15 | 27.57 | 4.315 | 74.80 | 0.776 | 0.875 | 0.395 | 3.372 |
| int4 A2 | 16 | 23.26 | 3.677 | 39.52 | 0.622 | 0.717 | 0.566 | 3.844 |
Isolated process load + warmed 12×64 forward peak RSS FP/Q4 2077.5/2594.0 MiB, forward 1.241/0.870 s. Full generation peaks 2160.3/2695.9 MiB (Q4 includes FP reference).
Manual review of all 24 Q4 outputs finds incoherence/repetitions in both arms, e.g. Q4 A2 bicycle prompt loops “bicycle bicycle bicycle” and Q4 A0 repeats “tomorrow, tomorrow”. Combined A2 lowers Q4 NLL while worsening diversity and repetition.

## Kill gates and Paper 3 v2 cross-validation

**KG-MDLM-1 PASS** · zero revocations and exactly one commit/position on every A2/A3 run. Equal to already-monotone stock and null.
**KG-MDLM-2 FAIL** · A2/32 vs A0/64 and A1/32 NLL 2.562 vs 3.420/2.871, 32/63 realized NFEs (50.79%), D2 0.508 vs 0.672/0.706, repeat 0.620 vs 0.503. Fails diversity/repetition and exact half-NFE. All matched-budget routes fail NFE and/or quality.
**KG-MDLM-3 FAIL** · 6.38× physical compression passes ≥3.5×, all three KL means exceed 0.05 and sampled coherence fails. Quant NLL alone cannot establish quality.
Wave 1B Qwen3 likewise showed 1 commit/slot, 0 revocations, failed strict quality gate and KL (.03538/.13075/.10997). Qwen A2/16 achieved 7.5 vs stock 16 NFEs, whereas MDLM achieved no early exit in this batch. Distinct architectures and greedy vs categorical protocols limit direct comparison. Paper 3 v2 should record negative replication of the joint Pareto/fidelity claim and observed damping of proposal flips.
**R4 PASS** · three live runs (`-I -B`, `-I -O -B`, `-I -B -W error`) with identical non-timing smoke receipts, audited all 18 full generation cells plus three KL conditions, 0 bare asserts in benchmark/port. Full timing sweep ran once. CPU startup fixes affected only equivalent JIT replacement.
All scripts, upstream code/license, frozen protocol, raw results, logs and packed weights in `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/mdlm-owt-dssc-exp/`. Pinned original weights only in `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/mdlm-owt/`. No HF write or paid cloud use.
