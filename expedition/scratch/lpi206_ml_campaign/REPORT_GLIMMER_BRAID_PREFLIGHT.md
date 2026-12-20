# Muse Glimmer 1.5 preflight

**Local preflight passed.** Branch `feat/dyadic-pcwsc-schur-cathedral` at `3b824ddf4a2fbe337f473e3249075c9971e340b6`, parent `0d60297`. Clean and one commit ahead. Ahraz Arifuddin <ahraz.arifuddin@gmail.com> authored and committed all nine files. No push, job, repo creation or upload. Prep used $0.00, zero Claude and zero Neon.

## Prior work and transfer decisions

Evidence comes from `glimmer_braid_astra.log` items 12, 14, 19, 38, 60, 86 and 98, the local SiliQwen4 Joint1b46 evaluation receipt, B2-Pro README, `RECEIPT_W2C.md` and `RECEIPT_T4.md`. Historical figures apply only to their original benchmarks. The probe isolates the scale refinement as a whole. No other individual Muse quality or speed gain has been measured.

| Prior advance | Decision in this commit | Evidence or reason |
|---|---|---|
| PC-WSC and quant-calibration-certs | Normalize each group covariance as (H + 0.15 mean(diag H) I) / 1.15. Keep dyadic scaling and two-column Schur feedback. Batch 28 candidates four at a time, preserving first ties. | Trace and batched search tests pass. The scalar normalization preserves the ideal objective ordering. H200 timing pending. |
| Nanbeige4.3-3B DualLoop PCWSC DRQ and SiliQwen4 v3 OnlineFWHT | Adapt iterative reconstruction. Recompute Schur codes at 100%, 95%, 90%, 85%, 80% peak, refit positive BF16 scales and accept only strict decoded-loss reductions. | Synthetic error down 12.3944%, KL down 13.1816%. No online FWHT or additional residual stream. |
| SiliQwen-3.5-9B E8Y, SiliGemma-4-E4B E8Y PCWSC C2, SiliQwen4 B2-Pro and entry sensitivity study | Keep selective precision. Add layer 2 to 5-bit language projections at 0, 1, 50, 51. Keep 5-bit vision projections. | Prior peaks at T1/T1/T1/T2. Payload rises 60,063,744 bytes from 4.476539679147688 to 4.492676831184243 bpw. E8Y needs a different decoder. B2-Pro's text-only recovery LoRA took PPL from 15.52 to 10.70 and requires separate training. |
| SiliQuant #143/#144 group-ball work | Test normalized Walsh-128 after dyadic scaling only in the probe. Skip deployment and the A16 lattice codec. | Gemma 27B WikiText KL vs Q8_0 was 0.034581 ± 0.001272 stock, 0.021905 ± 0.000939 hZBG128, 0.019999 ± 0.000748 hEBG128 and 0.017873 ± 0.000603 hA16BG128 at 4.5018 bpw for the last arm. The BF16 rotation alone breaks exactness here. |
| S220 RoPE key bias and S222 asymmetric K3/V2 | Skip KV transforms and affine folding. Keep norms and biases BF16. | S220 bias arm achieved 38/40 passkeys. S222 primary achieved 40/40 vs 0/40 without key bias. Muse disables attention bias and this export targets weights. |
| SiliQwen4 Joint1b46 NVFP4 and SiliGoedel SelectiveGDN | Adopt cold reload and selective protection. Skip Joint1b × 4/6 and GDN-specific changes. | Qwen4 PPL 9.3132 at 5.5625 bpw exceeds the 4.5 bpw storage budget. Muse has no matching GDN path. |
| SiliKernels, Qwen2.5 A16 Block-H4 QuadLPT/QuadSnake, HoloSphere and HoloEmit | Skip sm86 kernels, lattice layouts and quaternion architecture changes. | No compatible drop-in kernel for the mixed Muse wire format on H200. |
| SiliMuse-30B v2 SLQW-v5 and OrthTriad | Retain explicit loader packaging. Skip legacy CUDA wire and adapter. | Different base revision and runtime. Keep the pinned 1.5 teacher unchanged. |
| Earlier SiliGlimmer DFlash sweep | Leave decoding unchanged. | Prior 1.4503× at cap 15 with 402/494 rejections. No new live speed measurement. |

## CPU verification

Ran `$HOME/.venvs/aletheia-gpu/bin/python3` with CUDA_VISIBLE_DEVICES empty, OMP_NUM_THREADS=2 and HF_HUB_OFFLINE=1. Used unittest discovery for each named file and separately executed `scripts/rotation_probe.py`. Logs are in `seal_r4/`.

| Mode | test_dyadic_schur_cathedral.py | test_staging.py | Probe | Warnings / failures |
|---|---:|---:|---|---|
| A `-I -B` | 12/12 | 8/8 | pass | 0 / 0 |
| B `-I -O -B` | 12/12 | 8/8 | pass | 0 / 0 |
| C `-I -B -W error` | 12/12 | 8/8 | pass | 0 / 0 |

60/60 test executions and three byte-identical probe outputs, SHA-256 `12e560f20022ad1b1afc10fe6f8e551c556ea1c14fd39a9dcdd59bd386706cd8`. Seed 20261220, synthetic 64 × 128 weights, 512 calibration and 512 held rows. Error is summed squared logit error per row. KL is mean forward KL on synthetic logits.

| Arm | Error | KL |
|---|---:|---:|
| Original fixed-code fit | 1.4327603578567505 | 0.010258087888360023 |
| Refined dyadic | 1.255177617073059 | 0.00890591274946928 |
| Walsh-128 | 1.5562361478805542 | 0.011245699599385262 |

Maximum pre-pack drift was 0.0 dyadic and 0.015054935589432716 rotated. PC error was 8.455957412719727. SQ and searched SQ both scored 1.3753573894500732.

All nine files passed staged whitespace and content checks. Eight Python ASTs contained zero bare asserts. No embedded credentials, personal paths or listed internal IDs found. Long strings were reviewed. Bash syntax passed. Repository scan including ignored files found WEIGHTS=0 and no leftover checkpoints.

## Export and validation

- Pinned `meta-models/Muse-Glimmer-1.5-30B@4bc2b4050e6e7ea0d989131dbe55d7eb5b1a72aa`. The job checks tokenizer, config and index hashes.
- Custom `siliglimmer-cathedral-v1` sharded safetensors with a 1 GiB target, `model.safetensors.index.json`, `quantization_config.json`, group size 64, low nibble first, optional fifth bit LSB first, BF16 scales and packed dyadic exponents offset by four. Estimated raw payload 16,722,095,104 bytes for 29,776,626,688 parameters. Actual shard bytes including headers must stay within 4.5 bpw.
- The export includes processor, tokenizer, template, generation config, license, usage policy, notice, README, codec and loader. From a complete local snapshot use `from load_cathedral import load` then `model, processor = load(".")`. This expands parameters into BF16 and needs roughly 60 GB for weights alone.
- Prior CPU smoke (`braid_muse_smoke.py`, log item 86) used one text and one vision layer with synthetic weights. Four shards, 14,126,688 payload bytes, identical per-parameter BF16 SHA-256 maps after reload. Two disjoint 32 × 512 token panels. Greedy generation with up to two new tokens returned shapes [1,159] text and [1,475] image. All 12 prompts preprocessed. This verifies generation wiring only.
- The H200 job releases the first model and requires exact cold-reload hashes, strict wins over PC, SQ and searched SQ on every target matrix, 16,384 held tokens with forward KL in [−0.000001, 0.07], 12/12 exact OCR and valid NVML telemetry at ≥95 Hz. Energy covers the pipeline through OCR and is uncontrolled.
- After checks, stage `power.jsonl`, `verification.json`, `SHA256SUMS` and the allowlisted export in **ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging**. Create private with collisions rejected, verify privacy, upload once against the parent SHA, check privacy, commit, sizes and LFS digests. CPU staging tests used mocks.

## Coordinator launch

Read-only Hub check passed for the account, upstream revision and available name. `bash scripts/h200.sh 3b824ddf4a2fbe337f473e3249075c9971e340b6 --dry-run` exited 0 and reported “Job not submitted.” See `seal_r4/dry.log`. The price guard matched $5.00/hour. One H200 attempt, 90 minutes maximum, $7.50 compute cap under $8.00. Inner timeout 5,100 seconds with 15 seconds kill grace.

After push, run from the repository with this SHA at HEAD.

```bash
bash scripts/h200.sh 3b824ddf4a2fbe337f473e3249075c9971e340b6 --submit
```

The dry run cannot prove write authorization, GPU availability, dependency installation, memory fit, completion time, full-model scores or upload success. The launcher rechecks access, name and price at launch.
