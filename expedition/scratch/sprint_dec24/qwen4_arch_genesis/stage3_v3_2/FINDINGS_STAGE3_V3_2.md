# Stage-3 v3.2 CPU findings
## Changes from v3.1
- The four pre-norm FC layers retain width 128. HD head width doubled from 16 to 32, increasing state from 1,024 to 4,096 floats per layer. The FP32 kernel retains C=32 and now uses eight forward warps instead of four. SwiGLU widths changed from 451/450 to 368/357 (first three/last), or 451/451 to 368/358 without Conv2-K.
- Block 3 retains two ALiBi and two NoPE heads on the primary. H2 starts with K copied from Q, residual Conv2-K taps (1, −1) and log temperature −0.45. Entropy now excludes H2. The ramp starts at 98 s (70% of 140 s) instead of 20% of either time or work. The cap fell from 0.02 to 0.005.
- FC training replaces explicit FP32 attention with masked BF16 efficient SDPA. Llama incremental attention uses FP32 math SDPA and static FP32 KV. Fused ALiBi decode and sparse gather sources are unchanged.
- All four arms weight row CE by the square root of each supervised count and use fused AdamW. A 64-step warmup and 0.0025 → 0.00025 slot cosine replace the 16-step warmup to 0.001. Uniform copies per 16 rows rise from 1 to 8 for 24,000 examples, then 3.
- The clock includes checkpoints. Device weight rollback in the last 2 s replaces per-step CPU optimizer snapshots. The independent JSON validator raises the exact 4K speed threshold from 1.8× to 2× and the certified pruning threshold from 50% to 96%.
- Llama and Qwen4-mini each have 962,944 parameters. The primary changed from 963,108 to 962,916 (−0.00291% vs Llama) and the NoPE control from 963,236 to 963,044 (+0.01038%). The largest model exceeds the smallest by 0.01329%.
## CPU evidence
- Pre-audit passed in 2.07 s against a 5 s limit. G1 minimum lag SD/L was 0.213, G2 minimum normalized entropy 0.6873, G3 verified 19 files, G5 leakage was exactly 0.0 in FP64 and BF16 (520) on six arms, and G6 passed. G4 fixtures passed. Mandatory G4 rejected a missing report.
- On the v3.1 mix, variance multipliers fell 21.625770 → 1.329421 at mean counts and 21.803301 → 1.336332 averaged over spans. Each row contributed 6.25% of uniform-logit gradient energy. The entropy coefficient was zero at simulated step 380. H2 received zero entropy gradient.
- SDPA forward/VJP maximum FP64 errors were 6.66e−16/9.09e−13 and BF16 AMP relative errors 0.00347/0.00644. All four arms reduced copy/LM CE over eight fixed-batch updates, with primary 6.4436/6.1542 → 0.0092/0.0168.
- Triton CPU repeat outputs matched exactly. HD forward/state/VJP maximum error was 2.15e−6. Offline sm_86 ALiBi split/reduce used 64/47 registers without spills. HD backward used 255 registers with 84 B each of spill stores and loads.
- Synthetic 4K WD-CSD pruned 98.4375% with zero violations and identical BF16 output. Separate untrained 4K Llama CPU checks matched 128/128 static/eager argmaxes for seeds 370 and 371. Live speed, quality and pruning remain unmeasured.
- The four-arm dry run passed. The suite rejected 47/47 mutations and the standalone validator tests rejected 14/14 faults. The AST scan found zero bare assertions in 16 Python files.
## 3× R4 stdout SHA-256
With `CUDA_VISIBLE_DEVICES=""` and `TRITON_DEFAULT_FP_FUSION=1`, `./verify_cpu.sh` compared raw stdout byte for byte. Each digest matched under `-I -B`, `-I -O -B` and `-I -B -W error`. The fixture is synthetic. Stable gate output omits elapsed seconds.
- `test_stage3_v3_2_cpu.py` → `444570bb5fe3cd25194eacb919daf6020e99039dc5359ccaf23d1e58ecd84777`
- `test_v32_proofs.py` → `ee11266745e82afaaeabe5c20e372efa5c70d980e867f65bab1c787a2c8603e2`
- `test_kg_validator.py` → `c543be5a69ce6ec83d093509ad3a4958ac3acfdca671348d4d82f2bb9a4eca20`
- `test_kg_validator.py --fixture` → `4b2df341e23ce4463cdcdb7ac547f361b392d5cadd6eaf258c7f0da53ff3cd17`
- `kg_validator_v3_2.py fixture.json` → `6a0ffcae239ca8c6d5ebb027f9bedd9c1550d38eb9e7ae58f57a39a2efe4d904`
- `test_kernel_cpu.py` → `27df443345ae36edd94a76ac5456bcaa432eb80565dbf172187b9fd6a6acc80d`
- `test_kernel_cpu.py --compile` → `508be8c67045e687808fcc572e4756ff528be597f46597d286ae86096de48eb9`
- `pre_audit_cpu_gate.py --stable-output` → `7645086b94d01b41851e635f3ed34442a2629aa7493ae63825dc8b81c7bae053`

**Seal** — `sha256sum -c SHA256SUMS` verified 19/19 files. The SHA-256 of `SHA256SUMS` is `a80b49510e0bc0d8d3defac9e49e6ae399a2b18f069b50867543857035c5a1ca`.
## Live RTX 3080 command
Only after blinded G4 PASS and slot clearance, with the report at the path below and GPU 0 idle, run this line once.
`cd "$HOME/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage3_v3_2" && CUDA_VISIBLE_DEVICES=0 STAGE3_PASS_REPORT="$PWD/../BLINDED_STAGE3_V3_2_R1_PASS_REPORT.md" ./run_stage3_v3_2_gpu.sh "$PWD/gpu_run_r1/stage3_v3_2_gpu_results.json"`
