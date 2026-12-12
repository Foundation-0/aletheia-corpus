# Hone-X v3 · 12 Dec 2026
[PR 11](https://github.com/Moissanite-Labs/hone/pull/11) · feat/hone-x-v3 · 6e2aa851fde4ae01aaa0639e3300de8b01df24ad · [study](../../hone-v3/studies/README.md)
**Gate passed on CPU.** All 36 paired full-test BPB comparisons won, smallest margin 0.134641. Three seeds 17/61/103, T=128, 716,800 exposures per fit.
The v2 FP32 masters already train with integer forwards. Flat 1,024-weight E8 scales erase frequent small rows. INT2 forces a magnitude floor.
[Diagnosis](../../hone-v3/studies/diagnosis/README.md) · E8 space-only seed 17 text/code 3.38580/2.85171 vs 2.55446/2.04425. Rank 120/120, κ 595–1109. Norm sorting removes 96% of head-only loss.
Mean E8 all 4.06285/3.72362. Direct masters and H32 fail to cure it. Train-only ridge + FP16 per-row E8 scales 2.68065/2.20526, estimated 139,928 B.
V3 uses stationary banks, four-level hidden STE, ternary refinement and INT8 readout. Whole model 3.573/2.621 bpw. RoPE weight PTQ with lossless sign compaction.
|Stored B · BPB ↓|V3|RoPE INT8|INT2|INT2 GPTQ|
|---|---:|---:|---:|---:|
|139,456 · Shakespeare|2.654724|2.827409|2.905068|2.806853|
|139,456 · code|2.185597|2.418568|2.513841|2.404464|
|414,352 · Shakespeare|2.549676|2.717897|2.789696|2.749972|
|414,352 · code|1.970345|2.224038|2.315091|2.251846|
Without two generated tables, v3 wins all seeds at both sizes (2.751145/2.532015). Reproduction needs 29 private files. Matched storage and training streams, differing widths/MACs.
Separate four-key recall fits L4096 v3 48/48 both budgets vs INT8 9/17 and GPTQ 12/15 of 48. Writes align with routing. Overwrites still lose history.
Dyck-2 L1024 depths 4/8/12/16 each 768/768 membership and outer closes, using explicit depth, sticky flag and four recall states (224 B).
C11 AVX-512F/VNNI L4096 median wall tok/s small/large 20,387/6,724 vs small INT8 RoPE 3,150. Shared CPU, six trials, 56 B carried per v3 stream.
12,582,912 C/PyTorch logits matched. CPU 47 tests passed, 11 UBSan checks passed. Clean export aletheia audit-check PASS, three modes, WEIGHTS=0.
GitHub Actions passed for [Hone-X](https://github.com/Moissanite-Labs/hone/actions/runs/48947651711) and existing CI. All 61 remote PR paths match the audit tree.
[Worker launch](../../hone-v3/docs/training.md) · 10M CPU step and safetensors reload passed, 150M shapes only. CUDA unavailable. Run both opt-in BF16/compile/NVML tests before H200 training.
