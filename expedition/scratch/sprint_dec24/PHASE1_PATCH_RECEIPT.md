# PHASE-1 PATCH RECEIPT — CrystalSpec Modal Stage-1 (CPU-only, $0.00 cloud)

2026-12-24. Scope: `scratch/sprint_dec24/phase1_modal_crystalspec/` (10 files).
Hard rules honored: CPU-only (`CUDA_VISIBLE_DEVICES=""`), no `modal run`, no `chabi/`,
no local GPU; zero bare asserts; zero placeholders/oracle self-drafts/hardcoded taus/
bench-loop STE. H200 runtime remains UNVERIFIED by design (no paid launch).

## All 5 P0 blockers fixed + verified
- P0#1 false-PASS placeholders: deleted `propose=lambda ctx,x:target_next(...)` and
  `tau_fq=tau_qq-0.3`. Real 200-step AdamW/cosine Astra Rank-4 shared-E_0 distill +
  draft_q (W4 taps)/draft_f (BF16 taps) distill; real 4-cell 2x2 Delta_lock + Wilson 99%
  LCB. Verify: smoke `zero_target_mismatch=True`, cells `source=measured`; static scan 0
  placeholders; faults `gate_delta_lock_null`,`gate_tau_provenance` caught.
- P0#2 eager O(T^2)/no NVML: KV-cached CUDA-graph decode (StaticCache, B=1/16, 256
  prefill+64 steps, rotated 3-round windows) + real KV spec loops; NVML
  `nvmlDeviceGetTotalEnergyConsumption` J/tok & tok/J gates. Verify: structure needles +
  smoke spec bench 0 mismatches.
- P0#3 in-place mutation crash: frozen-weight banks (`build_w4_banks` reads
  `.detach().clone()`; `install_banks` swaps new modules); `deepcopy` model_q; w4/both
  clean. Verify: read-only bank build + AST/structure.
- P0#4 unrotated RTN Q2 + hardcoded (0,34,35): T1 H_128 + block-trace + intra-block-128
  pivoted equilibrated Cholesky-GPTQ (`quantize_q2_turing`, un-permuted, 0 gather) + O(L)
  W4-restore-in-Q2 screen (pin L0) + top-12 QPBO (`select_q2_islands`); `--target-mode w4`
  default. Verify: `test_t1_turing_q2_mse` (>=3% MSE cut vs RTN), `test_qpbo_islands_exact`
  (== exhaustive + independent DP oracle).
- P0#5 w6u denominator + lambda*: corrected `T_k=V(M_k)+k*c` (was `t_ver+k*t_draft`);
  exact global common-threshold lambda* (Dinkelbach) + bakeoff vs per-profile vs static.
  Verify: `test_tree_stopping_exact` (w6u==exhaustive for delta>0; literal V_0+k*c loss
  witness; embedded lambda* == original).
## Exact P=132 Farey split_K (Qwen3-4B, BN=128, S_max=32; identical alpha=0 & 1/50)
| proj | K | N | tiles | split_K | waves | SM eff | pow2 | gain (a=0 / a=1/50) |
|---|---|---|---|---|---|---|---|---|
| QKV | 2560 | 6144 | 48 | 11 | 4 | 100.00% | 8 | 1.0312 / 1.0280 |
| O | 4096 | 2560 | 20 | 13 | 2 | 98.48% | 32 | 1.0156 / 1.0193 |
| GateUp | 2560 | 19456 | 152 | 13 | 15 | 99.80% | 32 | 1.0021 / 1.0028 |
| Down | 9728 | 2560 | 20 | 13 | 2 | 98.48% | 32 | 1.0156 / 1.0193 |
100% agreement vs Opus 5.6 exact solver + exhaustive oracle (>=960 cases, P=48/132/142).
## R4 3-mode verification (byte-identical stdout) + preflight
`-I -B`, `-I -O -B`, `-I -B -W error`: all RC=0, 21/21 checks, 1397 assertions, 56 planted
faults. stdout SHA-256 (all 3): `a82e44e3c832240259a754737c018c2cd1a2fe944ac7b29f73dbf9b576d78935`.
`preflight_gate.py` RC=0 (PASS; modal CLI 1.7.0; 0 violations). CPU smoke orchestrator:
PASS, rank4 greedy/coupled 0/0, real 2x2, spec bench 0 mismatch.
## SHA-256 (every package file; 3 embedded solvers byte-identical to Opus originals)
| file | sha256 |
|---|---|
| preflight_gate.py | 2ed8c5c1d229683f964da1f2e6e493760fbd3a02f99fec7d2022852af44d2a86 |
| astra_rank4_head.py | e71ace3b2dd9a7c425a3d0218a9ef0106d21fe3050a0baf9e6f32c355e6d8194 |
| w4_manifold_drafter.py | a46df65c36c3965b30f4785936527d2a96a4b18ee53ae3c9fedb3bc6cf420d2c |
| triton_w4_h200.py | 69ba4653c37c86386bafee52b04b0d66a9f4faee0452cc3e972cd2e3864e8414 |
| stage1_runtime.py | ef283ffa536c41dda1cca9214cd07b2b99babf3267a490b5a70f0b7d42115c40 |
| modal_stage1_app.py | aa1c82fe0829f22a951dde3cdb8cd5705929ad7bc7779f8575f246616a90719a |
| diophantine_wave_scheduler.py | 5790b4ff79e82d19949dfbb8dfc9a36c2ef0bcc6f365672e1184f1d884354576 |
| weighted_tree_stopping_exact.py | 46fd1e9a0c0adb5b4df0b3c1c75d92dfda6fbe9134451794f53a2e3081fc56eb |
| qpbo_knapsack_exact.py | 6ab09a8b92f3e791fce827bebdc38fec77d9c4af2087028738de557789f122f9 |
| test_phase1_r4_cpu.py | 1fbd91ac39d9bd9d44c80a7324a82c7a44b7e8f463ced6110f1cb7b03e6263ad |
