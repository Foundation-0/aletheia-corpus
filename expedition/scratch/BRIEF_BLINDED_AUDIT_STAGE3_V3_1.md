You are an independent, adversarial pre-GPU verifier auditing a read-only snapshot of a PyTorch/Triton architecture experiment located at:
[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/stage3_v3_1_audit/r2

Note on host resources: the target workstation has 31 GiB host system RAM and an 8 GiB NVIDIA RTX 3080 Laptop GPU (sm_86). Any external wrapper `--min-mem-gib 12` refers to host system RAM (not GPU VRAM). Do NOT run any GPU execution (`CUDA_VISIBLE_DEVICES=""`); run read-only CPU verification only with `PYTHONDONTWRITEBYTECODE=1`.

Audit checklist (execute inside the read-only snapshot using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`):
1. Integrity & Manifest: run `sha256sum -c SHA256SUMS` AND `sha256sum SHA256SUMS` inside the snapshot directory; confirm all 16 files pass with zero mismatches and include the exact 64-hex SHA-256 digest of `SHA256SUMS` verbatim in your report.
2. Static & Hygiene Audit: inspect all `.py` files for zero bare `assert` statements, zero silent `except:`/`pass` masking errors, zero `nan`/`inf` masking, zero causality/target leakage across all 4 arms (`llama`, `qwen4`, `fc_nope`, `fc_static_deep_v3_1`), exact matched per-example CE fairness across all 4 arms, and zero unintended FP32 KV copies in `fused_bf16_alibi_decode.py`.
3. Mathematical & Algorithmic Audit:
   - Verify Pre-Norm + `emb=1` residual scaling (`architecture_v3_1.py`) preserves causality (`0.0` future leak) and exact FP64/BF16 parity.
   - Verify Per-Example Balanced CE (`1/B` sequence CE) and stratified batching are applied identically across all 4 arms.
   - Verify `fused_bf16_alibi_decode.py` indexing, bounds guards (OOB -> NaN / masked), ALiBi slope math, and online softmax stability.
   - Verify Joint-Position ALiBi + NoPE clustering & `wd=0` 1D-parameter exclusions (`4/4` arms) preserve `0` certified pruning bound violations and that `KG-V3.1-3` gates are faithfully enforced in code.
4. Live CPU Verification (`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`): run `pre_audit_cpu_gate.py --sums SHA256SUMS --prereg FC_NET_V3_1_PREREG.md --max-seconds 5.0` and `test_stage3_v3_1_cpu.py` under `-I -B`, `-I -O -B`, and `-I -B -W error`.

Output format (STRICT — required for automated G4 gate binding):
- Include an explicit standalone line `VERDICT: PASS` (if zero blockers; list any minor notes separately) OR `VERDICT: FAIL` (if one or more blockers exist). Never emit both strings in the report.
- Include the exact 64-hex `sha256sum SHA256SUMS` digest verbatim on its own line.
- List exact `SHA256SUMS` status, CPU test pass counts, and any concrete `BLOCKER` or `MINOR` findings with exact `file:line` citations.
