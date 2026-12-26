# Blinded Pre-GPU Adversarial Audit of Stage-3 Fused Sparse-Gather + HouseholderDelta Experiment

- **Environment:** Read-only CPU audit (`CUDA_VISIBLE_DEVICES=""`) of `$HOME/.cache/aletheia-snaps/stage3_audit/`. Do NOT execute CUDA/GPU code, do NOT modify files, and do NOT search outside this directory. Host has `31 GiB` system RAM and an `8 GiB` RTX 3080 (`sm_86`) GPU; the external `host_resource_guard.py --min-mem-gib 12` flag checks **host system RAM** (`MemAvailable >= 12 GiB`), while GPU VRAM is governed by `--require-gpu-idle` and `harness/vram_monitor.py`.
- **Role:** Independent adversarial systems & ML verification auditor. This code is about to launch on an 8 GiB RTX 3080 (`sm_86`) GPU. Your job is to catch ANY blocker before GPU time is spent.

## Mandatory Audit Checklist
1. **Kernel & Precision Soundness (`fused_householder_delta.py`, `fused_sparse_gather_attn.py`):**
   - Verify `C <= 32` FP32 WY precision lock (`cond(ut)` safety), FP32 sparse logits -> BF16 value gather, `safe_m` `-inf` guard against `exp((-inf)-(-inf))=NaN`, non-contiguous `q_scaled` handling, `|q|` / non-finite input guards, and Hopper safety (`FLA_TILELANG=0`).
   - Verify causal masking across ALL positions (`q_idx >= k_idx`), GQA broadcasting, and ALiBi `base_bias`/`clus_bias` certificate soundness (`0` bound violations).
2. **Dispatch, Causality & Experimental Integrity (`harness/architecture_v3.py`, `harness/tasks_v3.py`, `harness/train_and_falsify_stage3.py`, `harness/kg_validator.py`, `harness/pre_audit_cpu_gate.py`, `harness/FC_NET_V3_PREREG.md`):**
   - Confirm `fc_static_deep_v3` ACTUALLY enters the fused Triton `fused_sparse_gather_attn` path on CUDA (NO silent fallback blockers like `all(s==0.0)` or override gates!).
   - Confirm `0` future-token leakage across ALL arms (`tasks_v3.py` variable-lag `gen_copy_v3`, causal conv/attention masks).
   - Confirm the built-in Kubo-Ando WD-CSD solver in `architecture_v3.py` preserves exact dot-product invariance and zero bound violations.
   - Confirm `train_and_falsify_stage3.py` + `run_stage3_gpu.sh` enforce fair param/compute parity across arms, clean CUDA graph teardown (`release_graphs()`), `VRAM < 8 GiB` budget, `EXIT_VRAM_MIB < 50`, preregistered kill gates (`KG-V3-1..4`), and zero bare `assert`s.
3. **Verdict Output:**
   - Run read-only CPU verification commands inside this snapshot (`sha256sum -c SHA256SUMS && sha256sum SHA256SUMS` in both root and `harness/`, and `CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B harness/pre_audit_cpu_gate.py --sums harness/SHA256SUMS --prereg harness/FC_NET_V3_PREREG.md`).
   - Return a crisp `<=40L` referee report directly in your final response starting with one exact line: `VERDICT: PASS` (if zero blockers remain) or `VERDICT: FAIL` (if any blocker remains), citing exact file and line numbers for every finding, AND include the exact 64-hex `sha256sum` digests of `SHA256SUMS` and `harness/SHA256SUMS` you verified. Do NOT write files.
