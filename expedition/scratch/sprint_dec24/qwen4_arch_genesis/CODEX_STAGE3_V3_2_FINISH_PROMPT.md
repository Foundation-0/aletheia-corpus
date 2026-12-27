# Finish & Seal `Stage-3 v3.2` (`gpt-6.3-astra --effort xhigh --service-tier fast`, CPU-Only)

Continue directly from the already-written codebase in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage3_v3_2/`

You already wrote all source and test files (`architecture_v3_2.py`, `baselines_v3.py`, `fused_householder_delta.py`, `kg_validator_v3_2.py`, `pre_audit_cpu_gate.py`, `run_stage3_v3_2_gpu.sh`, `test_stage3_v3_2_cpu.py`, `test_v32_proofs.py`, `train_and_falsify_stage3_v3_2.py`) and timed out while finishing `test_v32_proofs.py`.

## Finish These Exact Steps (CPU-ONLY, `CUDA_VISIBLE_DEVICES=""`, ZERO GPU!)
1. Complete and run `test_v32_proofs.py`, `test_kg_validator.py`, `test_kernel_cpu.py`, `test_stage3_v3_2_cpu.py`, and `pre_audit_cpu_gate.py` (fixing any bugs uncovered, ensuring ZERO bare `assert`s across all `.py` files!).
2. Run **`3x R4` parity** (`-I -B`, `-I -O -B`, `-I -B -W error` with `TRITON_DEFAULT_FP_FUSION=1` if Triton compiles) on the deterministic CPU suite & validator and verify bit-exact SHA-256 digests!
3. Generate `SHA256SUMS` (`sha256sum -c SHA256SUMS` all OK).
4. Write `stage3_v3_2/FINDINGS_STAGE3_V3_2.md` (`<= 30` lines): exact diff vs `v3.1`, param counts & parity %, CPU proof results, `3x R4` digests, `SHA256SUMS` SHA-256, and exact 1-line command to run the live RTX 3080 benchmark (after blinded audit).
5. Run `$HOME/.local/bin/aletheia audit-check` on `stage3_v3_2/FINDINGS_STAGE3_V3_2.md` and confirm PASS. End with a `<= 10` line summary!
