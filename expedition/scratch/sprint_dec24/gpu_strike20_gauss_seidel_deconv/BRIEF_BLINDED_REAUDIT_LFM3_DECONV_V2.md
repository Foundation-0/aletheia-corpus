# Blinded Delta Re-Audit: LFM3-1.7B-SphereMap-LUT4-Deconv-v2 (D1 + Gate 4 Cold GPU Reload)

You are an independent, blinded adversarial verifier. Do NOT trust prior reports or receipts; verify everything directly from files on disk and live execution.

## Targets
- Staged artifact: `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/`
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/deliverable/`
- Prior audit report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/BLINDED_AUDIT_LFM3_DECONV_V2.md`
- Output report (write here): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/BLINDED_REAUDIT_LFM3_DECONV_V2.md`

## Efficiency Rule (IMPORTANT)
Batch independent read-only checks into 1–2 shell/Python commands so you finish well within 20 turns. Clean up any temporary scripts you create before exiting.

## Gates to Verify (Delta + Full Gate 4)
Note: Gates 1, 3, 5, and 7 already passed in the prior audit (`259/259` numeric checks, `0` mismatches, `0 B` delta, `0` leaks). For Defect D2, `deliverable/PROTOCOL.md` is cryptographically bound by `results/freeze.sha256` prior to test access and has `0` hard failures (only 2 A8 paragraph-length warnings); an immutable pre-test freeze waiver applies to D2 ONLY if `deliverable/PROTOCOL.md` matches `results/freeze.sha256` byte-for-byte and has `0` hard apros failures, `0` leaks, `0` em dashes, and `0` internal IDs.

1. **D1 Verification (Staged `README.md` + Integrity + Prose Gate):**
   - Verify `sha256sum -c SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/` (`15/15 OK`, `0` strays, sorted, excludes itself).
   - Verify `deliverable/PROTOCOL.md` still matches `deliverable/results/freeze.sha256` and `deliverable/` has `0` modifications (`sha256sum -c SHA256SUMS` inside `deliverable/`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/README.md` (`0` failures, `0` warnings, `RC=0`).
   - Confirm staged `README.md` includes: (a) the exact causal caveat that GS arms started from `A` with a uniform penalty while `M2` started from pass-1 scales under a ridge grid so order is not isolated, (b) baseline `A` PPL (`39.8400 / 22.3622 / 6.0615 / 12.6814`) alongside `v1` and `v2`, and (c) `0` host paths (`/home/`, username), `0` internal IDs (`GPU_STRIKE*`, `Track S*`, `LPI-*`, `SOP-*`, `EXP-Q*`, `AUDIT-*`, `#45*`), `0` em dashes, `0` broken relative links.

2. **D3 / Gate 4 Verification (Independent Cold GPU Reload & Exact Parity):**
   - First inspect how `deliverable/verify_reload.py` (or the deliverable's reload verifier) computes `deliverable/results/reload.json` and `verification.json` (tokenizer, prompt tokens, block slicing, dtype, hashing rule, kernel path).
   - Write ONE clean verification script under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/_tmp_gate4_verify.py` (delete it after running!) and execute it via the host GPU guard:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
       --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 1800 --timeout-seconds 600 -- \
       [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/_tmp_gate4_verify.py
     ```
   - In that single guarded GPU run:
     (a) Cold-load `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/` using ONLY its staged `lut4.py` and `model.safetensors` (`HF_HUB_OFFLINE=1`, `cuda:0`, `bfloat16`).
     (b) Independently verify ALL fixtures in staged `verification.json` (token IDs, greedy decode / top-k logits / hashes, finite BF16 logits).
     (c) Independently recompute the reload block hashes (matching `results/reload.json`'s exact protocol) AND verify how many of the `176/176` (or exact total in `reload.json`) block hashes match `deliverable/results/reload.json`.
     (d) If ANY block hash differs from `deliverable/results/reload.json`, ALSO run the deliverable's loader/kernel on the same input slice inside the same script (or compute exact `max_abs_logit_diff`, `mean_abs_logit_diff`, and exact KL diff vs reference) to definitively distinguish:
         - prior audit harness mismatch (e.g. different tokenization/slicing/dtype), vs
         - real numerical difference between staged `lut4.py` (`_level` inline PTX) and the deliverable's `self.lut` kernel!
     (e) Verify clean teardown (`del model; gc.collect(); torch.cuda.empty_cache(); assert torch.cuda.memory_allocated() == 0`).

3. **Write Verdict Report:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/BLINDED_REAUDIT_LFM3_DECONV_V2.md` (`<= 50` lines).
   - Line 1 MUST be strictly `# VERDICT: PASS` or `# VERDICT: FAIL`.
   - `PASS` ONLY if: D1 passes 100%, D2 pre-test freeze integrity is intact with `0` hard failures/leaks, AND Gate 4 achieves exact cold GPU reload parity (`verification.json` 100% PASS, `results/reload.json` exact hash match or proven exact-0 numerical discrepancy, `memory_allocated() == 0`, zero unresolved kernel bug).
   - Delete `_tmp_gate4_verify.py` before finishing.
