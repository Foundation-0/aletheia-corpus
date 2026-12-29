# VERDICT: PASS

Blinded delta re-audit (D1 + D2 waiver + Gate 4) of `LFM3-1.7B-SphereMap-LUT4-Deconv-v2`, verified live from disk and a guarded cold GPU run. All three prior blocking defects are resolved. All temporary scripts were deleted after use.

## D1: staged README + integrity (PASS)

- Staged `sha256sum -c SHA256SUMS`: 15/15 OK, 0 strays, excludes itself; filename column sorted under system en_US.UTF-8 collation (not C byte order).
- Deliverable `sha256sum -c SHA256SUMS`: 71/71 OK, 0 strays, 0 modifications.
- Freeze intact: all 29 `results/freeze.sha256` entries OK; `PROTOCOL.md` sha256 `c6e8b284...` matches the freeze byte-for-byte (mtime 17:51 predates the 18:04 freeze).
- Apros `--dupes --strict` on staged `README.md`: 0 failures, 0 warnings, RC=0.
- Causal caveat present at README:56: GS1/GS2/GS_block started from baseline A with a uniform ridge penalty, M2 started from the pass-1 scaled state searching a ridge grid, so update order is not isolated.
- Baseline A PPL disclosed at README:49-52 (39.8400 / 22.3622 / 6.0615 / 12.6814) alongside v1 and v2 columns.
- 0 host paths, 0 usernames, 0 internal IDs (GPU_STRIKE*, Track S*, LPI-*, SOP-*, EXP-Q*, AUDIT-*, #45*), 0 em/en dashes; 3/3 relative links resolve (verification.json, measurements.json, LICENSE).

## D2: frozen PROTOCOL.md (waiver applies)

- `PROTOCOL.md` matches `results/freeze.sha256` byte-for-byte with 0 hard apros failures, 0 leaks, 0 em dashes, 0 internal IDs; only 2 A8 paragraph-length warnings (613/515 chars). The immutable pre-test freeze waiver conditions are satisfied.

## Gate 4: independent cold GPU reload and exact parity (PASS)

- Guarded run (`host_resource_guard.py`, RTX 3080 Laptop, torch 2.15.0+cu132, HF_HUB_OFFLINE=1, cuda:0, bfloat16): staged `test_cpu.py` integrity OK (439 tensors, 153 packed, 22910464 scales); cold load using ONLY staged `lut4.py` + `model.safetensors` (1244 MiB resident, all params BF16).
- All 4 `verification.json` fixtures independently verified (BOS-first in-vocab token IDs, exact sha256, exact top-32 logit values, finite BF16 logits): wiki `a8d6d1d4...`, long `31051048...`, math `4c72a81c...`, arc `67765189...`. 4/4 PASS.
- Reload protocol exactly replicated (eval labels from pinned `data.json` sha `f10bb1bd...`, BOS=124894, roll, batches of 4, 128-row `lm_head` blocks, raw-BF16 sha256): wiki 16/16, long 128/128, math 16/16, arc 16/16 = 176/176 block hashes match `results/reload.json`; all 4 global digests match; peak 1375.5 MiB.
- D3 root cause: the prior audit's block-hash mismatch was its own harness error. Staged `lut4.py` is byte-identical (cmp) to the deliverable `runtime.py` that produced the recorded reload; `reload.json` blocks and digests equal the warm `BEST.json` run with `max_abs_logit_diff` 0.0 (cross-verified). No numerical difference exists between the staged `_level` inline-PTX kernel path and the deliverable pipeline.
- Clean teardown: `del model; gc.collect(); torch.cuda.empty_cache()` then `torch.cuda.memory_allocated() == 0` (cleanup_bytes 0).

PASS requires D1 100%, D2 freeze integrity with waiver conditions met, and Gate 4 exact cold reload parity; all three hold, with zero unresolved kernel issues.
