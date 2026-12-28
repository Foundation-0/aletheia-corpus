# Blinded Adversarial Audit — GPU Strike 1 Deliverable
CPU-only audit; no GPU kernels executed. Snapshot: 40 files copied (`*.log`, `PROMPT_*` excluded).

## Gate 1 — Manifest & File Integrity: FAIL
- `sha256sum -c SHA256SUMS`: 38/38 OK. Manifest is in `deliverable/` (not root); covers all 38 files except itself. Root receipt is NOT hashed.
- Case-insensitive leak scan over all 38 hashed files, exact matches:
  - `run.sh:6` — matches `/home/` (absolute path exposing username + internal venv name)
  - `run.sh:7` — matches `/home/` (absolute path exposing username + internal project path)
  - `verify.py:129` — matches `/home/`, `lpi-`, `sop-` (the verifier's own leak-regex literals)
- Beyond the mandated pattern: `README.md:12` and `runtime.py:49` embed an internal project/worker identifier; `weights.py:12,14-16` embed a model-hub cache path plus vendor model names and snapshot hashes.
- Root cause: `verify.py:129` scans only README.md/RESULTS.md, so the `run.sh` leaks pass the shipped verifier undetected.

## Gate 2 — Telemetry & Arithmetic Consistency: PASS
- Recomputed independently from raw CSV/JSON via `python3 -I -B`: bridge 1152/1152 vs neural 1/1152; ClockGate 300,473/497,664 saved, 0 flips, 41,472 decisions; all six per-path step/saved counts and saved-% match.
- 39 primary + 1 stress tile (40 matrices). Codec means reproduce exactly (Mixed-4 0.079198, LUT-4 0.079396, v3 0.090441); LUT-4 beats v3 39/39; Mixed-4 wins 19/39; W80 beats RVQ 36/39 (losses at indices 23, 26, 36) and VQ 39/39; Fold80 loses 40/40.
- All 9 kernel cells reproduce exactly (packed/FP16 µs, ratios 0.9075/0.2608/0.0761/0.7679/0.2144/0.0560/0.9688/0.2426/0.0627, GB/s, peak %, W, mJ/vector, MiB); ratio == fp16_us/packed_us in every cell; max rel err 3.90364e-7 (FP32 ref) and 3.797e-4 (FP16 ref).
- Training-cost, inference-rate, expansion (per-seed 188/146/166 etc.; pooled 500/462/471) and A/B energy tables all recompute; `summarize.py` regenerates `summary.json` byte-identical (hash unchanged); receipt's manifest SHA-256 matches.
- All 11 `.py` compile under `-I -B`, `-I -O -B`, `-I -B -W error`; zero bare asserts (AST scan); shipped `verify.py` PASS in all three modes; `fixtures.py` PASS.
- NVML board-power disclaimer present in README, RESULTS and receipt (board-only, idle included, host/display excluded, no idle subtraction).

## Gate 3 — Code & Kernel Integrity: PASS
- No `.cu`/`.cpp`/`.hpp` exist; the kernel is a Python-embedded GPU DSL in `B.py`, so C++ static analysis is N/A. Hand-checked index/offset bounds: all loads in-bounds at tested shapes; max int32 offset ~6e7, no overflow hazard at these shapes.
- No silent fallbacks; the only `try/except` (`runtime.py`) prints, clears frames and re-raises; `check()` raises.
- Packed-loss diagnosis is accurate and not glossed: grid is (rows, batch), so weights are re-decoded per batch member with no cross-batch reuse; packed µs scales ~linearly with batch (109→411→1637) while FP16 stays flat (99→107→125), matching the stated cause and the explicit "reuse before deployment" caveat.

## Gate 4 — Honesty & Scope Disclosure (Law 4): PASS
- Every required null result is stated plainly: graph reachability near chance; Fold80 lost 40/40; no confirmed kurtosis crossover; packed kernel lost all 9 cells vs FP16; Age-clock inconsistent across seeds (+33/−3/+8, "most of the pooled lead came from one seed"); laptop board power excludes host CPU/RAM energy.
- Independently verified the 1/270 cache discrepancy (one arm, seed 43, L=256) and max logit diff 0.009780884 from `throughput.csv`. Bridge scores and Gaussian probes are explicitly disclaimed.

## Gate 5 — Prose & Privacy Gate (apros): PASS
- `verify_apros_gate.py <md> --dupes --strict`: README.md 0 failures / 0 warnings; RESULTS.md 0 / 0. (Root receipt, outside the hashed set, carries 1 A8 paragraph-length warning.)

## Gate 6 — Zero Weight / Cache Hygiene: PASS
- WEIGHTS=0: no `.safetensors`/`.bin`/`.pt`/`.gguf`/`.ckpt` in the original tree; no `__pycache__`/`.pyc`/`.o`/`.so`/ELF; no file >1 MB. (The snapshot's `__pycache__` was auditor-made via `py_compile`; removed at cleanup.)

## Gate 7 — Ship-Readiness & Target Repo: PASS (conditional)
- Canonical target: **Moissanite-Labs/weft-loom** (research/experimentation hub for records, raw results, audits). Not **Moissanite-Labs/kernels**, which hosts production bare-metal kernels — this packed kernel lost all 9 cells and is explicitly pre-deployment.
- PR-copy hygiene fixes required before ship: (1) scrub `run.sh:6-7` absolute paths/username/internal names to `$HOME`-relative placeholders; (2) scrub the internal identifier in `README.md:12` and `runtime.py:49`; (3) generalize vendor model names + snapshot hashes in `weights.py:14-16` and prose if blinding is required; (4) extend the `verify.py:129` leak scan to all hashed files; (5) fix the receipt A8 warning; (6) hash or relocate the root receipt.

## OVERALL VERDICT: FAIL (6/7)
