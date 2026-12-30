# PR Ship Receipt: complex-spinor-dilated-scan (clean scrub)

- **PR URL:** https://github.com/Moissanite-Labs/kernels/pull/93
- **Commit SHA:** `bd513aba2225663965675090eca2b854fba26167` (branch `feat/complex-spinor-dilated-scan`, single commit on `origin/main`, replaces prior `ff232d4e` via `--force-with-lease`)
- **File count:** 16 files, all under `studies/complex-spinor-dilated-scan/`. Zero extraneous directories. `studies/astra18_triton_lfm3_graph/` fully removed.
- **SHA256SUMS:** 15 entries (excludes itself), `sha256sum -c` pass 15/15 in stage and 15/15 in fresh clone
- **3x R4 parity (stage and fresh clone, CPU only, `CUDA_VISIBLE_DEVICES=""`):** exit 0, empty stderr, byte-identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`; stage and fresh-clone stdout byte-identical to each other
  - verify_audit.py file SHA-256: `50d34b8872689cfc0c7a68ed9f713af4e03c4e034219c8536b18794cacf8ec62`
  - verify_audit stdout SHA-256: `9a0f7124cac0d17e7cba0816edc868042988cfceb935464fe70046379672f169` (status PASS, 297 compiled, 65 configurations, 130 unique kernel hashes, 15 SHA256SUMS entries)
  - mutations.py file SHA-256: `5ec51e45befbd25ef7dbc835e4deca000fbf1fdb5a9d4d540a5e8740f1dd5be9`
  - mutations stdout SHA-256: `3947830269ee0cdbac72e0789b3fa6bad9b02ba8b43d1d347a5d38b895428015`
- **Mutation kill count:** 370/370 killed, 0 survivors (families: csv 228, imaginary_sign 30, missing_conjugate 30, ring_off_by_one 30, verdict 28, preregistration 14, source 10)
- **Leak gate:** 0 hits for `/home/`, `ASTRA-18`, `ASTRA-21`, `ASTRA-16`, `LPI-`, `SOP-`, `EXP-Q`, `codex`, `claude`, `opus`, `gemini`, `mistral`, `vibe` across all staged files (text and JSON, `rg -a` including binary scan). 0 bare `assert` statements (AST scan) in all 5 Python files.
- **apros gate (`verify_apros_gate.py --dupes --strict`):** README.md 0 failures / 0 warnings; REPORT.md 0 / 0; PR body (staged) 0 / 0; live PR body (re-fetched via `gh pr view 93`) 0 / 0
- **PR body:** updated via `gh pr edit 93`, ends with "Posted via an automated research workflow on behalf of ahrazzle."
- **Fresh-clone verification:** exactly 1 commit (`bd513ab`) on `origin/main..HEAD`; `rg -a '/home/|ASTRA-'` returns 0 hits; `sha256sum -c SHA256SUMS` passes 15/15; 3x R4 parity byte-identical; 370/370 mutations killed
- **PREREGISTRATION.json:** scrubbed of `home_sha256`, `inspected_sha256`, `study` internal ID, and `sealed_ns` host timestamp. All design parameters, seeds, architectures, and kill gates preserved. New SHA-256: `80ccbf26c60c2e0b433269c211fe47194e90e69896a0132d07c5f62208498804`. Original sealed SHA-256 (`14c686c898735a6bb237c601509031aae78b0710a1fa8edd18e2ecec23a51a85`) documented in `REPORT.md` as historical provenance.
- **VERDICTS.json:** preregistration hash updated to match scrubbed plan; all gates, race metrics, and numerical peaks independently recomputed and confirmed by the portable verifier.
- **Stage dir deletion:** `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/kernels93_scrub/` confirmed removed (`ls` returns "No such file or directory")
- **CPU-only:** all verification ran with `CUDA_VISIBLE_DEVICES=""` using the CPU-capable venv interpreter. No GPU touched.

## What was removed from the prior commit

1. `studies/astra18_triton_lfm3_graph/` (4 files with internal IDs)
2. All `*.log`, `*.run.json`, `*.post_mib`, `*.power.json` (host paths in lock-file and venv paths)
3. `guard.sh`, `RECEIPTS.sha256`, `preregister.py`, `PREREGISTRATION.sha256`
4. `initial_numeric/` (superseded first attempt)
5. `JOINT.json`, `WIKI.json`, `NVML.json`, `R4.json`, `r4/` (raw telemetry with host paths)
6. `run_r4.py`, `summarize.py`, `worker.py` (host-coupled infrastructure)
7. `verify_astra21_audit.py` (replaced by portable `verify_audit.py`)

## Portable verifier design

The new `verify_audit.py` is fully self-contained: it reads only files in the study directory, requires only numpy, and uses no GPU, network, or host paths. It verifies:

1. Independent 2x2 real matrix + transpose + FIFO ring-buffer replay against `scan_arrays.npz`, `NUM.json`, and `CPU_REPLAY.json` across all 65 configurations, confirming worst relative errors 3.53e-7 forward, 4.36e-7 VJP, 3.34e-6 ring parity.
2. Exact recomputation of all WikiText-2 (60 rows), mod-32 oscillator (48 rows), and cached decode (24 rows) paired margins and unrounded decisions from the CSV tables against `VERDICTS.json`.
3. SHA256SUMS coverage (15 files) and internal consistency (case counts, array counts, design parameters, preregistration hash).
