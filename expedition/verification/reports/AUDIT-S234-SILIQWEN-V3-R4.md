# Adversarial Audit Report: Track S234 (SiliQwen-3.0) — Round 4

- **Verdict:** `FAIL_FIX_REQUIRED` (All 3 targeted Round 3 items `S234-R3-M1`, `S234-R3-L1`, `S234-R3-L3` verified `CLOSED`; 1 new `MEDIUM` stale-verdict/missing-binding defect `S234-R4-M1` found by both blinded auditors + 1 `LOW` inherited bpw nit)
- **Verified Counts:** `0 CRITICAL / 0 HIGH / 1 MEDIUM / 1 LOW` (plus 1 snapshot-exclusion artifact noted and dismissed as expected)
- **Auditors:** Blinded 2-CLI independent audit (`vibe` `mistral-large-4-0`, `RC=0`, `PASS` with `0C/0H/0M/2L`; `qwen` `qwen4-max`, `RC=0`, `FAIL_FIX_REQUIRED` with `0C/0H/1M/1L`)
- **Scope:** `$HOME/Projects/expedition/track-s234-siliqwen-v3/` + `$HOME/hf-releases/staging-siliqwen-3.0/` (CPU-only, zero GPU, zero HF upload)

## 1. Independent Pre-Checks (Router-Verified)

| Check | Command / Target | Result |
|---|---|---|
| Aletheia safety & hygiene | `aletheia audit-check ... --safety-scan --include-host-hygiene --strict-ancestors` | `PASS` (`10` files, `0` leaks, `0` safety findings, `0` ancestor permission findings) |
| Verifier `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) | `verify_s234_siliqwen_v3.py --check` | `PASS` (`60/60` R5 controls, `12` staging files, `HONEST_PARTIAL_KILL_GATE_DISCLOSURE`, `verdict_sha256=91f18116f02cd82e194898db30f9e9f07a3a850bc2595ac8a09cad626ebbfa57`) |
| CPU test suite `3x -I` | `$HOME/.venvs/aletheia-gpu/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) `test_s234_cpu.py` | `PASS` (`9/9` tests `OK` across all 3 flag sets) |
| Staging checksums | `cd $HOME/hf-releases/staging-siliqwen-3.0 && sha256sum -c SHA256SUMS` | `PASS` (`12/12 OK`) |
| HF publish dry-run | `publish_hf_artifact.sh --type model --repo ahrazzle/SiliQwen-3.0 ... --dry-run` | `PASS` (`DRY_RUN_COMPLETE=PASS`, `GATE_INTERNAL_IDS=PASS`, `GATE_SHA256SUMS_COMPLETE=PASS`) |

## 2. Round 3 Closure Verification (3/3 CLOSED)

All targeted Round 3 items (`S234-R3-M1`, `S234-R3-L1`, `S234-R3-L3`) were independently verified `CLOSED` by both blinded auditors:

- **`S234-R3-M1` (CLOSED):** `verify_s234_siliqwen_v3.py:1879-1880,1893-1894` implements `k_bias_mode="none"` by folding `b_k` into the quantized KV (`k_src = k_lin_rope + k_bias_rope`, `k_out = k_hat`), and `verify_s234_siliqwen_v3.py:932-939,1034,1522-1525` enforces the unseparated wording (`folded directly into quantized kv without 0-bpw separation`) with two new R5 negative probes (`staging_readme_no_kbias`, `staging_readme_bk_omitted`, bringing the suite to `60/60`). `SILIQWEN_REPO_SYNC_NOTES.md:15,29`, `STAGE1_REPORT.md:18`, and `staging-siliqwen-3.0/README.md:67` all use the unseparated/folded wording.
- **`S234-R3-L1` (CLOSED):** `staging-siliqwen-3.0/run_siliqwen3_inference.py:476-477` now validates `siliqwen_slqw_file` via `_safe_rel_bundle_path(model_dir, slqw_name)` (matching `verify_bundle` at `:258-259`), backed by traversal/symlink negative tests in `test_s234_cpu.py:246-284`.
- **`S234-R3-L3` (CLOSED):** `staging-siliqwen-3.0/run_siliqwen3_inference.py:3,471-472,525-529,571` updates the module docstring to `H_8 x Had.16.3 / BF16 KV`, restricts `--kv-mode` choices to `("h8_had163_3b3b", "h8_had163_3b2b", "bf16")`, and raises `ValueError` on unknown `kv_mode` instead of falling back to `bf16` (tested in `test_s234_cpu.py:250-251`).

## 3. New Findings (Round 4)

### MEDIUM (1)
- **`S234-R4-M1`** (`STAGE1_VERDICT.json:435-437` vs `verify_s234_siliqwen_v3.py:1180,2413-2418`, flagged by both Auditors and router-confirmed): `STAGE1_VERDICT.json:435-437` records `"r5_controls": {"passed": 58, "total": 58}`, whereas `verify_s234_siliqwen_v3.py` now executes **60** R5 probes (`60/60` pass under `--check`, including the 2 new `M1` guard probes at `:1522-1525`). In `run_check` (`:2413-2418`), `hygiene_status.files_scanned` is checked for parity against `rederived`, but `rederived["r5_controls"]` is never compared against the fresh `r5 = run_r5_must_fail_probes(prereg)` result, and `_rederive_verdict_and_gates` (`:1180`) only checks `passed == total >= 40`. **Action:** Update `STAGE1_VERDICT.json` (and `verification_receipt.json` if bound) to `60/60` and bind `rederived["r5_controls"] == r5` in `run_check` (with an R5 negative probe if appropriate).

### LOW (1)
- **`S234-R4-L1`** (`staging-siliqwen-3.0/config.json`, `README.md:18`, `PREREGISTRATION.json`, `SILIQWEN_REPO_SYNC_NOTES.md:14`, flagged by Auditor 2): `siliqwen_weight_effective_bpw` is stated as `4.7304` (inherited from S194), whereas parameter-weighted recomputation from 183 U-1@4.5 bpw + 14 MXFP8@8.25 bpw linears (`45,312,000` U-1 groups + `2,924,544` MX groups, `* 32`) yields `7,297,007,616 / 1,543,569,408 = 4.7274` bpw (~0.06% lower, definition-dependent). Consistent across all artifacts.

*(Note: Auditor 1 also noted that the lightweight audit snapshot omitted the 4 large binary/tokenizer files from `REQUIRED_STAGING_FILES`; this is an expected snapshot-exclusion artifact, and `sha256sum -c SHA256SUMS` + `--check` verified all 12 staging files on the live staging directory.)*
