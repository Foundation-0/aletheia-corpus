# Adversarial Audit Report: Track S234 (SiliQwen-3.0) — Round 6

- **Verdict:** `PASS` (Prior Round 5 finding `S234-R5-M1` and Python LOWs `S234-R5-L2`, `S234-R5-L3` verified `CLOSED`; `0` new `CRITICAL`/`HIGH`/`MEDIUM` defects)
- **Verified Counts:** `0 CRITICAL / 0 HIGH / 0 MEDIUM / 2 LOW` (excluding non-defect snapshot scope note)
- **Auditors:** Blinded 2-CLI independent audit (`vibe` `mistral-large-4-0`, `RC=0`, `PASS` with `0C/0H/0M/2L`; `qwen` `qwen4-max`, `RC=0`, `PASS` with `0C/0H/0M/1L`)
- **Scope:** `$HOME/Projects/expedition/track-s234-siliqwen-v3/` + `$HOME/hf-releases/staging-siliqwen-3.0/` (CPU-only, zero GPU, zero HF upload)

## 1. Independent Pre-Checks (Router-Verified)

| Check | Command / Target | Result |
|---|---|---|
| Aletheia safety & hygiene | `aletheia audit-check ... --safety-scan --include-host-hygiene --strict-ancestors` | `PASS` (`10` files, `0` leaks, `0` safety findings, `0` ancestor permission findings) |
| Verifier `3x -I` (`-I -B`) | `verify_s234_siliqwen_v3.py --check` (`x3`) | `PASS` (`62/62` R5 controls, `12` staging files, `HONEST_PARTIAL_KILL_GATE_DISCLOSURE`, `verdict_sha256=ea955e642b53d535f978c0b70bbea5a199b9325a5f9e623a92e88d5f5b6d3a3b`) |
| CPU test suite `3x -I` | `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B test_s234_cpu.py` (`x3`) | `PASS` (`9/9` tests `OK` across all 3 runs) |
| Staging checksums | `cd $HOME/hf-releases/staging-siliqwen-3.0 && sha256sum -c SHA256SUMS` | `PASS` (`12/12 OK`) |
| Standalone bundle verify | `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B run_siliqwen3_inference.py --verify --model-dir ...` | `PASS` (`files_verified=12`, `config_parity_fields=19`, `header_crc_ok=true`, `payload_crc_ok=true`) |
| HF publish dry-run | `publish_hf_artifact.sh --type model --repo ahrazzle/SiliQwen-3.0 --dir "$HOME/hf-releases/staging-siliqwen-3.0" --message "R6 audit dry-run" --dry-run` | `PASS` (`DRY_RUN_COMPLETE=PASS`, `GATE_INTERNAL_IDS=PASS`, `GATE_SHA256SUMS_COMPLETE=PASS`, `0` uploads) |

## 2. Round 5 Closure Verification (`3/3 CLOSED`)

- **`S234-R5-M1` (`CLOSED`):** Both blinded auditors and the router independently verified end-to-end binding of on-disk `.slqw` bytes to `SHA256SUMS`, `verification_receipt.json`, `STAGE1_VERDICT.json`, and `PREREGISTRATION.json`:
  - `verify_staging_bundle` (`verify_s234_siliqwen_v3.py:875-892`): hashes every staging file's actual bytes via `_sha256_file_nofollow`, enforces `sum_entries[slqw_fname] == verdict["slqw_v2"]["slqw_sha256"]` (`STAGING_SLQW_SHA256_MISMATCH`) and `== prereg["reused_slqw_v2"]["slqw_sha256"]` (`STAGING_SLQW_PREREG_MISMATCH`), and strict-compares `verification_receipt.json`.
  - `verify_bundle` (`staging-siliqwen-3.0/run_siliqwen3_inference.py:246-283`): hashes on-disk bytes against `SHA256SUMS`, validates 64-hex `slqw_sha256` in `verification_receipt.json`, and enforces `sums.get(slqw_name) == exp_slqw_sha` plus `slqw_bytes` parity.
  - `run_live_gpu` (`verify_s234_siliqwen_v3.py:2314-2324`): calls `inspect_slqw_v2_header(slqw_path, verify_payload_crc=True)` and enforces `slqw_live_info["bytes"]` and `slqw_live_info["sha256"]` equality against `PREREGISTRATION.json`.
  - Negative probe & unit test: `staging_slqw_hash_unbound` (`verify_s234_siliqwen_v3.py:1565`) is active in the `62/62` R5 suite (`STAGE1_VERDICT.json` `r5_controls: 62/62`), and `test_s234_cpu.py:291-319` verifies `runner.verify_bundle` rejects a swapped `.slqw` with regenerated `SHA256SUMS` and `file_sha256`.
- **`S234-R5-L2` (`CLOSED`):** `run_siliqwen3_inference.py:240-256` validates every `SHA256SUMS` line with `re.fullmatch(r"([0-9a-f]{64})  (\S+)", line)` and rejects unlisted extra or missing files via `set(sums.keys()) != actual_files`.
- **`S234-R5-L3` (`CLOSED`):** `test_s234_cpu.py:101-102` enforces `self.assertGreaterEqual(r5["total"], 62)` and `self.assertEqual(r5["passed"], r5["total"])`.

## 3. Residual Low Findings (Non-Blocking)

- **`S234-R6-L1`** (`staging-siliqwen-3.0/run_siliqwen3_inference.py:230-284`, flagged by Auditor 1): Standalone `verify_bundle()` checks `set(sums.keys()) == actual_files` without the track-side `REQUIRED_STAGING_FILES` 12-file allowlist (`verify_s234_siliqwen_v3.py:869`). Defense-in-depth nit only; `verify_staging_bundle` and `publish_hf_artifact.sh --dry-run` enforce the full 12-file set.
- **`S234-R6-L2`** (`s234_qwen2_bench_sm86.cu:160`, flagged by Auditor 2): Benchmark binary accepts `hdr.rot_mode <= 1u` while the authoritative Python verifiers require `rot_mode == 1`. Unreachable under the `run_live_gpu` SHA-256 pin; hardening nit only.
