# Adversarial Audit Report: Track S234 (SiliQwen-3.0) — Round 2

- **Verdict:** `FAIL_FIX_REQUIRED` (All 13 Round 1 findings closed; 1 new public-facing `MEDIUM` overclaim + 4 `LOW` robustness/wording items found)
- **Verified Counts:** `0 CRITICAL / 0 HIGH / 1 MEDIUM / 4 LOW` (2 false positives rejected with proof)
- **Auditors:** Blinded 2-CLI independent audit (`vibe` `mistral-large-4-0`, `RC=0`; `qwen` `qwen4-max`, `RC=0`)
- **Scope:** `$HOME/Projects/expedition/track-s234-siliqwen-v3/` + `$HOME/hf-releases/staging-siliqwen-3.0/` (CPU-only, zero GPU, zero HF upload)

## 1. Independent Pre-Checks (Router-Verified)

| Check | Command / Target | Result |
|---|---|---|
| CPU ASan+UBSan selftest + clean | `make test-cpu && make clean` | `PASS` (`CPU_SELFTEST_PASS`, `0` ELF binaries left) |
| Aletheia safety & hygiene | `aletheia audit-check ... --safety-scan --include-host-hygiene --strict-ancestors` | `PASS` (`10` files, `0` leaks, `0` safety findings) |
| Verifier `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) | `verify_s234_siliqwen_v3.py --check` | `PASS` (`55/55` R5 controls, `12` staging files, `HONEST_PARTIAL_KILL_GATE_DISCLOSURE`, `verdict_sha256=530250f0...`) |
| CPU test suite `3x -I` | `$HOME/.venvs/aletheia-gpu/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) `test_s234_cpu.py` | `PASS` (`9/9` tests `OK` across all 3 flag sets) |
| Staging checksums | `cd $HOME/hf-releases/staging-siliqwen-3.0 && sha256sum -c SHA256SUMS` | `PASS` (`12/12 OK`) |
| HF publish dry-run | `publish_hf_artifact.sh --type model --repo ahrazzle/SiliQwen-3.0 ... --dry-run` | `PASS` (`DRY_RUN_COMPLETE=PASS`, `GATE_INTERNAL_IDS=PASS`) |

## 2. Round 1 Closure Verification (13/13 CLOSED)

All Round 1 findings (`S234-R1-C1/C2/H1`, `M1..M4`, `L1..L6`) were independently verified closed by both blinded auditors and router pre-checks:

- **`S234-R1-C1` (CLOSED):** `run_siliqwen3_inference.py:338-341` uses `((packed & 0x0F) ^ 8) - 8` / `(((packed >> 4) & 0x0F) ^ 8) - 8`, matching `verify_s234_siliqwen_v3.py:1720-1722`, CUDA `decode8_to_h2`, and `test_s234_cpu.py:197-222`.
- **`S234-R1-C2` (CLOSED):** `run_siliqwen3_inference.py:420-448` unpacks `<10I6Q` (`88 B` stride), validates `layer_idx`/`is_mxfp8` and `u64` offsets, and sets `final_off = total_nb - QWEN2_HIDDEN_SIZE`.
- **`S234-R1-H1` (CLOSED):** `run_siliqwen3_inference.py:265-281` `_rad(seed)` uses 128 successive `_splitmix64_next` calls (`+1` iff `(w & 1) == 0`), matching `verify_s234_siliqwen_v3.py:391-406`, `s234_qwen2_arena.hpp:445-462`, and `test_s234_cpu.py:127-138`.
- **`S234-R1-M1` (CLOSED):** `verification_receipt.json` drops internal IDs/paths; `verify_s234_siliqwen_v3.py:930-937` `rx_internal` covers `s234`, `aletheia.*`, etc. (`0` leaks across all staging files).
- **`S234-R1-M2` (CLOSED):** `s234_qwen2_kernels_sm86.cu:2162-2167,2222-2227` guard `idx_cb < 720u` and increment `ded_cnt` / set `poisoned` on `720..1023` (tested with `bad_w16=800` at `bench:783-799`).
- **`S234-R1-M3` (CLOSED):** `s234_qwen2_arena.hpp:831,872,940-963` fail-close if `fn_thr_` is null or `thr_fail_cnt_ > 0`, with 1 positive + 4 negative selftests.
- **`S234-R1-M4` (CLOSED):** `verify_s234_siliqwen_v3.py:850,2370-2371` fail closed with `STAGING_DIR_MISSING` when staging is absent.
- **`S234-R1-L1..L6` (CLOSED):** E5M2 floor `2^-16` (`1/65536`); 19-field `EXPECTED_CONFIG_PARITY` incl. `rope_scaling`; `d2d_copy_gbps` / `d2d_rw_effective_gbps` (`2x`); Exact-Q AST `ast.Attribute` allowlist; mock/GPU KV gates; `t16k` `nvml_target_s=1.5`, `files_scanned=10`, BF16 KV OOB canary, and `O_NOFOLLOW` in `run_siliqwen3_inference.py`.
- **Live GPU Re-Attestation Consistency:** `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `SILIQWEN_REPO_SYNC_NOTES.md`, `verification_receipt.json`, `verify_s234_siliqwen_v3.py`, and `PREREGISTRATION.json` agree on `HONEST_PARTIAL_KILL_GATE_DISCLOSURE` (`KG-SW3-1=T, 2=F, 3=T, 4=F, 5=T`), `.slqw` SHA-256 `b3746ebd...`, arena MiB, and `wt2_ppl == exp(wt2_nll)`.

## 3. New Findings (Round 2)

### MEDIUM (1)
- **`S234-R2-M1`** (`staging-siliqwen-3.0/README.md:58`, flagged by Auditor B): Public model card states `Passkey NIAH 40 items across 4K..32K`, whereas `PREREGISTRATION.json:111` specifies `context_lengths: [1024, 2048]` (`1K..2K`) and `verify_s234_siliqwen_v3.py` evaluates `1024`/`2048` (`61,440` prefill tokens). **Action:** Correct `README.md:58` to `1K..2K` (`[1024, 2048]`), re-hash `SHA256SUMS`, regenerate `verification_receipt.json`, and re-run `--check` + `--dry-run`.

### LOW (4)
- **`S234-R2-L1`** (`track-s234-siliqwen-v3/SILIQWEN_REPO_SYNC_NOTES.md:34`): States `"Held-out 16x64 NLL parity passes cleanly"` without noting in the same clause that `last_logit_cos=0.9766` misses `min_heldout_last_logit_cos=0.999` (disclosed elsewhere).
- **`S234-R2-L2`** (`track-s234-siliqwen-v3/s234_qwen2_kernels_sm86.cu:1821-1839`): `quant3_index_dev` / `quant2_index_dev` use `z >= thr` (bisect-right) whereas Python `torch.bucketize(..., right=False)` uses bisect-left (exact threshold hits e.g. `z == 0.0` pick opposite centroids).
- **`S234-R2-L3`** (`track-s234-siliqwen-v3/verify_s234_siliqwen_v3.py:965-983`): `_verify_nvml_arm` checks `abs(j_tok * tok_j - 1.0) <= tol` but does not cross-check `energy_wh_run` against `avg_power_w * (nvml_samples / nvml_hz) / 3600` or enforce `require_matched_nvml_windows`.
- **`S234-R2-L4`** (`staging-siliqwen-3.0/run_siliqwen3_inference.py:224-247`): `verify_bundle` joins `SHA256SUMS` `fname` and `cfg.get("siliqwen_slqw_file")` with `model_dir / fname` without rejecting absolute paths (`..` is rejected in `_open_dir_nofollow`, but an absolute path replaces `model_dir`).

## 4. Rejected False Positives (With Proof)

1. **Auditor A (`STAGE1_VERDICT.json` `files_scanned: 10` vs "9 files in snapshot"):** **Rejected:** `track/` contains 10 files (`Makefile`, `PREREGISTRATION.json`, `SILIQWEN_REPO_SYNC_NOTES.md`, `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, `s234_qwen2_arena.hpp`, `s234_qwen2_bench_sm86.cu`, `s234_qwen2_kernels_sm86.cu`, `test_s234_cpu.py`, `verify_s234_siliqwen_v3.py`). Auditor A omitted `Makefile` from its read-count summary; `verify_s234_siliqwen_v3.py --check` and `aletheia audit-check` both confirm `files_scanned=10`.
2. **Auditor A (`$HOME/...` placeholders in `PREREGISTRATION.json` and `STAGE1_VERDICT.json`):** **Rejected:** `$HOME/...` is the intentional host-hygiene placeholder convention (zero literal `/home/` or `/Users/` leaks).
