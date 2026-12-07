# Adversarial Audit Report: Track S234 (SiliQwen-3.0) — Round 3

- **Verdict:** `FAIL_FIX_REQUIRED` (All 4 Round 2 items `M1`, `L1`, `L3`, `L4` verified `CLOSED`; 1 new `MEDIUM` public-claim-vs-experiment mismatch + 4 `LOW` hardening/doc items found)
- **Verified Counts:** `0 CRITICAL / 0 HIGH / 1 MEDIUM / 4 LOW`
- **Auditors:** Blinded 2-CLI independent audit (`vibe` `mistral-large-4-0`, `RC=0`, `PASS` with `0C/0H/0M/2L`; `qwen` `qwen4-max`, `RC=0`, `FAIL_FIX_REQUIRED` with `0C/0H/1M/3L`)
- **Scope:** `$HOME/Projects/expedition/track-s234-siliqwen-v3/` + `$HOME/hf-releases/staging-siliqwen-3.0/` (CPU-only, zero GPU, zero HF upload)

## 1. Independent Pre-Checks (Router-Verified)

| Check | Command / Target | Result |
|---|---|---|
| Aletheia safety & hygiene | `aletheia audit-check ... --safety-scan --include-host-hygiene --strict-ancestors` | `PASS` (`10` files, `0` leaks, `0` safety findings, `0` ancestor permission findings) |
| Verifier `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) | `verify_s234_siliqwen_v3.py --check` | `PASS` (`58/58` R5 controls, `12` staging files, `HONEST_PARTIAL_KILL_GATE_DISCLOSURE`, `verdict_sha256=91f18116f02cd82e194898db30f9e9f07a3a850bc2595ac8a09cad626ebbfa57`) |
| CPU test suite `3x -I` | `$HOME/.venvs/aletheia-gpu/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) `test_s234_cpu.py` | `PASS` (`9/9` tests `OK` across all 3 flag sets) |
| Staging checksums | `cd $HOME/hf-releases/staging-siliqwen-3.0 && sha256sum -c SHA256SUMS` | `PASS` (`12/12 OK`) |
| HF publish dry-run | `publish_hf_artifact.sh --type model --repo ahrazzle/SiliQwen-3.0 ... --dry-run` | `PASS` (`DRY_RUN_COMPLETE=PASS`, `GATE_INTERNAL_IDS=PASS`, `GATE_SHA256SUMS_COMPLETE=PASS`) |

## 2. Round 2 Closure Verification (4/4 CLOSED)

All targeted Round 2 items (`S234-R2-M1`, `L1`, `L3`, `L4`) were independently verified closed by both blinded auditors:

- **`S234-R2-M1` (CLOSED):** `staging-siliqwen-3.0/README.md:58` now reads `1K..2K (lengths [1024, 2048])`, matching `PREREGISTRATION.json:111` (`context_lengths: [1024, 2048]`) and enforced by `verify_s234_siliqwen_v3.py:928-929` + R5 probe `staging_readme_passkey_4k32k`.
- **`S234-R2-L1` (CLOSED):** `SILIQWEN_REPO_SYNC_NOTES.md:34` discloses in the same clause that `|dNLL| = 0.0327 <= 0.05` while `last_logit_cos = 0.9766` misses `min_heldout_last_logit_cos = 0.999`.
- **`S234-R2-L3` (CLOSED):** `verify_s234_siliqwen_v3.py:994-997,1142-1151` cross-checks `energy_wh_run` against `avg_power_w * (nvml_samples / nvml_hz) / 3600` (`NVML_ENERGY_WH_MISMATCH`) and enforces `require_matched_nvml_windows` (`NVML_WINDOW_MISMATCH`), backed by R5 negative probes `verdict_nvml_wh_mismatch` and `verdict_nvml_window_mismatch`.
- **`S234-R2-L4` (CLOSED):** `staging-siliqwen-3.0/run_siliqwen3_inference.py:218-227,240,258-259` enforces `_safe_rel_bundle_path` (rejecting absolute POSIX/native paths, backslashes, `.`/`..`/empty segments) for both `SHA256SUMS` entries and `cfg["siliqwen_slqw_file"]` in `verify_bundle`, with negative tests in `test_s234_cpu.py:251-272`.

## 3. New Findings (Round 3)

### MEDIUM (1)
- **`S234-R3-M1`** (`verify_s234_siliqwen_v3.py:1859-1860,1873-1874,2258` vs `SILIQWEN_REPO_SYNC_NOTES.md:15,29`, `STAGE1_REPORT.md:18`, `staging-siliqwen-3.0/README.md:67`, flagged by Auditor 2 and router-confirmed): The `slqw_r5_no_kbias_3b3b` (`k_bias_mode="none"`) control sets `k_src = k_lin_rope + k_bias_rope` and `k_out = k_hat` — i.e., `b_k` is **folded into the quantized KV cache** (no `b_k` separation), **not omitted**. However, `SILIQWEN_REPO_SYNC_NOTES.md:15` claims total collapse `"when b_k is omitted or misapplied"`, and `README.md:67` / `STAGE1_REPORT.md:18` / `SILIQWEN_REPO_SYNC_NOTES.md:29` label the arm `no k_bias`. **Action:** Either update the public/report wording to `"no k_bias separation (b_k folded into quantized KV)"` across `README.md`, `SILIQWEN_REPO_SYNC_NOTES.md`, and `STAGE1_REPORT.md` (and update R5/verifier checks accordingly), or implement true `b_k` omission (`k_src = k_lin_rope`) and re-measure.

### LOW (4)
- **`S234-R3-L1`** (`staging-siliqwen-3.0/run_siliqwen3_inference.py:474-476`, flagged by both Auditors): `run_generate` joins `model_dir / slqw_name` directly without calling `_safe_rel_bundle_path` (unlike `verify_bundle`). Mitigated by `O_NOFOLLOW` + header/CRC checks in `load_slqw_weights` and `SHA256SUMS`-pinned `config.json`.
- **`S234-R3-L2`** (`verify_s234_siliqwen_v3.py:993-995`, flagged by Auditor 1): `nvml_energy_consistency_tol = 1e-05` (`PREREGISTRATION.json:289`) applies to `j_tok * tok_j == 1`, whereas the `energy_wh_run` cross-check uses a hardcoded `1e-3` relative tolerance (justified by 6-decimal JSON rounding; `KG-SW3-4` is already `False`).
- **`S234-R3-L3`** (`staging-siliqwen-3.0/run_siliqwen3_inference.py:3,516-523,566`, flagged by Auditor 2): Module docstring advertises `V720-64B KV`, whereas `run_generate` / `--kv-mode` only expose `3b3b`/`3b2b`/`bf16` and unrecognized `kv_mode` strings silently fall back to `bf16`.
- **`S234-R3-L4`** (`staging-siliqwen-3.0/README.md:81`, `verification_receipt.json:9`, `run_siliqwen3_inference.py:564`, flagged by Auditor 2): Internal feature codename `Bartleby` appears in public staging files (not a track/project ID or path leak, permitted by `rx_internal`).
