# Independent Blinded Audit — Dory-2.0-4B SphereMap v4-Turbo Release Package

Auditor: independent pre-publish audit (CPU-only, read-only). No staged file was modified; nothing was pushed to Hugging Face or GitHub. All commands ran with `PYTHONDONTWRITEBYTECODE=1`.

Targets audited:
- HF staging: `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/`
- GitHub engine package: `.../play1_dory_v4_turbo_release/github_engine_pkg/`
- PR body: `.../play1_dory_v4_turbo_release/PR_BODY.md`
- Evidence: `.../play1_dory_v4_turbo_release/evidence/` and `.../gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/`

## VERDICT: PASS

R1 (blocking) = 0. R2 (major) = 0. R3 (minor) = 2, both in the publish runbook, not in the release package itself (Gate 7). Detail below.

---

## Gate 1 — Manifest Integrity & Weight Hygiene: PASS

HF tree: `sha256sum -c SHA256SUMS` → all 61 entries `OK`, EXIT 0. File census: 62 files on disk, 61 listed; the only unlisted file is `SHA256SUMS` itself (expected). Zero entries missing on disk. Zero symlinks. Zero `__pycache__`/`.pyc`. `model.safetensors` is present by design (this is the model repo) at 2,949,579,424 bytes, hash `58042494…fccee`, matching `SHA256SUMS`, `quant_manifest.json`, and `verification_receipt.json`.

GitHub package: `sha256sum -c SHA256SUMS` → all 18 entries `OK`, EXIT 0. Weight-file scan (`.safetensors/.bin/.pt/.pth/.gguf/.npz`) = **0**. `__pycache__`/`.pyc` = **0**. Symlinks = **0**. Only `SHA256SUMS` itself is unlisted.

## Gate 2 — HF Hub Contract & Upstream Licensing: PASS

- `config.json` parses cleanly; `model_type: "dory2"`, `architectures: ["Dory2ForCausalLM"]` present (Hub download tracking contract satisfied). Layer counts consistent: 14 input + 24 recurrent + 14 output = 52 = `num_hidden_layers`.
- `generation_config.json` parses (bos 1, eos [2, 11], pad 11, sampling defaults). `tokenizer_config.json` (`PreTrainedTokenizerFast`), `tokenizer.json`, `special_tokens_map.json`, `chat_template.jinja` all present and valid.
- `LICENSE` is the OpenMDW-1.1 text; README frontmatter declares `license: other`, `license_name: openmdw-1.1` with license link — consistent. `LICENSE-APACHE-2.0.txt` is the genuine Apache 2.0 text. `NOTICE_UPSTREAM_LICENSE.txt` names upstream `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16` at pinned revision `d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be`, states OpenMDW-1.1 for weights and Apache-2.0 for bundled config/modeling code, and matches the README "Scope and licence" section. No contradictions found.

## Gate 3 — Leak, Secret, Host-Path & Internal-ID Scan: PASS

Grepped both trees plus `PR_BODY.md` (fixed-string, recursive) for: `/home/`, `shahid`, `hf_`, `ghp_`, `sk-`, `AIza`, em dash (`—`), `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `GPU_STRIKE`, `LPI-`, `PLAY1`, `#45`.

- All patterns: **0 hits** in `github_engine_pkg/` and `PR_BODY.md`.
- HF tree: **0 hits** for every pattern except `hf_` (3 hits), which inspect to benign upstream code in `configuration_dory2.py:26,29,42` — the `_hf_strict` decorator imported from `huggingface_hub.dataclasses`. Not a token, not a leak.

## Gate 4 — Prose Gate (`verify_apros_gate.py --dupes --strict`): PASS

Run with `python3 -I -B` on all four files:

| File | Result | Errors | Warnings | Exit |
|---|---|---|---|---|
| HF `README.md` | PASS | 0 | 0 | 0 |
| HF `FINDINGS.md` | PASS | 0 | 0 | 0 |
| `github_engine_pkg/README.md` | PASS | 0 | 0 | 0 |
| `PR_BODY.md` | PASS | 0 | 0 | 0 |

## Gate 5 — Exact Numerical & Telemetry Cross-Check: PASS

Every claimed number was reconciled against `verification_receipt.json`, `eval_nvml_receipt.json`, `quant_manifest.json`, `eval_protocol.json`, and the primary `deliverable/RESULTS.md`. All matched; no unbacked number, no overclaimed speedup, no precision mismatch found. Spot-verified examples (claim → source):

- Turbo 36.885 tok/s / 0.5401 tok/J → receipt `benchmark.table.turbo` 36.884929314760285 / 0.5400992501822185; v4 reference 19.574 / 0.2665 → 19.573843434663516 / 0.2665486458301187. Full six-row benchmark table (KL, Top-1, raw/fitted PPL, tok/s, tok/J for BF16, v4, custom NF4, bnb NF4, bnb_cached, Turbo) matches the receipt digit-for-digit at the precision printed.
- "Identical logits across 384 greedy decisions", "largest absolute logit difference 0.0", "all six logit hashes matched" → receipt `benchmark.decode` (delta 0.0, flips 0, hashes 6, rounds 6 × 64 steps = 384) and RESULTS.md ("Turbo changed 0 of 384 greedy choices… hashes matched in 6 of 6 rounds").
- Suffix-PLD 59.458 tok/s (suite A), 36.132 vs Turbo 36.138 (suite B), 774 of 798 accepted, 2,304/2,304 tokens, 18 final caches → receipt `benchmark.suffix_pld` (matched/total 2304/2304; suites A/B rates 59.45785954850721, 36.13167713464304 vs 36.13753555173526; accepted 774/798; 2 suites × 3 prompts × 3 rounds × 128 = 2304; 18 state snapshots).
- PR body "identical logits across 256 steps", "256 of 256 tokens", "both final caches", "partial rejection", "SM 80/89/90 compile-only" → receipt `staging_smoke` (parity_tokens 256, parity_percent 100, max_abs_logit_diff 0.0, matching cache_sha256 pairs, rejected_blocks 1, compile_only [sm_80, sm_89, sm_90]).
- Offline table (ring buffer / code edit × Turbo / Suffix-PLD: tok/s, board W, J/tok, tok/J, Wh/run, peak °C) → receipt `staging_smoke.tests.*` matches all 24 cells; peak 3,984.94 MiB → `nvml_peak_mib` 3984.9375; 33,554,432 logits → 2 × 16,777,216 (`logit_count`); 104 of 105 accepted → accepted 104, 15 blocks × 7 = 105 proposed, 1 rejected block.
- Checkpoint 2,949,579,424 bytes and weight SHA-256 `58042494…fccee` → `stat`, `SHA256SUMS`, `quant_manifest.json`, receipt `model_sha256` all agree. "202 four-bit, 29 eight-bit" mixer projections → `quant_manifest.json` `tables=202`, `w8` list length 29 (231 total, consistent with FINDINGS.md). "Groups of 64", "16 fitted values per matrix" → `group_size=64`, FINDINGS.md "16 half-precision centroids".
- WikiText-2 perplexities 15.591947 / 16.095822 / 15.920562, 590 windows incl. 32 selection, BF16 3.173896 tok/s and 0.072844 tok/J → `previous_v4_evaluation` in receipt and grep-verified present in `eval_nvml_receipt.json`; FINDINGS.md cached-generation table agrees.
- 410.48 MiB verifier state → `snapshot_bytes` 430,424,064 = 410.48 MiB. Draft 0 GPU bytes → `draft_model_vram_bytes=0`. 100 Hz NVML → `target_hz=100`, measured ≈100.0 in every run; max sample gaps ≈10.1 ms (≈1 sample) recorded in receipt.
- Energy disclaimer: `"energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED"` present at top level of `verification_receipt.json` (and per-run in `staging_smoke`), and the exact sentence "Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)." appears verbatim in the HF `README.md` under the "Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)" heading. "Turbo led all three NF4 controls on all four quality measures and both rates" — verified arithmetically true from the table.
- "Median over six paired rounds of 64 decisions" → `rounds=6`, `steps_per_round=64`. Test split 2,048 targets / validation 1,024 → receipt `benchmark.splits`.

Informational (not a finding): HF README says "tested … with CUDA 13.4 and PyTorch 2.15.0"; the receipt shows nvcc 13.4.92 (toolkit 13.4, used for the kernels) with torch 2.15.0+cu132 (bundled runtime 13.2). The claim is accurate for the compile toolkit; a reader could wish for the runtime version too.

## Gate 6 — Code Security & R4 Parity Audit (CPU-Only): PASS

- `build.sh`: `set -euo pipefail`; arch validated by regex (`^[0-9]{2,3}$`, ≥ 80) before use; no eval, no untrusted input interpolation into commands. The sm_86 default when detection fails is announced on stderr ("Building CUDA kernels for sm_$arch") and documented in the package README — not a silent fallback. `native.py` invokes it via list-form `subprocess.run(..., check=True)`: a failed CUDA build raises, it cannot pass silently.
- No bare `assert` anywhere in runtime library code (`v4_turbo/`, CLI, tests); all runtime gates use explicit `check()`/`require()` raising `RuntimeError`/`ValueError`. Parity and cache checks raise on mismatch (`lookup.check_parity`, `decode.run`); telemetry gates raise on low Hz, unknown throttle bits, or >200 ms gaps.
- No shell injection: all `subprocess` calls use argument lists (`shell=False` default); no `os.system`, `eval`, `exec`, `pickle`. No hardcoded host paths in any shipped file. `decode.py` pins SHA-256 of config, loader, weights, and tokenizer before `exec_module` — tamper-evident loading.
- `native.reference()` falls back to the module's original `forward` only for non-vector (prefill-shaped) inputs — a shape dispatch, not a failure mask; vector inputs always go through the CUDA path with return-code checks.
- CPU test suite (`test_cpu.py`, 6 tests) run under all three flags with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, using `$HOME/.venvs/aletheia-gpu/bin/python3` (torch/numpy present, so the torch-import test actually executed):
  - `python3 -I -B` → Ran 6 tests, OK, EXIT 0
  - `python3 -I -O -B` → Ran 6 tests, OK, EXIT 0
  - `python3 -I -B -W error` → Ran 6 tests, OK, EXIT 0
  - (also system `python3 -I -B`, torch absent → OK with 1 skip, EXIT 0)
  - Post-run `__pycache__`/`.pyc` census in `github_engine_pkg/`: **0**. `sha256sum -c SHA256SUMS` re-run after testing: still all OK (tree untouched).
- R4 parity between trees: `diff -r` shows `github_engine_pkg/v4_turbo/` and HF `v4_turbo/` are byte-identical; `generate_v4_turbo.py`, `test_cpu.py`, `verify_gpu.py`, `requirements.txt` also identical across the two trees.

## Gate 7 — HF Publisher Dry-Run Gate: PASS with 2 R3 findings (runbook, not package)

The command exactly as briefed exits **2**: `publish_hf_artifact.sh` requires `--message` (script line 46: `[[ -n "$REPO" && -n "$DIR" && -n "$MESSAGE" ]] || usage`), which the briefed command omits.

With `--message` added, the dry-run completes **EXIT 0** and every internal publisher gate reports PASS: `GATE_README_FETCH=PASS`, `GATE_NO_PYCACHE=PASS`, `GATE_LEAK_SCAN=PASS`, `GATE_INTERNAL_IDS=PASS` (39 files), `GATE_SHA256SUMS=PASS`, `GATE_SHA256SUMS_COMPLETE=PASS` (61 entries), `HF_AUTH=user=ahrazzle orgs=M-Labs`, `DRY_RUN_COMPLETE=PASS`. Each collection also passes individually (EXIT 0 for both slugs).

- **R3-1** — Briefed dry-run command is not executable verbatim (missing required `--message`; exits 2). Remediation: add `--message "<commit message>"` to the publish invocation. File: audit brief / publish runbook; script: `~/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh:46`.
- **R3-2** — The script accepts only ONE `--collection`: line 36 (`--collection) … COLLECTION="$2"`) overwrites the variable, so a dual-`--collection` invocation silently registers only the LAST collection at publish time (dry-run exits before the collection step, so this is invisible in dry-run output). Remediation: invoke the publisher twice (once per collection slug), or patch the script to accumulate collections into an array. Script: `publish_hf_artifact.sh:36` and `:676-685`.

Neither finding is a defect in the staged release files; both are publish-runbook corrections. The package itself passes every publisher gate.

---

## Findings Summary

| ID | Severity | Location | Issue | Remediation |
|---|---|---|---|---|
| R3-1 | Minor | publish runbook / `publish_hf_artifact.sh:46` | Briefed dry-run command exits 2 (missing required `--message`) | Add `--message` to the invocation |
| R3-2 | Minor | `publish_hf_artifact.sh:36` | Dual `--collection` silently keeps only the last slug | Run publisher once per collection, or patch script to accumulate |

R1 = 0, R2 = 0.

## VERDICT: PASS

The staged HF repository, the zero-weights GitHub engine package, and the PR body are internally consistent, hash-sealed, leak-free, license-coherent, numerically backed by the primary receipts, and pass the prose gate, the CPU test suite under all three interpreter flag sets, and the publisher dry-run (with `--message` supplied). The two R3 items must be corrected in the publish runbook before the actual publish command is issued, but they do not block the release package itself.
