# Task: Publish Audited Hypergraph Turan & K4 Ramsey Flag Algebra Suite to Public Hugging Face (`ahrazzle/hypergraph-flag-algebra-certificates`)

## Pre-Approval (SOP-13)
**PI ALREADY PRE-APPROVED PUBLIC HUGGING FACE PUBLISHING — EXECUTE AUTONOMOUSLY WITHOUT ASKING FOR CONFIRMATION.**

First read:
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`

---

## Verified Source Snapshot
- Live GitHub PR: `https://github.com/Foundation-0/math0/pull/510`
- Branch: `feat/hypergraph-turan-ramsey-flags`
- Verified HEAD SHA: `4da3ec5cf87277baa7c3b25276c38328fd66c370`
- Repo directory: `studies/hypergraph-turan-ramsey-flags/` (`32` files, `1.55 MiB`, `WEIGHTS=0`, `16/16` exact-rational certs, `6,584` unlabeled classes, `4,615,193` labeled instances, `122` PSD blocks, `6` sharp, `16x N0`, `259/259` mutations killed, `90/90` adversarial probes caught, `3x R4` verified)
- Local ship receipt for reference: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/MATH0_HYPERGRAPH_FLAGS_SHIP_RECEIPT.md`

---

## Step-by-Step Publishing Protocol (SOP-13 + SOP-24)
1. **Fetch Exact Verified Source:** Clone `Foundation-0/math0` at branch `feat/hypergraph-turan-ramsey-flags` into a temporary working clone under `$HOME/.cache/pr_stage/hf_hypergraph_flags_src/` (verify `git rev-parse HEAD == 4da3ec5cf87277baa7c3b25276c38328fd66c370`, delete this temporary clone after staging!).
2. **Stage Under `$HOME/hf-releases/hypergraph-flag-algebra-certificates/` (KEEP staging dir post-upload per SOP-13!):**
   - Copy the `32` files from `studies/hypergraph-turan-ramsey-flags/` into `$HOME/hf-releases/hypergraph-flag-algebra-certificates/hypergraph_turan_ramsey_flags/` (preserving internal `SHA256SUMS` intact so `sha256sum -c SHA256SUMS` inside that subdir passes `31/31`!).
   - Generate a clean JSONL index `certificates_summary.jsonl` at the dataset root (`16` rows summarizing certificate ID, problem family, exact rational upper bound, decimal preview, sharpness flag, unlabeled classes, PSD blocks, positive/zero pivots, novelty tag `N0`, and relative file path) so Hugging Face Dataset Viewer previews all `16` certificates cleanly!
   - Write a root Hugging Face Dataset Card `README.md` (with clean YAML frontmatter pointing to `certificates_summary.jsonl`, MIT/CC-BY-4.0 license matching `Foundation-0/math0`, explicit link to `https://github.com/Foundation-0/math0/pull/510`, exact counts & reproduction commands, honest `16x N0` novelty accounting, and zero hype!).
   - Generate sorted root `SHA256SUMS` (`LC_ALL=C`, excluding only root `SHA256SUMS`, `.git`, `.cache`, `__pycache__`) and verify `sha256sum -c SHA256SUMS` exits `0`!
3. **Mandatory `apros 0/0` & Zero-Leak Gate:**
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on the markdown body of root `README.md` (YAML frontmatter stripped) -> MUST pass `0/0`!
   - Scan ALL staged files (every file, including JSON certificates & scripts) for:
     - `/home/<user>` host paths (`0` hits),
     - Internal IDs (`ASTRA-*`/`OPUS-*`/`LPI-*`/`SOP-*`/`CS-*`/`EXP-Q*`/`Track S*`/`AUDIT-*`, `0` hits),
     - Model/vendor/CLI workflow names (`claude`/`opus`/`anthropic`/`codex`/`astra`/`openai`/`gemini`/`neon`/`carbon`/`helium`/`vibe`/`mistral`/`hermes`/`opencode`/`qwen`/`deepseek`/`devin`, word-boundary case-insensitive, `0` hits),
     - Em dashes (`—`), en dashes (`–`), `@`-mentions in prose (`0` hits),
     - `WEIGHTS=0`, `0` `__pycache__`, `0` `.pyc`.
4. **Full Pre-Upload Verification Battery (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`):**
   - Run `verify_hypergraph_flags.py` (`16/16` PASS, `0` floats), `independent_recheck.py` (`-W error`, `16/16` PASS), `independent_audit_hypergraph_flags.py` (`16/16` PASS), `adversarial_probe_hypergraph_flags.py` (`90/90` caught), and `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_hypergraph_flags.py` and `independent_audit_hypergraph_flags.py` inside the staged tree, then re-verify `sha256sum -c SHA256SUMS` exits `0`!
5. **Create Public HF Dataset Repo & Upload via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` / `hf` CLI:**
   - Ensure repo `ahrazzle/hypergraph-flag-algebra-certificates` exists as a **public** dataset (`private=False`).
   - Upload `$HOME/hf-releases/hypergraph-flag-algebra-certificates/` cleanly (do not upload `.cache`/`__pycache__`) with commit message: `v1: publish audited 16-certificate hypergraph Turan and K4 Ramsey flag algebra suite (math0 PR #510)`.
6. **Live Post-Upload Verification:**
   - Fetch live repo metadata (`private: False`, exact live commit SHA, file count),
   - Download live `README.md`, root `SHA256SUMS`, and `certificates_summary.jsonl` (or shallow clone into a temp dir under `$HOME/.cache/pr_stage/hf_hypergraph_flags_live/` and delete after check!),
   - Re-verify live `README.md` body passes `verify_apros_gate.py --dupes --strict` `0/0` + `0` leaks,
   - Re-verify live `sha256sum -c SHA256SUMS` AND live `verify_hypergraph_flags.py` (`16/16` PASS) + `independent_audit_hypergraph_flags.py` (`16/16` PASS)!
   - Clean up temporary clones under `$HOME/.cache/pr_stage/` while KEEPING `$HOME/hf-releases/hypergraph-flag-algebra-certificates/`!

---

## Deliverable Receipt
Write complete receipt to:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HF_HYPERGRAPH_FLAGS_PUBLISH_RECEIPT.md`

including live HF dataset URL, exact live commit SHA, `private: False`, file count & size, `SHA256SUMS` counts, `3x R4` & `90/90` probe verification staged & live, `apros 0/0` staged & live, `0` leaks, and cleanup confirmation.
