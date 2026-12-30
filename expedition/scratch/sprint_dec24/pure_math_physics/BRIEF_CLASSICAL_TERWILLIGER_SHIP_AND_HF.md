# Task: Ship Audited 101-Certificate Classical-Code Exact-Rational Terwilliger SDP Suite to `Foundation-0/quotient-lp-bounds` + Companion Public Hugging Face Dataset `ahrazzle/classical-codes-terwilliger-certificates`

**PI ALREADY PRE-APPROVED PUBLIC HUGGING FACE PUBLISHING AND FOUNDATION-0 PR SHIPPING — EXECUTE BOTH PARTS AUTONOMOUSLY WITHOUT WAITING FOR CONFIRMATION.**

Write a concise final receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/CLASSICAL_TERWILLIGER_SHIP_AND_HF_RECEIPT.md`.

## Mandatory Rules & Skills (Read First)
1. Read these skills BEFORE executing:
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (external writing discipline; every README, report, prior-art doc, PR body, HF dataset card, and GitHub issue comment MUST pass `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>` with `0` failures and `0` warnings — staged AND re-fetched live!).
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md` (for Part 2 HF publishing; use `$HOME/.venvs/aletheia-gpu/bin/python3` / `hf` CLI, stage under `$HOME/hf-releases/classical-codes-terwilliger-certificates/`, NEVER store HF staging inside `expedition/`).
2. Zero leaks across EVERY committed & uploaded file, PR body, HF README, and issue comment:
   - NO `/home/<user>` or `/Users/` host paths.
   - NO em dashes (U+2014) or en dashes (U+2013) — use ASCII hyphens `-`.
   - NO `@`-mentions.
   - NO internal IDs (`ASTRA-*`, `ASTRA53`, `OPUS-*`, `OPUS53`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `Track S*`, `AUDIT-*`).
   - NO model/vendor/CLI/harness names (Claude, Opus, Anthropic, Codex, Astra, OpenAI, Gemini, Neon, Carbon, Helium, Vibe, Mistral, Hermes, OpenCode, Qwen, DeepSeek, Devin). Preserve legitimate scientific attributions (Delsarte, Schrijver, Gijswijt, Brouwer, Polak, Litjens, Terwilliger, Hamming, Johnson, Bose, Mesner, KARMA Research / Zenodo 25627414, etc.).
   - NO `BRIEF_*`, NO `*.log`, NO `__pycache__`, NO `.pyc`, `WEIGHTS=0`.
   - End every GitHub PR body and issue comment with the exact footer line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
3. Stage git PR clones ONLY under `$HOME/.cache/pr_stage/<slug>/` (never `/tmp`), and delete `$HOME/.cache/pr_stage/<slug>/` after fresh-clone verification. Keep `$HOME/hf-releases/classical-codes-terwilliger-certificates/` intact per SOP-13.
4. Use `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` for all Python invocations.

---

## Source Artifacts
- Candidate directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra53_classical_codes_terwilliger_sdp/`
- Audit verdict & hardening patch (`PASS_WITH_FIXES`, `0` blockers, `N1`–`N7` non-blockers):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/classical_terwilliger_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/classical_terwilliger_blinded_audit_r1/candidate_hardening.patch`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/classical_terwilliger_blinded_audit_r1/blinded_adversarial_probes.py` (for local pre-ship verification ONLY — do NOT commit host-pinned audit harnesses into the PR!).

---

## Part 1: Audited PR to `Foundation-0/quotient-lp-bounds`

1. Clone `Foundation-0/quotient-lp-bounds` (`main`) into `$HOME/.cache/pr_stage/qlp_classical_terwilliger/`, inspect its exact `LICENSE` file, existing `studies/` layout (compare against open PR #52 `studies/spherical-codes-exact-3pt-sdp/` style if helpful), and recent commit message style.
2. Create branch `feat/classical-codes-terwilliger-sdp` from `origin/main` and study directory `studies/classical-codes-terwilliger-sdp/`.
3. Copy ONLY clean release files from `astra53_classical_codes_terwilliger_sdp/` (all `101` certificate JSONs + verifier, independent rechecker, mutation suite, `run_r4.sh` or equivalent, prior-art doc, report renamed from `ASTRA53_CLASSICAL_TERWILLIGER_REPORT.md` -> `CLASSICAL_TERWILLIGER_REPORT.md`, plus a clean `README.md`; omit `BRIEF_*`, `*.log`, temp work dirs, and any host-pinned files).
4. **Apply ALL Audit Fixes (`N1`–`N7` from `BLINDED_AUDIT_VERDICT.md` + `candidate_hardening.patch`):**
   - Read `BLINDED_AUDIT_VERDICT.md` completely (`N1`–`N7`!).
   - Apply `candidate_hardening.patch` cleanly to the verifiers (`N1`, `N2` — verify zero rejects/fuzz and inspect every hunk!).
   - Apply documentation & citation precision fixes `N3`–`N7` cleanly across `CLASSICAL_TERWILLIGER_REPORT.md`, `PRIOR_ART_CLASSICAL_CODES.md`, and `README.md`. Confirm all `101/101` certificates remain honestly tagged `N0` (citing Schrijver 2005, Gijswijt–Schrijver–Tanaka 2006, Litjens–Polak–Schrijver 2017, Polak, Brouwer tables, and KΛRMA Research Dec 25, 2026 `DOI 10.5281/zenodo.25627414` on the 4 nonbinary cells beating Brouwer!).
   - Scrub any internal IDs (`ASTRA53`, etc.), em/en dashes, or host paths across ALL files in `studies/classical-codes-terwilliger-sdp/`.
   - Update any manifest/hash pins if modified by `N1`–`N7` so `MANIFEST.json` (if present), both verifiers, and the mutation suite agree 100%.
5. **Run FULL Verification Suite on the Patched Release Tree:**
   - Run 3-mode `R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`) across primary verifier, independent rechecker, and mutation suite (`9/9` exit `0`, `0` stderr bytes, byte-identical stdout per script, `101/101` verified, `4,828/4,828` dual PSD blocks, `20` sharp witnesses / `13,747` codewords, `608/608` or updated total mutations killed with `0` survived / `0` crashed!).
   - Confirm the hardened verifiers run cleanly even when invoked against a read-only tree (per `N1`) and reject every adversarial probe in `blinded_adversarial_probes.py` (run in a temporary scratch copy outside the repo and delete afterwards!).
   - Regenerate `SHA256SUMS` cleanly inside `studies/classical-codes-terwilliger-sdp/` and verify `sha256sum -c SHA256SUMS` exits `0`.
   - Run `verify_apros_gate.py --dupes --strict` on `README.md`, `CLASSICAL_TERWILLIGER_REPORT.md`, and `PRIOR_ART_CLASSICAL_CODES.md`: MUST be `0` failures, `0` warnings!
   - Run full zero-leak regex scan across ALL files in `studies/classical-codes-terwilliger-sdp/`: MUST be `0` hits!
6. **Commit, Push, Open PR, and Fresh-Clone Verify:**
   - Commit cleanly on `feat/classical-codes-terwilliger-sdp` (single-line message matching repo style, zero vendor/model co-author trailers), push to `origin`, and open a PR on `Foundation-0/quotient-lp-bounds` with an `apros 0/0`-gated body ending with `Posted via an automated research workflow on behalf of ahrazzle.`.
   - Re-fetch the live PR body via `gh pr view` and run `verify_apros_gate.py --dupes --strict` (`0/0`) + zero-leak scan (`0`).
   - Clone `Foundation-0/quotient-lp-bounds` fresh at branch `feat/classical-codes-terwilliger-sdp` into `$HOME/.cache/pr_stage/qlp_classical_terwilliger_fresh/`: verify `sha256sum -c SHA256SUMS` (`0` errors), `3x R4` (`9/9` exit `0`, `0` stderr, identical stdout), `0` leaks, `apros 0/0`.
   - Delete BOTH `$HOME/.cache/pr_stage/qlp_classical_terwilliger/` and `$HOME/.cache/pr_stage/qlp_classical_terwilliger_fresh/`.

---

## Part 2: Companion Public Hugging Face Dataset `ahrazzle/classical-codes-terwilliger-certificates` + Tracker Update

1. Stage under `$HOME/hf-releases/classical-codes-terwilliger-certificates/` (copy exact verified release files from the fresh clone before deleting it!).
2. Inherit the exact upstream `LICENSE` file verbatim from `Foundation-0/quotient-lp-bounds` (match exact SPDX identifier in YAML frontmatter + include `LICENSE` verbatim!).
3. Write an `apros 0/0`-gated Hugging Face dataset card `README.md` with clean YAML frontmatter (`license`, `task_categories`, `tags`, `pretty_name`, `size_categories`) explicitly linking the live `Foundation-0/quotient-lp-bounds` PR URL and commit SHA, summarizing all `101/101` exact rational Terwilliger SDP certificates (`38` binary Hamming `H2`, `27` constant-weight Johnson `J`, `20` ternary `H3`, `16` quaternary `H4`; `71` parameter sets; `53` integer gains over Delsarte LP; `20` sharp witnesses; `4,828` dual PSD blocks; `10,464` orbits; `17,990` positive pivots; `101/101` `N0`), exact stdlib reproduction commands, and honest scope limits.
4. Generate root `SHA256SUMS`, verify `sha256sum -c SHA256SUMS` (`0` errors), run `3x R4` on the staged copy, run `verify_apros_gate.py --dupes --strict` (`0/0`) on `README.md` and all markdowns, and run full zero-leak scan (`0` hits).
5. Publish to public Hugging Face repo `ahrazzle/classical-codes-terwilliger-certificates` (`repo_type="dataset"`, `private=False`) using `$HOME/.venvs/aletheia-gpu/bin/python3` or `hf` CLI (`aletheia-hf-publish` & `hf-cli` skills).
6. Verify the LIVE dataset on Hugging Face: confirm `private: False`, exact commit SHA, live re-fetched `README.md` passes `verify_apros_gate.py --dupes --strict` (`0/0`) + `0` leaks, and file count / `SHA256SUMS` match.
7. **Check SOP-15 Breakthrough Tracker on `Foundation-0/quotient-lp-bounds`:**
   - Check `gh issue list --repo Foundation-0/quotient-lp-bounds --state open` for an open breakthrough tracker issue. If one exists, post ONE concise `apros 0/0`-gated comment linking the new PR + commit SHA + live HF dataset `ahrazzle/classical-codes-terwilliger-certificates` (ending with `Posted via an automated research workflow on behalf of ahrazzle.`) and re-verify live `apros 0/0` + `0` leaks. If no tracker issue exists yet, record that in the receipt without inventing duplicate issues.

---

## Receipt Requirements
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/CLASSICAL_TERWILLIGER_SHIP_AND_HF_RECEIPT.md` with:
- Live `Foundation-0/quotient-lp-bounds` PR URL, branch, HEAD SHA, file count, total size, fresh-clone `SHA256SUMS` & `R4` parity counts, mutation kill counts, `N1`–`N7` fixes applied summary, and confirmation that all `101/101` certs are `N0`.
- Live Hugging Face dataset URL (`https://huggingface.co/datasets/ahrazzle/classical-codes-terwilliger-certificates`), commit SHA, `private: False`, license inherited verbatim, uploaded file count, root & inner `SHA256SUMS` counts.
- Live tracker issue comment URL (if applicable).
- Staged & live `apros` gate counts (`0/0`) and leak-scan counts (`0`) across all artifacts.
- Cleanup confirmation for `$HOME/.cache/pr_stage/qlp_classical_terwilliger*`.
