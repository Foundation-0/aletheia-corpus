# Task: Ship Audited 24-Certificate Noncommutative SOS Bell/NPA/DI-Randomness Suite to `Foundation-0/physics0` + Companion Public Hugging Face Dataset `ahrazzle/nc-sos-bell-npa-certificates`

**PI ALREADY PRE-APPROVED PUBLIC HUGGING FACE PUBLISHING AND FOUNDATION-0 PR SHIPPING — EXECUTE BOTH PARTS AUTONOMOUSLY WITHOUT WAITING FOR CONFIRMATION.**

Write a concise final receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/NC_SOS_BELL_SHIP_AND_HF_RECEIPT.md`.

## Mandatory Rules & Skills (Read First)
1. Read these skills BEFORE executing:
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (external writing discipline; every README, report, prior-art doc, PR body, HF dataset card, and GitHub issue comment MUST pass `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>` with `0` failures and `0` warnings — staged AND re-fetched live!).
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md` (for Part 2 HF publishing; use `$HOME/.venvs/aletheia-gpu/bin/python3` / `hf` CLI, stage under `$HOME/hf-releases/nc-sos-bell-npa-certificates/`, NEVER store weights/HF staging inside `expedition/`).
2. Zero leaks across EVERY committed & uploaded file, PR body, HF README, and issue comment:
   - NO `/home/<user>` or `/Users/` host paths.
   - NO em dashes (U+2014) or en dashes (U+2013) — use ASCII hyphens `-`.
   - NO `@`-mentions.
   - NO internal IDs (`OPUS-*`, `OPUS50`, `ASTRA-*`, `ASTRA50`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `Track S*`, `AUDIT-*`).
   - NO model/vendor/CLI/harness names (Claude, Opus, Anthropic, Codex, Astra, OpenAI, Gemini, Neon, Carbon, Helium, Vibe, Mistral, Hermes, OpenCode, Qwen, DeepSeek, Devin). Preserve legitimate scientific attributions (Bell, CHSH, Tsirelson, Navascues, Pironio, Acin, Collins, Gisin, Linden, Massar, Popescu, Hardy, Braunstein, Caves, Ioannou, Rosset, etc.).
   - NO `BRIEF_*`, NO `*.log`, NO `__pycache__`, NO `.pyc`, `WEIGHTS=0`.
   - End every GitHub PR body and issue comment with the exact footer line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
3. Stage git PR clones ONLY under `$HOME/.cache/pr_stage/<slug>/` (never `/tmp`), and delete `$HOME/.cache/pr_stage/<slug>/` after fresh-clone verification. Keep `$HOME/hf-releases/nc-sos-bell-npa-certificates/` intact per SOP-13.
4. Use `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` for all Python invocations.

---

## Source Artifacts
- Candidate directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus50_noncommutative_sos_bell_npa/`
- Audit verdict & hardening patch:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/nc_sos_bell_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/nc_sos_bell_blinded_audit_r1/candidate_hardening.patch`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/nc_sos_bell_blinded_audit_r1/PRIOR_ART_NC_SOS_BELL.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/nc_sos_bell_blinded_audit_r1/blinded_adversarial_probes.py` (use for local pre-ship regression testing ONLY — do NOT commit host-pinned audit harnesses into the PR!).

---

## Part 1: Audited PR to `Foundation-0/physics0`

1. Clone `Foundation-0/physics0` (`main`) into `$HOME/.cache/pr_stage/physics0_nc_sos_bell/`, check its exact `LICENSE` file and existing `studies/` layout (e.g., `studies/frustrated-quantum-magnets/` or similar — inspect `git log -n 5` and `ls studies/` to match repo conventions cleanly).
2. Create branch `feat/nc-sos-bell-npa-exact-certificates` from `origin/main` and study directory `studies/nc-sos-bell-npa-exact-certificates/`.
3. Copy ONLY clean release files from `opus50_noncommutative_sos_bell_npa/` (all `24` files in `certificates/`, `verify_nc_sos_bell.py`, `independent_recheck.py`, `mutate_nc_sos_bell.py`, `generate_nc_sos_bell.py`, `nc_realize.py`, `nc_sdp_core.py`, `make_manifest.py`, `run_r4.sh`, `seal_sha256sums.sh`, `generation_log.txt`, `PRIOR_ART_NC_SOS_BELL.md`, and rename `OPUS50_NC_SOS_BELL_NPA_REPORT.md` -> `NC_SOS_BELL_NPA_REPORT.md`; omit `BRIEF_*` and `*.log`!). Also add a concise `README.md` for the study directory.
4. **Apply EVERY required audit fix from `BLINDED_AUDIT_VERDICT.md` + `candidate_hardening.patch`:**
   - Apply `candidate_hardening.patch` to `verify_nc_sos_bell.py` and `independent_recheck.py` (verify zero fuzz/rejects; inspect every hunk carefully).
   - **Fix Release Blocker 3 (Novelty downgrade `B04–B07` -> `N0`):**
     - Read `nc_sos_bell_blinded_audit_r1/PRIOR_ART_NC_SOS_BELL.md` and `BLINDED_AUDIT_VERDICT.md`.
     - Update `certificates/B04.json`, `B05.json`, `B06.json`, `B07.json` so their novelty tag is `"N0"` (NOT `"N1_provisional"`), and update their notes/prior-art explanation accurately citing Ioannou & Rosset (`arXiv:2112.10803`, sections VII-VIII, exact optimal algebraic SOS proofs at `1+AB`, which embed into level 2). Keep canonical JSON formatting (single trailing LF, matching exact verifier expectations — check `verify_nc_sos_bell.py` and `independent_recheck.py`!).
     - Update `NC_SOS_BELL_NPA_REPORT.md` and `PRIOR_ART_NC_SOS_BELL.md` so ALL `24/24` certificates are consistently documented as `N0` (citing Ioannou & Rosset `arXiv:2112.10803`), and include the honest numerical-interpretation notes from the audit (`B07` vs `B06` slack `37529/100000000000000`, `generation_log.txt` coverage, exactness of the `8` sharp values `A02=20/7`, `A03=52/17`, `A04=4`, `A06=1/4`, `A07=6`, `C01=12/17`, `C02=3/5`, `C03=15/29`, and the distinction between outer NPA upper bound `U` and attained witness `L` on the `16` open intervals).
     - Scrub any `OPUS50` / internal ID / em-en dash / host path strings from all markdowns, scripts, and JSONs.
   - **Rebuild `MANIFEST.json` AND update manifest commitments & novelty checks in BOTH patched verifiers:**
     - Run `make_manifest.py` to regenerate `MANIFEST.json` cleanly from the updated `24` certificates.
     - Inspect where `candidate_hardening.patch` pinned the old snapshot manifest hash and novelty expectations (`B04–B07` `N1_provisional` vs `N0`!) in `verify_nc_sos_bell.py` and `independent_recheck.py` (and `mutate_nc_sos_bell.py` if it checks `MANIFEST.json` or `B04–B07` novelty!). Update the pinned manifest SHA-256 and `N0` expectations consistently across BOTH verifiers and the mutation suite so that `MANIFEST.json` + all 24 certs + both verifiers + mutation suite agree 100%.
     - Update `seal_sha256sums.sh` if it referenced the old `OPUS50_NC_SOS_BELL_NPA_REPORT.md` filename (now `NC_SOS_BELL_NPA_REPORT.md` + `README.md`).
5. **Run FULL Verification Suite on the Patched Release Tree:**
   - Run `run_r4.sh` (3-mode R4 parity: `-I -B`, `-I -O -B`, `-I -B -W error` across `verify_nc_sos_bell.py`, `independent_recheck.py`, `mutate_nc_sos_bell.py`): confirm `9/9` exit `0`, `0` stderr bytes, byte-identical stdout per script, `24/24` verified, `24/24` independently rechecked, and `1,140/1,140` (or updated total with `0` survived, `0` crashed!) mutations killed. Save regenerated `verification_report.json`, `independent_recheck_report.json`, `mutation_report.json`, and `R4.json`.
   - Run the adversarial probe suite (`nc_sos_bell_blinded_audit_r1/blinded_adversarial_probes.py`) against a temporary copy of your patched study dir (patching only the probe's input path/manifest-hash expectation if needed in a temporary scratch copy outside the repo!) to confirm **both patched drivers still reject `78/78` (100%) adversarial probes cleanly with `0` acceptances and `0` uncaught exceptions**! Delete the temporary probe copy afterwards.
   - Regenerate `SHA256SUMS` cleanly inside `studies/nc-sos-bell-npa-exact-certificates/` (covering all release files except `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits `0`.
   - Run `verify_apros_gate.py --dupes --strict` on `README.md`, `NC_SOS_BELL_NPA_REPORT.md`, and `PRIOR_ART_NC_SOS_BELL.md`: MUST be `0` failures, `0` warnings!
   - Run full zero-leak regex scan across ALL files in `studies/nc-sos-bell-npa-exact-certificates/`: MUST be `0` hits!
6. **Commit, Push, Open PR, and Fresh-Clone Verify:**
   - Commit cleanly on `feat/nc-sos-bell-npa-exact-certificates` (single-line message matching repo style, zero vendor/model co-author trailers), push to `origin`, and open a PR on `Foundation-0/physics0` with an `apros 0/0`-gated body ending with `Posted via an automated research workflow on behalf of ahrazzle.`.
   - Re-fetch the live PR body via `gh pr view` and run `verify_apros_gate.py --dupes --strict` (`0/0`) + zero-leak scan (`0`).
   - Clone `Foundation-0/physics0` fresh at branch `feat/nc-sos-bell-npa-exact-certificates` into `$HOME/.cache/pr_stage/physics0_nc_sos_bell_fresh/`: verify `sha256sum -c SHA256SUMS` (`0` errors), `bash run_r4.sh` (`9/9` pass, `0` stderr, identical stdout), `0` leaks, `apros 0/0`.
   - Delete BOTH `$HOME/.cache/pr_stage/physics0_nc_sos_bell/` and `$HOME/.cache/pr_stage/physics0_nc_sos_bell_fresh/`.

---

## Part 2: Companion Public Hugging Face Dataset `ahrazzle/nc-sos-bell-npa-certificates` + `physics0#43` Tracker Update

1. Stage under `$HOME/hf-releases/nc-sos-bell-npa-certificates/` (create fresh; copy exact verified release files from your clean tree before deleting staging, OR copy directly from the verified fresh clone before deleting it!).
2. Inherit the exact upstream `LICENSE` file verbatim from `Foundation-0/physics0` (check whether `physics0` uses `mit` or `apache-2.0` — match its exact SPDX identifier in the YAML frontmatter and include `LICENSE` verbatim!).
3. Write an `apros 0/0`-gated Hugging Face dataset card `README.md` with clean YAML frontmatter (`license`, `task_categories`, `tags`, `pretty_name`, `size_categories`) explicitly linking the live `Foundation-0/physics0` PR URL and commit SHA, documenting all `24/24` exact rational certificates (`8` sharp equalities + `16` certified rational `[L, U]` intervals, `24/24` `N0`), zero-float stdlib reproduction commands, and honest scope limits (outer NPA bound `U` vs attained realization `L`).
4. Generate root `SHA256SUMS` for `$HOME/hf-releases/nc-sos-bell-npa-certificates/`, verify `sha256sum -c SHA256SUMS` (`0` errors), run `3x R4` verification on the staged copy, run `verify_apros_gate.py --dupes --strict` (`0/0`) on `README.md` and all markdowns, and run full zero-leak scan (`0` hits).
5. Publish to public Hugging Face repo `ahrazzle/nc-sos-bell-npa-certificates` (`repo_type="dataset"`, `private=False`) using `$HOME/.venvs/aletheia-gpu/bin/python3` or `hf` CLI (`aletheia-hf-publish` & `hf-cli` skills).
6. Verify the LIVE dataset on Hugging Face:
   - Confirm `private: False` and exact commit SHA.
   - Re-fetch the live `README.md` from HF and verify `verify_apros_gate.py --dupes --strict` (`0/0`) + zero-leak scan (`0` hits).
   - Confirm live file count and `SHA256SUMS` presence/integrity.
7. **Update `Foundation-0/physics0#43` SOP-15 Breakthrough Tracker:**
   - Post ONE concise, `apros 0/0`-gated comment on `Foundation-0/physics0#43` linking the live `Foundation-0/physics0` PR URL + commit SHA AND the live public HF dataset `https://huggingface.co/datasets/ahrazzle/nc-sos-bell-npa-certificates` + commit SHA (ending with `Posted via an automated research workflow on behalf of ahrazzle.`). Verify live re-fetched comment passes `apros 0/0` + `0` leaks.

---

## Receipt Requirements
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/NC_SOS_BELL_SHIP_AND_HF_RECEIPT.md` with:
- Live `Foundation-0/physics0` PR URL, branch, HEAD SHA, file count, total size, fresh-clone `SHA256SUMS` & `R4` parity counts, mutation kill counts, adversarial probe `78/78` verification summary, and confirmation that `B04–B07` are `N0` (`24/24` `N0`).
- Live Hugging Face dataset URL (`https://huggingface.co/datasets/ahrazzle/nc-sos-bell-npa-certificates`), commit SHA, `private: False`, license inherited verbatim, uploaded file count, root & inner `SHA256SUMS` counts.
- Live `Foundation-0/physics0#43` tracker comment URL.
- Staged & live `apros` gate counts (`0/0`) and leak-scan counts (`0`) across all artifacts.
- Cleanup confirmation for `$HOME/.cache/pr_stage/physics0_nc_sos_bell*`.
