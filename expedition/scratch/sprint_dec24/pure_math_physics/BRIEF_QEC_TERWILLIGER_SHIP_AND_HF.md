# Ship Verified QEC Terwilliger & Grassl Certificates (`350/350` Exact-Rational) to `Foundation-0/math0` + Public Hugging Face + `math0#54`

**STANDING AUTHORIZATION:** PI ALREADY PRE-APPROVED PUBLIC HUGGING FACE PUBLISHING (`ahrazzle/...`) AND ORG PRs (`Foundation-0/math0`) — EXECUTE AUTONOMOUSLY WITHOUT WAITING FOR CONFIRMATION.

## Inputs & Deliverable
- Source directory: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra56_quantum_terwilliger_grassl_sdp`
- Blinded audit verdict & hardening patch: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/qec_terwilliger_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md` and `candidate_hardening.patch`
- Required skills to read and follow verbatim BEFORE writing any external prose or uploading to HF:
  - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (run `verify_apros_gate.py --dupes --strict` -> MUST be `0/0` on PR body, HF README.md, and tracker comment, BOTH staged and live re-fetched!)
  - `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
  - `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
- Output receipt: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/QEC_TERWILLIGER_SHIP_AND_HF_RECEIPT.md`

## Mandatory Audit Fixes to Apply Before Shipping (`PASS_WITH_FIXES`)
1. **Blocker B1 (Prior-art citation for 28 AME generalized shadow swap exclusions):**
   - In `PRIOR_ART_QEC_TERWILLIGER.md` (under the Huber–Grassl bullet) and in the report's `"Two copies for general AME"` section (renamed to `QEC_TERWILLIGER_REPORT.md` in the shipped bundle — NEVER ship the filename `ASTRA56_QEC_TERWILLIGER_REPORT.md`!), explicitly cite:
     - Felix Huber, Christopher Eltschka, Jens Siewert, and Otfried Gühne, *Bounds on absolutely maximally entangled states from shadow inequalities, and the quantum MacWilliams identity*, J. Phys. A: Math. Theor. 51, 175301 (2018), `arXiv:1708.06298` — as the direct method precedent for all 28 `ame2`/`ame3`/`ame4` generalized-shadow swap exclusions, noting honestly that individual `(n, D)` exclusions may already appear in HESG 2018;
     - Eric M. Rains, *Polynomial invariants of quantum codes*, IEEE Trans. Inform. Theory 46(1), 54–59 (2000), as the origin of the generalized shadow inequalities;
     - A. J. Scott, *Multipartite entanglement, quantum-error-correcting codes, and entangling power of quantum evolutions*, Phys. Rev. A 69, 052330 (2004), for qubit AME non-existence.
2. **Apply `candidate_hardening.patch` (Non-blockers N1–N4 defence-in-depth):**
   - Apply `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/qec_terwilliger_blinded_audit_r1/candidate_hardening.patch` cleanly (`patch -p1 --fuzz=0`, or verify clean application) onto the staged release copies of `verify_qec_terwilliger.py` and `independent_recheck.py` (do NOT break manifest PIN `5b3139324e790628b3536dd2cea699c13dea75a7af873dbc1e4386f807661b79` or any of the `350/350` certificate JSONs!).
   - Also address N7/N8 cleanly where appropriate (note clearly in the report/prior-art that 2026 abstract checks confirmed arXiv:2603.19901 and arXiv:2610.37894 exist and cover the overlapping families, keeping all 350 records honestly tagged `N0`).
3. **Zero-Leak Cleanup & Re-Verification:**
   - Rename `ASTRA56_QEC_TERWILLIGER_REPORT.md` -> `QEC_TERWILLIGER_REPORT.md` in all staged PR & HF directories (exclude any `.log`, `BRIEF_*.md`, or scratch files).
   - Ensure ZERO occurrences of internal IDs (`ASTRA56`, `ASTRA-*`, `OPUS-*`, `LPI-*`, `SOP-*`, `CS-*`), host paths (`/home/<user>`), model/vendor/CLI workflow names, or em/en dashes in public prose (`apros` gate `0/0`).
   - Regenerate `R4.json` and `SHA256SUMS` cleanly in the staged release directory and verify:
     - `sha256sum -c SHA256SUMS` (`100%` OK),
     - `CUDA_VISIBLE_DEVICES="" WEIGHTS=0 PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B verify_qec_terwilliger.py -` (`350` proofs, `1,166` blocks, `PASS`, exit 0, `0` stderr),
     - `independent_recheck.py -` (`350` proofs, `1,166` blocks, `PASS`, exit 0, `0` stderr),
     - `mutate_qec_terwilliger.py` (`605/605` killed, `0` survivors, `0` crashed),
     - `run_r4.py -` (`9/9` parity, exit 0, `0` stderr).

## Step 1: Ship PR to `Foundation-0/math0`
- Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/qec_terwilliger_math0` (NEVER `/tmp`!).
- Place the complete verified bundle under a clean subfolder (check existing QEC folder layout in `Foundation-0/math0` — e.g. `certificates/qec_terwilliger_grassl/` or sibling to the `math0#509` QEC folder) with `WEIGHTS=0` and exact upstream license (`apache-2.0`).
- Verify ALL checkers, `mutate_qec_terwilliger.py`, `run_r4.py -`, and `sha256sum -c SHA256SUMS` pass inside a **fresh clone** of your pushed PR branch!
- Draft PR title & body following `apros` (`verify_apros_gate.py --dupes --strict` `0/0`, British spelling, honest `N0` scoping, citing HESG 2018 / Rains 2000 / Scott 2004 / Anglès Munné–Huber 2026 / Lai 2026, ending with `Posted via an automated research workflow on behalf of ahrazzle.`).
- Push branch & open PR on `Foundation-0/math0`. Re-fetch the live PR body via `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` -> `0/0` + zero-leak scan!
- Clean up `$HOME/.cache/pr_stage/qec_terwilliger_math0` after fresh-clone verification passes.

## Step 2: Publish Companion Public Hugging Face Dataset (`ahrazzle/qec-terwilliger-grassl-certificates`)
- Stage under `$HOME/hf-releases/qec-terwilliger-grassl-certificates/` (NOT inside `expedition/`!) with exact upstream license `apache-2.0` verbatim (`LICENSE` + YAML frontmatter `license: apache-2.0`), complete `350/350` certificate bundle, `QEC_TERWILLIGER_REPORT.md`, `PRIOR_ART_QEC_TERWILLIGER.md`, verifiers, `R4.json`, `SHA256SUMS`, and an `apros`-gated `README.md` (`verify_apros_gate.py --dupes --strict` `0/0`, cross-linking the live `Foundation-0/math0` PR URL!).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` / `hf` CLI to create/upload public dataset `ahrazzle/qec-terwilliger-grassl-certificates` (`private=False`).
- Perform live re-download verification into `$HOME/.cache/pr_stage/hf_qec_terwilliger_verify`, verifying `sha256sum -c SHA256SUMS`, `verify_qec_terwilliger.py -`, `independent_recheck.py -`, and live `README.md` `apros 0/0` + zero-leak scan! Remove `$HOME/.cache/pr_stage/hf_qec_terwilliger_verify` after verification.

## Step 3: Update SOP-15 Breakthrough Tracker (`Foundation-0/math0#54`)
- Post a crisp, `apros 0/0`-verified comment on `Foundation-0/math0#54` linking the live `math0` PR URL, commit SHA, public HF dataset URL + revision SHA, and exact verified counts (`350/350` QEC records, `1,166/1,166` PSD blocks, `85/85` MacWilliams-free checked witnesses, `605/605` mutation kills per checker, `N0`), ending with `Posted via an automated research workflow on behalf of ahrazzle.`.
- Re-fetch the live comment and verify `apros 0/0` + zero leaks.

## Step 4: Write Receipt
Write `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/QEC_TERWILLIGER_SHIP_AND_HF_RECEIPT.md` with exact live URLs, commit/revision SHAs, `apros 0/0` counts (staged + live), fresh-clone & HF re-download verification receipts, and B1 + hardening patch confirmation.
