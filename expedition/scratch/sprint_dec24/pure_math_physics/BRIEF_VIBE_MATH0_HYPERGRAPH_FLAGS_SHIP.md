# Ship Audited & Hardened Hypergraph Turán & K4 Ramsey Flag Algebra Suite to `Foundation-0/math0`

## Context
Ship our independently cross-family audited **16-certificate exact-rational Hypergraph Turán & $K_4$ Ramsey Flag Algebra suite** (`6,584` admissible classes, `122/122` PSD matrices, `3,191` pos / `42` zero / `0` neg pivots, `6` sharp bounds confirmed, `16 N0 / 0 N1 / 0 N2`, `0` runtime floats) to a new PR in `Foundation-0/math0` under:
`studies/hypergraph-turan-ramsey-flags/`

Source candidate directory:
`SRC=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus46_hypergraph_turan_flag_algebras`

Blinded audit hardening artifacts:
`AUDIT=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hypergraph_flags_blinded_audit_r1`
- `candidate_hardening.patch` (fixes all `B1`–`B3` and `N1`–`N4` findings, raising adversarial catch rate from `73/90` to `90/90`)
- `independent_audit_hypergraph_flags.py` (zero-shared-code independent verifier, `0` floats, no model-count cutoff)
- `adversarial_probe_hypergraph_flags.py` (`90` adversarial probe suite)
- `BLINDED_AUDIT_VERDICT.md` (reference only — DO NOT commit verbatim internal paths or audit codenames!)

Staging directory (NEVER `/tmp`! Delete post-verification!):
`STAGE=[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0-hypergraph-flags-ship`

Receipt output path:
`RECEIPT=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/MATH0_HYPERGRAPH_FLAGS_SHIP_RECEIPT.md`

Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`.

## Mandatory Skill First
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first. Every committed markdown file (`README.md`, `REPORT.md`, `PRIOR_ART.md`, `REPRODUCE.md`) AND the PR body (both staged AND live re-fetched via `gh pr view`) MUST pass `verify_apros_gate.py --dupes --strict` with **0 failures, 0 warnings**!
- ZERO em dashes (`—`), ZERO en dashes (`–`), ZERO `@`-mentions, ZERO `/home/<user>` host paths, ZERO internal IDs (`ASTRA-*`/`OPUS-*`/`LPI-*`/`SOP-*`/`CS-*`/`EXP-Q*`/`Track S*`), ZERO model/vendor/CLI names (use `\b` word boundaries when scanning), ZERO bare `assert`s in Python, `WEIGHTS=0`, `0` `__pycache__`.
- End the PR body with the exact line:
  `Posted via an automated research workflow on behalf of ahrazzle.`

## Step-by-Step Execution
1. **Stage Clean Branch in `Foundation-0/math0`:**
   - Shallow-clone `Foundation-0/math0` into `$STAGE`, create branch `feat/hypergraph-turan-ramsey-flags` off `origin/main`.
   - Create `studies/hypergraph-turan-ramsey-flags/` and copy the release files from `$SRC` (`certificates/`, `generate_hypergraph_flags.py`, `verify_hypergraph_flags.py`, `independent_recheck.py`, `mutate_hypergraph_flags.py`, `run_r4.sh`, `PRIOR_ART_HYPERGRAPH_FLAGS.md`, `verification_report.json`, `independent_recheck_report.json`, `mutation_report.json`, `R4.json` — EXCLUDE any `BRIEF_*`, `*.log`, `*.pyc`, `__pycache__`).
2. **Apply `$AUDIT/candidate_hardening.patch` Cleanly:**
   - Inspect `$AUDIT/candidate_hardening.patch` carefully and apply it cleanly inside `studies/hypergraph-turan-ramsey-flags/` (`patch -p1` or `git apply`, checking strip level!). Verify EVERY audit fix landed:
     - `B1`: `re.fullmatch` rejecting trailing newline / `"-0\n"` in rational strings & IDs
     - `B2`: statement/inventory binding on the 16 reserved IDs + non-empty directory enforcement
     - `B3`: `independent_recheck.py` closes all files cleanly (`0` `ResourceWarning`s under `-W error`) and `run_r4.sh` covers all scripts cleanly with proper error checks
     - `N1`–`N4`: strict prose/surrogate/decimal-limit guards, explicit coverage labels, corrected bound descriptions & literature distinctions (`16 N0 / 0 N1 / 0 N2`).
   - Also ship clean, leak-free copies of `$AUDIT/independent_audit_hypergraph_flags.py` and `$AUDIT/adversarial_probe_hypergraph_flags.py` inside `studies/hypergraph-turan-ramsey-flags/` (scrubbing any hardcoded snapshot paths so they default to the study directory itself and pass `0` host-path leaks!).
   - Note: check `PRIOR_ART_HYPERGRAPH_FLAGS.md` -> rename cleanly to `PRIOR_ART.md` (if patch/script references `PRIOR_ART_HYPERGRAPH_FLAGS.md`, keep filename consistent with `verify_hypergraph_flags.py` / `run_r4.sh` so nothing breaks!) and write clean, concise, `apros 0/0`-passing `README.md`, `REPORT.md`, and `REPRODUCE.md` (synthesizing the 16-cert table, exact bounds, `6` sharp bounds, `6,584` classes, `122/122` PSD blocks, `3,191` pos / `42` zero / `0` neg pivots, `0` floats, `90/90` adversarial probe rejection, `259/259` mutations, and `16 N0` honest scope).
3. **Verify Everything After Patching (Check Timing!):**
   - Regenerate fresh reports (`verification_report.json`, `independent_recheck_report.json`, `mutation_report.json`, `R4.json`) by running the patched scripts cleanly:
     - `python3 -I -B verify_hypergraph_flags.py` (all 16 PASS, `0` stderr)
     - `python3 -I -B independent_recheck.py` (exit 0, `0` stderr under `-I -B -W error`!)
     - `python3 -I -B mutate_hypergraph_flags.py` (`259/259` killed, `0` survivors)
     - `python3 -I -B adversarial_probe_hypergraph_flags.py` (`90/90` rejected cleanly!)
     - `python3 -I -B independent_audit_hypergraph_flags.py` (confirm full `6,584` classes & `122/122` PSD PASS — check runtime; run `3x R4` on `verify_hypergraph_flags.py`, `independent_recheck.py`, `mutate_hypergraph_flags.py`, and `independent_audit_hypergraph_flags.py` if `< 45s` per pass, otherwise single-pass + `3x R4` on the fast suite and record exact timings!).
   - Regenerate deterministic `LC_ALL=C` `SHA256SUMS` covering all committed files in `studies/hypergraph-turan-ramsey-flags/` (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits `0`.
   - Verify total committed payload `< 2 MiB`, `WEIGHTS=0`, `0` leaks across ALL committed files (including certificate JSONs!), and `verify_apros_gate.py --dupes --strict` **`0/0`** on EVERY `.md` file!
4. **Commit, Push, Open PR, and Fresh-Clone Verify:**
   - Commit cleanly on `feat/hypergraph-turan-ramsey-flags`, push to `origin`, and open PR against `Foundation-0/math0` `main` using an `apros 0/0`-verified PR body (ending with `Posted via an automated research workflow on behalf of ahrazzle.`).
   - Re-fetch the LIVE PR body via `gh pr view`, verify `verify_apros_gate.py --dupes --strict` **`0/0`** and `0` leaks LIVE.
   - Fresh shallow clone at the pushed HEAD SHA into `$STAGE-fresh`: run `sha256sum -c SHA256SUMS`, `3x R4` on `verify_hypergraph_flags.py` and `independent_recheck.py`, plus `mutate_hypergraph_flags.py` and `adversarial_probe_hypergraph_flags.py` (`90/90`), confirming exit `0`, `0` stderr, and byte-identical digests.
5. **Cleanup & Write Receipt:**
   - Delete `$STAGE` and `$STAGE-fresh` and verify both are absent.
   - Write `$RECEIPT` with live PR URL, branch, HEAD SHA, file count & size, audit-fix checklist (`B1`–`B3`, `N1`–`N4`), fresh-clone `SHA256SUMS` + `3x R4` + `259/259` mutations + `90/90` adversarial probes + `6,584`-class independent audit receipts, staged & live `apros 0/0` receipts, `0` leaks table, and cleanup confirmation.
