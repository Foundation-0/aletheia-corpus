# Ship Audited Higher-Distance & Qutrit QEC Exact-Certificate Suite to `Foundation-0/math0`

You are packaging and opening a clean, verified PR (NOT merged, NEVER push directly to `main`) to `Foundation-0/math0` for the independently audited 23-certificate higher-distance binary (`d=3,4,5`) and qutrit (`q=3, d=2,3,4`) quantum error-correcting code nonexistence suite.

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST and follow its prose/voice discipline strictly on EVERY markdown file (`README.md`, `REPORT.md`, `PRIOR_ART.md`, `REPRODUCE.md`, and the GitHub PR body).

## Source Inputs (READ-ONLY — do not modify)

- Candidate source: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus43_qec_higher_distance_sdp`
- Blinded audit verdict & hardening patch: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/qec_higher_distance_blinded_audit_r1`
  - Read `BLINDED_AUDIT_VERDICT.md` (especially `B1`–`B4` and `N1`–`N3`)
  - Inspect `candidate_hardening.patch` and `independent_audit_qec_hd.py`

## Hard Packaging & Audit-Fix Gates

1. **Staging Path & Branch:**
   - Clone `Foundation-0/math0` into `$HOME/.cache/pr_stage/math0-qec-higher-distance-sdp` (NEVER `/tmp`).
   - Create branch `feat/qec-higher-distance-exact-sdp` off `origin/main`.
   - Target directory inside the repo: `studies/qec-higher-distance-exact-sdp/`.

2. **Apply ALL Blinded-Audit Blockers (`B1`–`B4`) & Nits (`N1`–`N3`) Cleanly:**
   - **B1 (Conservative Novelty Accounting = `23 N0 / 0 N1 / 0 N2`):** Withdraw the two "first exact" `N1` claims on `((8,9,3))_2` and `((10,5,4))_2`. Cite Anglès Munné & Huber (arXiv:2603.19901, §§4.1–4.2 and Table 4.1) for their exact algebraic certificates (and note the published binary `n=11, d=3` upper bound of `42` alongside the historical LP bound `53`). Keep the honest scope: pure-rational zero-float representation, compact standalone stdlib verifier, attached exact LP-feasible separation witnesses, and first-principles GST/Terwilliger tensor proof (`independent_audit_qec_hd.py`). Update certificate tags/metadata, report, prior-art ledger, and generator together consistently!
   - **B2 & B3 (Hardened Verifier Binding & Strict Input Validation):** Apply the hardening fixes from `candidate_hardening.patch` so `verify_qec_higher_distance.py` binds the full release inventory, portfolio, controls, filenames, corollaries, novelty tags, and all 3 LP-feasible witnesses, rejects duplicate JSON keys, bare `NaN`/`Infinity`, Boolean indices, malformed matrix rows, and enforces exact single-G1-block structure. Verify that ALL `35/35` novel adversarial probes from the audit (`independent_audit_qec_hd.py`) are rejected AND all `301/301` candidate mutants are killed!
   - **B4 (Qualify Negative SDP Scan):** State clearly that the three LP-feasible boundary points (`((7,3,3))_2`, `((9,13,3))_2`, `((11,7,4))_2`) yielded inconclusive dual scans rather than proved primal SDP feasibility.
   - **N1–N3 (Fresh R4 Hashes, Accurate Citations, Self-Test Hygiene):** Fix MNH v2 Theorem 22 citation to Eq. 141 (Eq. 150 is appendix template), Huber–Grassl qutrit families to Table 2, fix the swapped author lists on `((9,12,3))` vs `((10,24,3))`, include the clean `independent_audit_qec_hd.py` zero-shared-code verifier inside the shipped study as an independent cross-check tool, regenerate clean `R4_PARITY.json` & `SHA256SUMS` (`LC_ALL=C`), and verify `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` stderr, byte-identical stdout) on `verify_qec_higher_distance.py`, `mutate_qec_higher_distance.py`, and `independent_audit_qec_hd.py`!

3. **Zero-Leak & `apros` Gates:**
   - **EXCLUDE:** `BRIEF_*`, `*.log`, `r4/` raw captures if redundant, `__pycache__/`, any binaries (`WEIGHTS=0`, total payload well under 2 MiB!).
   - **STRICTLY ZERO:** `OPUS-43`, `ASTRA-37`, `ASTRA-43`, `LPI-*`, `SOP-*`, `EXP-Q*`, `CS-*`, `AUDIT-*`, `KG-*`, `Track S*`, `opus43-sdp`, `/home/`, `/Users/`, em dashes (`—`), spaced en dashes (` – `), prose `@`-mentions, or model/vendor/CLI names anywhere in shipped files or PR body!
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `README.md`, `REPORT.md`, `PRIOR_ART.md`, `REPRODUCE.md`, and the staged PR body — ALL MUST pass `0/0`!
   - End the PR body with the exact final line:
     `Posted via an automated research workflow on behalf of ahrazzle.`

4. **Push, Open PR, Fresh-Clone Verify & Clean Up:**
   - Push `feat/qec-higher-distance-exact-sdp` and open PR against `main` via `gh pr create` (NEVER merge, NEVER push to `main`).
   - Re-fetch live PR body (`gh pr view <num> --json body --jq .body`), confirm byte-exact match & `apros 0/0`.
   - Clone a brand-new fresh verification copy at `$HOME/.cache/pr_stage/math0-qec-higher-distance-sdp-verify` at the pushed commit SHA, run `sha256sum -c --quiet SHA256SUMS`, `3x R4` on all verifiers/mutators (confirming identical stdout SHA-256s to staging), `apros 0/0`, and leak scan `0`.
   - Delete BOTH `$HOME/.cache/pr_stage/math0-qec-higher-distance-sdp` and `$HOME/.cache/pr_stage/math0-qec-higher-distance-sdp-verify` cleanly.

## Required Receipt

Write a compact receipt (`<= 80` lines, zero host paths) to:
`$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/MATH0_QEC_HIGHER_DISTANCE_SHIP_RECEIPT.md`
Include: live PR URL, branch, commit SHA, file count, total bytes, `23/23` certificates (`23 N0 / 0 N1 / 0 N2`), `B1`–`B4` + `N1`–`N3` checklist, `301/301` mutants + `35/35` adversarial probes rejected, `3x R4` stdout SHA-256s, `apros 0/0` staged & live, leak scan `0`, and cleanup confirmation.
