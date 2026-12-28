# Ship Audited FMM Exact Integrality Rigidity Study to `Foundation-0/math0`

**CRITICAL EXECUTION RULE:** NEVER call `self.wait`; run synchronous bash commands only.

## Source Package & Audit Remediation
- Source deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/`
- Blinded audit report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/BLINDED_AUDIT_PLAY2_FMM.md`

## Mandatory Pre-Ship Fix (Gate 2 R1 Blocker)
1. In the staged copy (AND in the source deliverable so local checksums stay clean):
   - Regenerate `results/prose.log` by running `verify_apros_gate.py --dupes --strict` on ONLY in-package markdown files (`README.md` and `RESULTS.md`, NEVER `../ASTRA_PLAY2_FMM_REPORT.md`!).
   - Verify `results/prose.log` has ZERO `../`, ZERO `ASTRA`, ZERO `PLAY2`, ZERO internal IDs.
   - Regenerate `SHA256SUMS` covering all 85 non-manifest files (sorted deterministically) and verify `sha256sum -c SHA256SUMS` returns `85/85 OK`.
   - Re-run the full Gate 2 leak/secret/host-path/internal-ID sweep across the entire package (`/home/`, `shahid`, `hf_`, `ghp_`, `sk-`, `AIza`, em dash, `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `GPU_STRIKE`, `LPI-`, `PLAY1`, `PLAY2`, `PLAY3`, `ASTRA`, `#45`, `sprint_dec24`, `expedition`, `open_frontier`) and confirm **0 hits**.
   - Re-run the package tests in all 3 Python R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `PYTHONDONTWRITEBYTECODE=1` and confirm 0 `__pycache__`/`.pyc` left behind.

## Target Repository & Branch Conventions (`Foundation-0/math0`)
2. Inspect `Foundation-0/math0` (use an isolated clone in `/tmp/ship_math0_fmm_rigidity/` or clean local checkout if clean, always starting from fresh `origin/main`!):
   - Check the existing top-level directory layout, `README.md` / index files, and `.github/workflows/` CI checks in `Foundation-0/math0` so your placement matches existing math studies cleanly and satisfies ALL CI checks (including any index/prose/checksum checks!).
   - Create branch `feat/fmm-integrality-rigidity` off `origin/main`.
   - Copy the remediated deliverable into the canonical study path in `Foundation-0/math0` (e.g., `studies/fmm-integrality-rigidity/` or matching the repo's exact convention — check recent merged study PRs in `Foundation-0/math0` via `git log -n 15 --stat` first!).
   - Update any required index file if `Foundation-0/math0` CI enforces an index check.
   - Ensure `git config user.name "shahid arifuddin"` and `git config user.email "shahid@askaconsult.com"`. ZERO `Co-Authored-By` trailers!
   - Commit cleanly, push branch to `origin`, and open a ready PR on `Foundation-0/math0` using `gh pr create`.
   - Before opening the PR, write the PR body to a temp file and verify it passes `python3 -I -B $HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` with `0` failures and `0` warnings! (Raz's voice, British or clean direct prose, zero em dashes, zero internal IDs, honest scope about the 58 upstream oblique records).
3. **CI + CodeQL Verification:**
   - Poll `gh pr checks <PR_NUMBER> --repo Foundation-0/math0` (via synchronous short loops `sleep 15`, max 6 min — NEVER `self.wait`) until ALL CI checks and CodeQL finish and pass green. If any CI check fails, diagnose, fix cleanly, push, and re-verify until 100% green.
   - Clean up `/tmp/ship_math0_fmm_rigidity/` after confirming PR checks are green.
4. **Receipt:**
   - Write a concise ship receipt (`<= 35` lines) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/NANO_SHIP_PLAY2_FMM_RECEIPT.md`
   - Include: PR URL, branch, head commit SHA, target path in `math0`, `85/85 SHA256SUMS` proof, Gate 2 leak sweep `0` hits proof, `apros 0/0` proof, and exact CI check pass list.
