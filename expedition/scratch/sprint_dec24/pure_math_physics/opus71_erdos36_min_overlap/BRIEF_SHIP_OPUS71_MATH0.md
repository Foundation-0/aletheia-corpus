# Ship Brief: Clean-Room Erdős Problem #36 Minimum Overlap Study -> `Foundation-0/math0`

**Mission:** Fold the two exact reviewer-supplied diagnostic-helper regression checks and two named mutations (`202 -> 204` mutants) into the clean-room Erdős Problem #36 bundle, seal a clean public study folder `studies/erdos36-minimum-overlap-structure/` with zero internal identifiers or model/CLI references, verify full R4 replay and `apros` compliance, and ship a single branch-protected PR to **`Foundation-0/math0`**.

**Hard Rules:**
- **1 PR ONLY**, targeted to `Foundation-0/math0` (default branch `main`).
- **Certificate immutability:** `erdos36_certificates.json` MUST remain **byte-identical** (`sha256 = 84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401`). Do NOT alter a single byte of `erdos36_certificates.json`.
- **Clean-room & zero-leak hygiene (`SOP-11b`, `SOP-24`):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` BEFORE drafting/revising PR prose or public docs (`README.md`, `STUDY_REPORT.md`, `MANUSCRIPT.md`, PR title/body).
  - ZERO internal IDs (`OPUS-71`, `OPUS71`, `LPI-*`, `SOP-*`, `EXP-*`, `AUDIT-*`, `P1-21..24`, `P2-*`, `CS-*`, `K-*`, `R4_RECEIPT` is fine as a verification receipt filename, OR keep `R4_RECEIPT.json` — check `verify_apros_gate.py`!).
  - ZERO model/vendor/CLI/harness names (no Claude, Opus, Codex, Astra, Gemini, Mistral, Vibe, Antigravity, etc.).
  - ZERO `/home/<user>` paths, zero secrets, zero em/en dashes (`—`, `–`), zero `@`-mentions in prose.
  - End the GitHub PR body with the exact standalone final line: `Posted via an automated research workflow on behalf of ahrazzle.`
- **Zero bytecode:** Always run Python with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B`. Verify `PYCACHE=0` (`find . -name __pycache__ -o -name "*.pyc" | wc -l` == `0`) both in source dir and in staged PR repo and fresh shallow clone.
- **Staging hygiene:** Stage ONLY in `$HOME/.cache/pr_stage/erdos36_math0_ship/` and DELETE that directory cleanly at the end, printing `STAGING_OPUS71_DELETED_OK`.

## Step 1 — Fold the 2 Exact Diagnostic-Helper Checks + 2 Mutants in Source Dir
Source directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus71_erdos36_min_overlap`

Read lines 1–35 of `AUDIT_OPUS71E_DELTA3_VERDICT.md` in that directory for the exact two diagnostic-helper cases confirmed by the independent review:
1. **Simultaneous opposite-sign cosine+sine charge test in `verify_erdos36.py`:**
   - In the analytic lower-bound check group (`bath_floor_exact`), add the exact case where `ms = S = [2]`, `lam = -2**30`, `g = [0, -(2**30), 2**30]` (so `lam - Phi = cos(pi x) - sin(pi x) - 1`, positive on `(-1/2, 0)`, midpoints selecting cells `64..127`), verifying exact return `A - Fraction(1, 2) - 128 * delta` where `A = Fraction(2**101, I)` and `delta = Fraction(1, 2**86)` (exact positive-part integral `2/pi - 1/2`, strictly bracketed above the returned floor).
   - Add the corresponding named mutation in `mutate_erdos36.py` (mutant 203): at the charge generator in `bath_floor_exact`, append `if a + b` after `zip(cosines, sines, strict=True)` so opposite nonzero coefficients get zero charge; verify this mutant fails ONLY the intended analytic-check group.
2. **Simultaneous nonzero `(t, c)` opposite-sign allowance test in `verify_erdos36.py`:**
   - In the hand allowance check group (`allowance_exact`), add the exact case `g = 0`, `w = 1`, `c = Fraction(1, 2)`, `t = Fraction(-1, 2)`, `eps = Fraction(1, 2**80)` verifying exact allowance `2 * eps + eps * eps` (corresponding to `(1 + eps)**2 - 1`).
   - Add the corresponding named mutation in `mutate_erdos36.py` (mutant 204): insert `c = -c` immediately inside the allowance loop; verify this mutant fails ONLY the intended hand-allowance check group.
3. Verify the updated `verify_erdos36.py`, `mutate_erdos36.py`, and `run_r4.py` (and update any exact mutant count `202 -> 204` in `MANUSCRIPT.md` and `OPUS71_ERDOS36_REPORT.md` if referenced) by running:
   ```bash
   cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus71_erdos36_min_overlap
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
   sha256sum -c SHA256SUMS.txt
   ```
   Confirm:
   - `erdos36_certificates.json` SHA-256 is STILL `84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401`!
   - `204` mutants killed (`0` survivors, `0` misattributions), `3` modes (`-I -B`, `-I -O -B`, `-I -B -W error`), `7/7 SHA OK`, `PYCACHE=0`.

## Step 2 — Stage Public Folder in `Foundation-0/math0`
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/erdos36_math0_ship/repo` and create branch `feat/erdos36-minimum-overlap-structure`.
2. Inspect `studies/` layout and top-level conventions of `Foundation-0/math0` so our new directory `studies/erdos36-minimum-overlap-structure/` matches the repo style cleanly.
3. Copy the 7 canonical bundle files into `studies/erdos36-minimum-overlap-structure/`, renaming `OPUS71_ERDOS36_REPORT.md` -> `STUDY_REPORT.md` (and updating the filename reference inside `run_r4.py` cleanly so `--write --jobs 2` / `--check --jobs 2` regenerates `R4_RECEIPT.json` and `SHA256SUMS.txt` against `STUDY_REPORT.md` with **zero** `OPUS71` / internal-ID strings anywhere in the PR!).
4. Add a concise, technical `studies/erdos36-minimum-overlap-structure/README.md` (in Raz's voice per `apros`, explaining the clean-room study, the 7 exact-rational theorems, how to run `verify_erdos36.py`, `mutate_erdos36.py`, and `run_r4.py --check --jobs 2`, and cross-referencing `Foundation-0/math0` `#54`, `#527`, and `#531` by plain issue/PR context).
5. Scrub every file in `studies/erdos36-minimum-overlap-structure/` of any internal codenames (`OPUS-71`, `LPI-*`, `P1-*`, `P2-*`, model/CLI names, `[REDACTED_SECRET:unix_home_path]`, em/en dashes) while preserving ALL mathematical statements, exact fractions, certificates, and verification hashes verbatim!
6. Run in `studies/erdos36-minimum-overlap-structure/`:
   ```bash
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
   sha256sum -c SHA256SUMS.txt
   ```
   Confirm `erdos36_certificates.json` SHA-256 is STILL `84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401`, `204` mutants killed, `100%` manifest checks OK, `PYCACHE=0`.

## Step 3 — `apros` Strict Gate (Staged & Live) + PR Creation
1. Draft the PR body to `/tmp/erdos36_pr_body.md` (or inside the staging parent, deleted after). Include:
   - Exact mathematical summary of the 7 proved results (`mu` structural decomposition, exact rational upper/lower bounds, step-function certificates, discrete-to-continuous sharpness, zero-shared-code exact arithmetic).
   - Cross-links to related `Foundation-0/math0` threads (`#54`, `#527`, `#531`) where relevant.
   - Exact replay command and observed counts (`106` checks, `204` mutants killed, `3` Python flags modes, `erdos36_certificates.json` SHA-256).
   - Final standalone line: `Posted via an automated research workflow on behalf of ahrazzle.`
2. Run the `apros` gate on EVERY public prose file (`README.md`, `STUDY_REPORT.md`, `MANUSCRIPT.md`, and the PR body file):
   ```bash
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <files...>
   ```
   Fix ALL reported violations until exit code is `0` (`0/0` failures).
3. Verify zero leaks via `rg` across the staged directory (`shahid`, `/home/`, `OPUS`, `ASTRA`, `LPI-`, `SOP-`, `EXP-`, `AUDIT-`, `claude`, `codex`, `gemini`, `mistral`, `vibe`, `—`, `–`, `@[a-z]`).
4. Commit cleanly, push branch `feat/erdos36-minimum-overlap-structure` to `origin`, and open the PR on `Foundation-0/math0` via `gh pr create`.
5. Run the `apros` gate on the **LIVE** PR body fetched via `gh pr view <num> --repo Foundation-0/math0 --json body -q .body` (`0/0` strict PASS).
6. Poll PR checks (`gh pr checks <num> --repo Foundation-0/math0 --watch` or bounded check) until CI is GREEN (or confirm no failing checks if repo has no workflows).
7. Perform a **fresh shallow clone** of the pushed branch in `$HOME/.cache/pr_stage/erdos36_math0_ship/fresh_verify/`, run `sha256sum -c SHA256SUMS.txt` and `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`, and confirm `PYCACHE=0` and byte-identical `erdos36_certificates.json`.

## Step 4 — Clean Up & Write Receipt
1. Delete `$HOME/.cache/pr_stage/erdos36_math0_ship` completely, verify `test ! -e "$HOME/.cache/pr_stage/erdos36_math0_ship"`, and print `STAGING_OPUS71_DELETED_OK`.
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus71_erdos36_min_overlap/SHIP_OPUS71_MATH0_RECEIPT.md` containing:
   - Live PR URL, PR number, branch name, head commit SHA
   - CI check status
   - Exact `erdos36_certificates.json` SHA-256 (`84a6e2f5...`), updated source `R4_RECEIPT.json` SHA-256, and PR-tree `SHA256SUMS.txt` SHA-256
   - Exact fresh-clone R4 replay output (`106` checks, `204` mutants killed, `PYCACHE=0`)
   - Exact `verify_apros_gate.py --dupes --strict` results (staged & live `0/0`)
   - `STAGING_OPUS71_DELETED_OK` confirmation.
