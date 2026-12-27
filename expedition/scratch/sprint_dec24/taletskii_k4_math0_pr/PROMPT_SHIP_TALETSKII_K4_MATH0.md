# Ship Verified `N2` Taletskii `k = 4` Connected Potential Disproof PR to `Foundation-0/math0`

The Taletskii `k = 4` package in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_taletskii_full_k4_attack/` passed its independent read-only R2 cross-family audit (`BLINDED_AUDIT_R2.md`) with **0 critical, 0 major**, and **2 tiny minor wording items** (`D6` residual and `R2-N1`, lines 555–620 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/taletskii_k4_blinded_audit/BLINDED_AUDIT_R2.md` — "Neither defect affects a theorem, numerical certificate, or verifier result").

## Step 1: Close the 2 Tiny Minor Wording Items & Re-Verify `3× R4`
1. Read lines 555–625 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/taletskii_k4_blinded_audit/BLINDED_AUDIT_R2.md`.
2. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_taletskii_full_k4_attack/`, fix BOTH tiny minor wording items (`D6` residual + `R2-N1`) cleanly without altering any proved theorem, numerical certificate, or verifier logic (if `verify_taletskii_k4_full.py` parses `FINDINGS.md` or `PROOF_FULL_K4_TALETSKII.md`, make sure it still passes 100%!).
3. Re-run `verify_taletskii_k4_full.py` in all 3 R4 modes (`PYTHONDONTWRITEBYTECODE=1`):
   - `python3 -I -B verify_taletskii_k4_full.py`
   - `python3 -I -O -B verify_taletskii_k4_full.py`
   - `python3 -I -B -W error verify_taletskii_k4_full.py`
   Verify exit 0, empty stderr, zero bare `assert`s, identical stdout SHA-256 across all 3 modes (update `FINDINGS.md` if stdout SHA-256 changed, then re-run all 3 modes to confirm match!).
4. Regenerate `SHA256SUMS` covering `FINDINGS.md`, `PROOF_FULL_K4_TALETSKII.md`, `verify_taletskii_k4_full.py` and confirm `sha256sum -c SHA256SUMS` passes 100%.

## Step 2: Prepare & Push Clean PR to `Foundation-0/math0`
1. Work inside a fresh clone at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/taletskii_k4_math0_pr/math0/`.
2. Check existing PRs (`gh pr list --repo Foundation-0/math0 --state open --limit 30`) and `main` directory layout (`ls`) so our new folder name (`taletskii_k4_potential_refutation/`) has ZERO collision with any existing file/folder or open PR (`#352`, `#354`, `#355`, `#356`, `#361`).
3. Create branch `taletskii-k4-connected-potential-refutation` from `origin/main` and copy:
   - `taletskii_k4_potential_refutation/FINDINGS.md`
   - `taletskii_k4_potential_refutation/PROOF_FULL_K4_TALETSKII.md`
   - `taletskii_k4_potential_refutation/verify_taletskii_k4_full.py`
   - `taletskii_k4_potential_refutation/SHA256SUMS`
   - Plus a crisp, self-contained `taletskii_k4_potential_refutation/README.md` (with exact reproduction command, honest novelty/scope framing distinguishing $\Phi \le 1$ connected refutation from the still-open connected $D_4 \le i$ at $S \le 0$, and proper attribution to Taletskii and M. A. Jalil). Include `README.md` in `SHA256SUMS` too (or verify `sha256sum -c SHA256SUMS` inside `taletskii_k4_potential_refutation/` cleanly!).
4. Run strict hygiene checks inside `taletskii_k4_potential_refutation/`:
   - `sha256sum -c SHA256SUMS` PASS
   - `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) PASS with identical stdout SHA-256
   - ZERO `/home/` host paths, ZERO secrets, ZERO `__pycache__`, ZERO vendor/model/CLI names, ZERO internal workflow IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`).
5. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md` if needed).
   - Gate `taletskii_k4_potential_refutation/README.md` AND the PR body draft through:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict`
     until BOTH return `0 failure(s), 0 warning(s)`!
   - Include `> Automated posting by agentic team with human oversight.` ONCE at the bottom of the PR body.
6. Commit cleanly, push branch to `origin`, open PR against `Foundation-0/math0` `main` via `gh pr create --repo Foundation-0/math0 ...`.
7. Read back the LIVE PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body` and run `verify_apros_gate.py --dupes --strict` on the live read-back (`0/0` PASS!).

## Step 3: Write Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/taletskii_k4_math0_pr/PR_RECEIPT.md` (`<=25` lines) with:
- Live PR URL and commit SHA
- Exact fixes applied for `D6` residual + `R2-N1`
- `3× R4` stdout SHA-256 and `SHA256SUMS` count
- Live `apros` `0/0` status for both `README.md` and live PR body.
