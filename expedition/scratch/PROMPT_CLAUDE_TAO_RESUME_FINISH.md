ALETHEIA-SCOPE: systems

# Resume & Finish: Cross-Family Audit, SOP-27 Peel, and PR Upgrades for Tao ISP Beyond-Companion Shielding

You are resuming and cleanly finishing a pure-mathematics verification, formalization-prep, and GitHub PR upgrade task whose previous run timed out right as it finished reading, verifying, and checking out the PR branches. All prior audit findings have been preserved so you do NOT need to re-derive from scratch.

## Preserved Context (Read First — Fast Start!)
1. Prior audit notes from the previous run: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_tao_beyond_companion/CLAUDE_AUDIT_NOTES_58490.md`
2. Original study files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_tao_beyond_companion/`:
   - `REPORT_TAO_BEYOND_COMPANION.md`
   - `verify_tao_beyond_companion.py`
   - `TAO_BEYOND_COMPANION_CERT.json`
3. Already-cloned temporary worktrees (inspect their git status/branch before reusing or refreshing):
   - `$HOME/.cache/aletheia-work/math0_tao_pr135_upgrade` (target: `Foundation-0/math0#135`)
   - `$HOME/.cache/aletheia-work/qlb_tao_pr18_upgrade` (target: `Foundation-0/quotient-lp-bounds#18`)
4. Writing voice (`apros`) for all public GitHub prose:
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md`

## Exact Tasks to Complete (Time-Boxed & Direct)

1. **Resolve the Definition 14.3 "Strong Pair" Index Check (Honest Exact Audit):**
   - In the previous run you flagged that Tao's Definition 14.3 ("strong pair") index test in `REPORT_TAO_BEYOND_COMPANION.md` / `verify_tao_beyond_companion.py` might be off by one.
   - Verify Definition 14.3 against Tao's exact paper source (already inspected in the prior run, or in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` if present) with an exact-$\mathbb{Q}$ check.
   - If the original `MIN_D = 11` strong-pair figure had an index mismatch, compute and certify the **exact corrected value** honestly! If it holds under exact Definition 14.3, prove why explicitly.
2. **Certify the $d = 9$ Bracket & Complete `L0 -> L5` + `U-1..U-5` Standalone Verifier:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_tao_beyond_companion/verify_tao_autopeel_crossfamily.py` (`0` bare `assert`s, exact `fractions.Fraction` / integer arithmetic, emitting `TAO_AUTOPEEL_CROSSFAMILY_CERT.json` with SHA-256).
   - Certify:
     - Independent cross-check of Targets 1–3 (`(D-2)/r^M -> 2/4^M`, fixed-link `c > 2/(3M)`, `d=6` strict norm `MIN_D = 13` / corrected strong pair / `8` core / `38` closed disk, odd-dimension `D^*(3,5,7) = (12, 38, 146)` below `1/2` and `(10, 38, 146)` at `1/2`),
     - The new **`d = 9` exact bracket `554 <= D*(9) <= 558`** at $\varepsilon = 1/2$ (and whether $554$, $556$, or $558$ is attainable if quick to verify!),
     - One structural neighbor check from `U-1..U-5` (e.g., whether the quadratic-to-quartic jump $10, 38, 146, [554..558]$ tracks $4^k$ asymptotic ratio or an exact closed form).
   - Run ALL THREE `3× -I` invocations (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) AND `$HOME/.local/bin/aletheia audit-check`.
3. **Write Standalone `SOP27_WHY_PEEL_TAO_BEYOND_COMPANION.md` & Clear `K-15`:**
   - Save `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_tao_beyond_companion/SOP27_WHY_PEEL_TAO_BEYOND_COMPANION.md` (`L0 -> L5` recursive Why-Peel to spectral/analytic bedrock, `U-1..U-5` neighbors, exact Definition 14.3 audit verdict, $d = 9$ bracket, process meta-reflection).
   - Run `$HOME/.local/bin/aletheia audit-check` on it.
   - Clear `K-15`:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py" --mark-peeled frontier_tao_beyond_companion`
4. **Fast-Forward Push Upgrades to `Foundation-0/math0#135` and `Foundation-0/quotient-lp-bounds#18`:**
   - Public-hygiene rules (STRICT): **ZERO** internal IDs (`LPI-*`, `SOP-*`, `K-*`, `EXP-*`, `Track S*`, `CS-*`), **ZERO** `[REDACTED_SECRET:unix_home_path]` host paths, **ZERO** AI vendor names, **ZERO** `Co-Authored-By` trailers; use `apros` voice and `gh ... --body-file - <<'EOF'`.
   - In `Foundation-0/math0#135` (worktree `$HOME/.cache/aletheia-work/math0_tao_pr135_upgrade`):
     - Add the beyond-companion study (corrected per your Definition 14.3 audit!), cross-family verifier, cert, and analysis note cleanly under the PR's study folder, update `SHA256SUMS` (`sha256sum -c SHA256SUMS`), run `3× -I` and `aletheia audit-check`, push fast-forward to PR `#135`'s branch, and post a crisp `apros` update comment on `Foundation-0/math0#135` and Breakthrough Tracker `#54`.
   - In `Foundation-0/quotient-lp-bounds#18` (worktree `$HOME/.cache/aletheia-work/qlb_tao_pr18_upgrade`):
     - Update `FUTURE_BACK_UNLOCKS.md` with the verified Tao beyond-companion + `d=9` bracket + Definition 14.3 findings in `apros` voice, run `aletheia audit-check`, push fast-forward to PR `#18`'s branch, and post a crisp update comment on PR `#18`.
   - **Clean up BOTH worktrees:** `rm -rf "$HOME/.cache/aletheia-work/math0_tao_pr135_upgrade" "$HOME/.cache/aletheia-work/qlb_tao_pr18_upgrade"`.
5. **Write Receipt:**
   - Save `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tao_autopeel_and_upgrade_receipt.txt` (`<=35` lines) with: Definition 14.3 verdict, `d=9` bracket, `VERIFY_3X_I=PASS`, `CERT_SHA256`, `AUDIT_CHECK=PASS`, pushed commit SHAs on `math0#135` and `quotient-lp-bounds#18`, `K-15` cleared, and `CLEANUP_OK`.
