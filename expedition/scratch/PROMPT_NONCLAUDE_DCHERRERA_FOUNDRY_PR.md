Prepare and ship our FIRST signed-CLA + DCO contributor PR to `dcherrera/Foundry` (100% NON-CLAUDE `H4`-compliant!).

STRICT RULES & LEGAL/CLA COMPLIANCE:
1. PI explicitly authorized signing the `dcherrera/Foundry` Individual CLA (`.cla/signatures.md`) and DCO (`git commit -s`) under **Ahraz Arifuddin** (`git-email: shahid@askaconsult.com`, `forge-username: ahrazzle`).
2. NEVER copy ANY AGPL code from `dcherrera/Foundry` outside this worktree! All edits stay strictly inside `$HOME/.cache/aletheia-work/dcherrera_foundry_pr1` and are pushed to our fork `https://github.com/ahrazzle/Foundry.git` (run `gh repo fork dcherrera/Foundry --clone=false || true` first if needed).
3. AVOID OVERLAP WITH OPEN PRs! Open PRs on `dcherrera/Foundry` are `#49` (`ingot-encoder-speed`), `#40` (`ingottt-p2-probe`), `#27` (`k80-decode-split-bench`). Check `git log -n 10 --oneline` and DO NOT rewrite the hot SME2/blocked encoder touched by PR #49!
4. Read `CONTRIBUTING.md`, `CLA.md`, `.cla/signatures.md`, `.github/workflows/contributions.yml`, `scripts/check-dco.sh`, `scripts/check-cla.sh`, and any file-header check script FIRST so EVERY CI check in `contributions.yml` passes 100% locally BEFORE pushing!
5. Inspect our prior verified audit findings in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/dcherrera_ingot_bep52_receipt.txt` & `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/dcherrera_ingot_bep52_audit/DCHERRERA_ORACLES_CERT.json` AND inspect the real Ingot v7 spec/docs/tests in `dcherrera/Foundry`:
   - Deliver a crisp, zero-conflict, high-value contribution: a **standalone exact-rational (`fractions.Fraction`, 0 floats, 0 bare `assert`s) Ingot v7 conformance test / invariant verifier** (in the repo's own test directory & language/style, matching file license headers!) PLUS clear spec/doc clarification of the verified edge-case invariants:
     (a) BF16→FP16 scale-table exact reachability (`4,352 / 65,536` reachable scales; `28,288` non-injective `amax` collisions: `13,442` Inf, `1,407` subnormal, `13,950` zero),
     (b) `given_direct` vs `given_shift` exact equivalence including the `27` edge-scale equal-scale `-128` clamp passthrough cases,
     (c) concrete minimal `fit_fail_collapse` (`0x4b000001`) and `rebuild_none` boundary regression vectors!
   - Double-check EVERY single number and symbol name directly against `dcherrera/Foundry`'s real source code on `main`!
6. Append Ahraz Arifuddin's CLA signature entry to `.cla/signatures.md` matching `.github/workflows/contributions.yml` & `./scripts/check-cla.sh` (`RC=0`):
   ```yaml
   - name: Ahraz Arifuddin
     git-email: shahid@askaconsult.com
     forge-username: ahrazzle
     commit-name: Ahraz Arifuddin
     date: 2026-12-16
     agreement: ICLA v1.0
     statement: I have read the Foundry ICLA and I agree to it.
   ```
7. Run the repo's relevant tests + our new conformance test (`3x -I` if Python!) + `./scripts/check-dco.sh` + `./scripts/check-cla.sh` + file-header checks!
   - Commit with `git config user.name "Ahraz Arifuddin"`, `git config user.email "shahid@askaconsult.com"`, `git commit -s`.
   - ZERO internal IDs, ZERO host paths, ZERO AI/model/vendor mentions, ZERO `Co-Authored-By` trailers!
8. Push branch `test/ingot-v7-exact-conformance` to `fork` and open PR against `dcherrera/Foundry` `main` using `gh pr create --repo dcherrera/Foundry --head ahrazzle:test/ingot-v7-exact-conformance --base main --title "..." --body-file - <<'EOF'` in Raz's direct, concise technical voice (`apros`).
9. Write compact receipt (`<= 15` lines, ZERO host paths) to `$HOME/Projects/expedition/scratch/dcherrera_foundry_pr1_receipt.txt`:
   `PR_URL=...`, `COMMIT_SHA=...`, `TESTS_PASS=...`, `DCO_CHECK=PASS`, `CLA_CHECK=PASS`, `HEADER_CHECK=...`, `SUMMARY=...`, `VERDICT=PASS`.
