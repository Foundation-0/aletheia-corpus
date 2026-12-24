Prepare, verify, and ship **Batch 1** of the **`Foundation-0/ground0` Theorem Accrual PR** (capturing newly merged, immutable-SHA Pure-`Init` Lean 4 `v4.36.0` `[]`-axiom studies across our public orgs that are NOT yet recorded in `ground0`).

Worktree CWD: `$HOME/.cache/aletheia-work/ground0_accrual`
Target repo: `Foundation-0/ground0`
Branch name: `feat/accrual-dec2026-batch1`

Strict `ground0` Provenance & Schema Rules (READ FIRST!):
1. Read `PRESERVATION_POLICY.md`, `.github/workflows/verify.yml`, `.github/workflows/verify-lean.yml`, and the last 2 entries of `PROVENANCE_MANIFEST.json` (plus the last merged PR `git show 5c05b8c --stat` / recent commits) to match `ground0`'s EXACT schema, package directory layout, manifest fields, `INDEX.md` format, `README.md` counters, and CI verification scripts!
2. **Immutable MERGED `main` Commits ONLY for Batch 1 (Zero Moving Branches!):**
   - Query recent merged Pure-`Init` Lean `v4.36.0` (`[]`-axiom) studies NOT YET in `PROVENANCE_MANIFEST.json` across `Foundation-0/{continuum,math0,aletheia,incentre-lattices,point-charges,quotient-lp,gfq-codes}` (check `gh pr list --state merged --limit 15` on `Foundation-0/continuum`, `Foundation-0/math0`, `Foundation-0/aletheia`, `Foundation-0/incentre-lattices` — e.g. `Foundation-0/continuum#78` `studies/cross-arch-gauge-intertwiner` `+136 []`, `Foundation-0/math0#127`, and any other newly merged `[]`-axiom Pure-`Init` Lean studies on `main`!).
   - Select a crisp, rock-solid **Batch 1 of 3 to 5 already-merged Pure-`Init` Lean `v4.36.0` packages** (so all Lean builds, `leanchecker --fresh`, and manifest checks finish cleanly within budget with ZERO timeouts!).
   - For EVERY included package:
     - Pin the EXACT 40-character merged `origin_commit_sha` on `main` (never a moving branch!), with real `author_date_utc`, `committer_date_utc`, `original_published_utc`, `origin_commit_url`, and `key_file_permalinks`!
     - Vendor the exact Pure-`Init` Lean package into `packages/<pkg-name>/`, add the domain summary markdown under the appropriate `01..11/` folder matching existing style, and update `PROVENANCE_MANIFEST.json`, `INDEX.md`, and `README.md` counts consistently!
     - Confirm `PRIV=0` (ZERO mention of any private repository!), ZERO internal IDs (`HWI-*`/`LPI-*`/`EXP-*`/`Track S*`/`SOP-*`/`CS-*`/`KG-*`), ZERO host paths, ZERO AI/vendor/CLI names or `Co-Authored-By`, author **Ahraz Arifuddin** in Raz's clear direct technical voice.
3. **Full Local Verification (MUST PASS 100% OF `ground0` CI!):**
   - Build EVERY newly added Lean package under `flock /tmp/lean_build.lock lake build` (`v4.36.0`, NO `-j 1`, zero warnings) AND run `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootMod>` -> `RC=0` and `[]` axioms (`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`)!
   - Run EVERY verification script invoked by `.github/workflows/verify.yml` and `.github/workflows/verify-lean.yml` (on the new packages and manifest/index integrity) -> MUST PASS with `0` errors!
   - Run `$HOME/.local/bin/aletheia audit-check` on each newly added package directory -> MUST `PASS`!
4. **Commit, Push & Open PR:**
   - Checkout branch `feat/accrual-dec2026-batch1`, commit cleanly, push (`git push -q -u origin feat/accrual-dec2026-batch1`), and open PR on `Foundation-0/ground0` with `gh pr create --body-file - <<'EOF'`.
5. **Write Receipt:**
   Write concise `<=15` line receipt to `$HOME/Projects/expedition/scratch/ground0_accrual_batch1_receipt.txt`:
   - `PR_URL=...`, `COMMIT_SHA=...`, `PACKAGES_ADDED=...`, `NEW_THMS_ADDED=... (all [])`, `TOTAL_PACKAGES=...`, `LEANCHECKER_FRESH=RC0`, `GROUND0_VERIFY_CI=PASS`, `AUDIT_CHECK=PASS`, `REMAINING_UNACCRUED_MERGED=...`.
