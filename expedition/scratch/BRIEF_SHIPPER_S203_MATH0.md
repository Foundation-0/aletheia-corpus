# Ship `Track S203` (`PASS 0H`, `35/35` Pure-`Init` Zero-Axiom Lean `4.36.0` Theorems) PR to `Foundation-0/math0` (`shipper-s203-math0`)

## Mission (`SOP-14` + `SOP-15`, CPU-Only, ZERO GPU/PyTorch/Claude)
Promote our 2-CLI non-Claude R2-audited (`PASS | 0H/5M/7L`, `AUDIT-S203-PETERSEN-LEAN-R2.md` `3eaaa2c6...`) `35/35` zero-axiom pure-`Init` Lean `4.36.0` theorems & pure-$\mathbb{Q}$ exact verifier from `$HOME/Projects/expedition/track-s203-petersen-lean/` into a clean public PR on **`Foundation-0/math0`**!

## Strict Pre-Flight Checks
1. Verify `gh repo view Foundation-0/math0 --json isPrivate,defaultBranchRef` (`isPrivate == false`!), enumerate existing branches & open PRs (`SOP-9`), and check `gh api repos/Foundation-0/math0/code-scanning/default-setup --jq .state 2>/dev/null` (if `"configured"`, do NOT add duplicate `codeql.yml`!).
2. Clone fresh into `$HOME/Projects/expedition/scratch/pr_math0_s203` (delete cleanly after PR + CI GREEN; ZERO `.lake/` build artifacts committed!).
3. Match the clean study layout of `Foundation-0/math0#53` (merged `29655494` — inspect existing repo layout cleanly in `<= 40L` slices) and add a self-contained study directory (e.g., `studies/petersen-snark-unit-dials-had163/` with `PetersenAndDials.lean`, `VerifyAxioms.lean`, `lakefile.toml`/`lean-toolchain`, `verify_petersen_dials_exact.py`, `README.md`, and dedicated GitHub Actions CI workflow compiling Lean `4.36.0` + `leanchecker --fresh` + `VerifyAxioms.lean` + `3x -I` Python `--check` & `--test`!).
   - Cleanly scrub ALL internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#50xx`, `unix_home_path`) from filenames, comments, code, PR title/body, README, and tracker comments!
   - Fold any quick non-blocking R2 polish (`R2-M2`/`R2-M3` strict JSON duplicate-key reject) cleanly without breaking `35/35` zero-axiom Lean proofs!
4. **HARD PUBLIC HYGIENE GATES (`SOP-13`/`SOP-14`/`SOP-15`):**
   - Run live `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` (`35/35` `'does not depend on any axioms'`), then remove `.lake/` before `git add`!
   - Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical verification + `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check <SINGLE_PATH> --lean-audit --scripts --safety-scan --include-host-hygiene` PASS on ALL staged files!
   - Use `git commit -s` (NO `--draft`, NO `--admin`, NO `--force`). Wait for ALL GitHub Actions CI + CodeQL checks on the PR to turn GREEN!
   - Post a concise `SOP-15` update to `Foundation-0/math0#54` Breakthrough Tracker (`0` internal IDs, verified remotely!).
   - Never touch `track-s203-petersen-lean/` or `AUDIT_LOG.md`. Remove `$HOME/Projects/expedition/scratch/pr_math0_s203` after PR + CI GREEN.

## Handoff
Keep context `< 250K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary with live PR URL, HEAD OID, CI+CodeQL counts, tracker URL, `35/35` Lean + `3x -I` + `audit-check` PASS, and cleanup confirmation, AND call `swarm_wait` in the same final turn!
