# Ship `Track S208` (`PASS 0H/2M`, `20/20` Pure-`Init` Zero-Axiom Lean `4.36.0` Theorems) PR to `Foundation-0/math0` + `bayt-al-hikma` Tracker (`shipper-s208-math-hikma`)

## Mission (`SOP-14` + `SOP-15` + `SOP-16`, STRICTLY CPU-ONLY — ZERO GPU/CUDA/PyTorch/Claude!)
Promote our 2-CLI non-Claude R2-audited (`PASS | 0H/2M/7L`, `vibe 0H/0M/2L`, `AUDIT-S208-CMHC-KASHI-CRT-R2.md` `c039c36a...`) `20/20` pure-`Init` zero-axiom Lean `4.36.0` theorems (`ContractiveBirkhoffAndCRT.lean` + `VerifyAxioms.lean`) & pure-$\mathbb{Q}$ exact verifier (`verify_s208_exact.py`: `cmHC` Birkhoff decay `97/100` vs `Amax=3000`, `KM_{3/8}`, Al-Kāshī `1/625` contraction + exact isomorphism `391/625`, `OS2-Xe` coprime INT8 CRT vs BF16 ABFT ulp-masking `0/200` vs `200/200` with `0/16` clean BF16 FP!) from `$HOME/Projects/expedition/track-s208-cmhc-kashi-crt/` into a clean public PR on **`Foundation-0/math0`**!

## Strict Pre-Flight Checks
1. Verify `gh repo view Foundation-0/math0 --json isPrivate,defaultBranchRef` (`isPrivate == false`!), enumerate existing branches & open PRs (`SOP-9`), and check `gh api repos/Foundation-0/math0/code-scanning/default-setup --jq .state 2>/dev/null` (reuse existing `codeql.yml`, zero duplicates!).
2. Clone fresh into `$HOME/Projects/expedition/scratch/pr_math0_s208` (delete cleanly after PR + CI GREEN; ZERO `.lake/` artifacts committed!).
3. Match `Foundation-0/math0` study layout cleanly (e.g., `studies/contractive-birkhoff-kashi-crt/` with `ContractiveBirkhoffAndCRT.lean`, `VerifyAxioms.lean`, `lakefile.toml`, `lean-toolchain`, `verify_contractive_birkhoff_crt.py`, `README.md`, and dedicated GitHub Actions CI workflow compiling Lean `4.36.0` + `leanchecker --fresh` + `VerifyAxioms.lean` + `3x -I` Python `--check` & `--test`!).
   - Cleanly scrub ALL internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#50xx`, `unix_home_path`) from filenames, code, comments, PR title/body, README, and tracker comments!
   - Also fold the tiny non-blocking `R2-M1`/`R2-M2` polishes cleanly if quick without breaking `20/20` zero-axiom Lean proofs!
4. **HARD PUBLIC HYGIENE GATES:**
   - Run live `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` (`20/20` `'does not depend on any axioms'`), then remove `.lake/` before `git add`!
   - Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical `--check` & `--test`, plus `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check <SINGLE_PATH> --lean-audit --allow-project-import ContractiveBirkhoffAndCRT --scripts --safety-scan --include-host-hygiene` (NEVER `-I`!) PASS on ALL staged files!
   - Use `git commit -s` (NO `--draft`, NO `--admin`, NO `--force`). Wait for ALL GitHub Actions CI + CodeQL checks on the PR to turn GREEN!
   - Post concise `SOP-15`/`SOP-16` tracker updates (`0` internal IDs, verified remotely!) on BOTH `Foundation-0/math0#54` AND `Foundation-0/bayt-al-hikma#14` (referencing the verified Al-Kāshī `1/625` $\leftrightarrow$ Krasnosel'skii-Mann `3/8` exact operator bridge!).
   - Never touch `track-s208-cmhc-kashi-crt/` or `AUDIT_LOG.md`. Remove `$HOME/Projects/expedition/scratch/pr_math0_s208` after PR + CI GREEN.

## Handoff
Keep context `< 220K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary with live PR URL, HEAD OID, CI+CodeQL counts, both tracker comment URLs, `20/20` Lean + `3x -I` + `audit-check` PASS, and cleanup confirmation, AND call `swarm_wait` in the same final turn!
