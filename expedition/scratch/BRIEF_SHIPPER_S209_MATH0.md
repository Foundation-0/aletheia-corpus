# Brief: `shipper-s209-math0` — Ship Verified Conjectures & Classical Heritage Lean 4.36.0 Module to `Foundation-0/math0` (+ Tracker Updates)

## Objective (Strictly CPU-Only, Zero GPU/PyTorch/Claude)
Promote the verified `21/21` pure-`Init` zero-axiom Lean `4.36.0` & exact-rational verification suite from `$HOME/Projects/expedition/track-s209-formal-conjectures-ismi/` into a clean, public, CI-green PR on **`Foundation-0/math0`** (following exact conventions of `Foundation-0/math0#55` and `Foundation-0/math0#57`), and post clean `SOP-15` Breakthrough Tracker updates on **`Foundation-0/math0#54`** and **`Foundation-0/bayt-al-hikma#14`**.

## Mandatory Public-Hygiene & Engineering Rules (`SOP-14` / `SOP-15`)
1. **Verify Public Status First:** Run `gh api repos/Foundation-0/math0 --jq .private` and `gh api repos/Foundation-0/bayt-al-hikma --jq .private` (`false` required!).
2. **CodeQL Check:** Run `gh api repos/Foundation-0/math0/code-scanning/default-setup --jq .state 2>/dev/null`; NEVER add a duplicate `codeql.yml` if default-setup is `"configured"`.
3. **ZERO Internal IDs / Leaks:** Scrub ALL public PR code, Lean comments, Python verifiers, README/docs, commit messages, PR body, and issue tracker comments so there are **ZERO** internal IDs (`Track S*`, `S209`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#50xx`, `PREREGISTRATION`, `STAGE1_VERDICT`, `council-*`, `swarm`, `unix_home_path` `[REDACTED_SECRET:unix_home_path]`, or secrets).
   - Use clean public module & script naming matching `Foundation-0/math0#55` & `#57` (inspect `git log -n 5` / recent merged PR files in `Foundation-0/math0` first so directory layout, CI hooks, Lean `lakefile.toml`/module registration, and tests match 100%!).
4. **Full Local Pre-Push Verification:**
   - Work in a clean temporary clone/worktree under `$HOME/Projects/expedition/scratch/pr_math0_conjectures_heritage/` (and DELETE this temp dir completely once the PR is open and CI is GREEN!).
   - Verify standalone `lake build` + `leanchecker --fresh` + `VerifyAxioms` (`0` axioms beyond Lean `Init`, `0` sorry, `0` `.lake` committed!).
   - Run the repo's full test suite + our new exact verifier `3x -I` bit-identical + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PR_DIFF_DIR> --safety-scan --include-host-hygiene`.
5. **Clean Git & PR Discipline:**
   - Branch off latest `origin/main` (e.g., `feat/sidon-gramian-heritage-lean4`), sign-off commits (`git commit -s`), NEVER `--draft`, NEVER `--admin`, NEVER `--force`.
   - Open PR against `Foundation-0/math0` `main`, wait for ALL GitHub Actions checks (CI + Lean build + CodeQL) to turn GREEN, confirm `mergeable == MERGEABLE` and `mergeStateStatus == CLEAN`.
6. **Tracker Updates (`SOP-15`):**
   - Post a concise, clean, zero-internal-ID breakthrough comment linking the live GREEN PR on `Foundation-0/math0#54` (Sidon/Singer difference sets, Erdos N=11, `C1a`/`AV2`/`OQP#23=1/3` full 4x4 Gramian, `LuminaBench +4`, classical Al-Karaji / Al-Samawal / Ibn al-Haytham `denom=30` exact identities in `21/21` pure-`Init` zero-axiom Lean `4.36.0`).
   - Post a concise classical-heritage pointer comment on `Foundation-0/bayt-al-hikma#14` (highlighting the pure-`Init` Lean `4.36.0` formalization of Al-Karaji, Al-Samawal, and Ibn al-Haytham's fourth-power sum identity `denom=30`, honoring `OWN_TERMS_FIRST`).
7. Delete `$HOME/Projects/expedition/scratch/pr_math0_conjectures_heritage/` before closing!

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Live PR URL (`Foundation-0/math0#<N>`), commit SHA, CI check summary (`X/X GREEN`), `mergeable`/`mergeStateStatus`
- Tracker comment URLs (`math0#54` & `bayt-al-hikma#14`)
- Confirmation of `0` internal IDs / `0` leaks / temp dir cleaned (`CLEAN=1`)
- Immediately call `swarm_wait` in the same final turn.
