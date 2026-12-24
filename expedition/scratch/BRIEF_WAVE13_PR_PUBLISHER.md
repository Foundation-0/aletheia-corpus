# Brief: `wave13-pr-publisher` — Publish `ground0` (`+400 []` Lean) & `holoemit` (`+154 []` Lean) + 3 `Foundation-0` PRs + 4 New/Tracker Repos

## Mission
Ship our flagship Pure-`Init` `[]`-axiom Lean `4.36.0` PRs (`ground0` `+400 []` and `holoemit` `+154 []`), 3 more `Foundation-0` org PRs, and 4 brand-new/tracker repos under `SOP-11b` / `SOP-14` / `SOP-15` / `SOP-24`.

## Mandatory Gates
1. Load `$HOME/.gemini/config/skills/apros/SKILL.md` (`SOP-24`) before writing any PR title/body, repo description, or Breakthrough Tracker `#1` issue body.
2. For EVERY repo/PR before pushing:
   - Confirm clean git status, zero `__pycache__`, zero `/home/` host paths, zero secrets, `WEIGHTS=0`, zero internal IDs (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), zero model/vendor names in README/PR/issue prose.
   - Verify `sha256sum -c SHA256SUMS` (if present) and `$HOME/.local/bin/aletheia audit-check <repo_dir>` (`PASS`) — note for `ground0` keep checks fast and do NOT rebuild Lean (already verified by `Wave 5N` with `leanchecker --fresh RC=0`).
   - NEVER push directly to `main` on existing org repos — ALWAYS push the feature branch and open a PR against `main`.
   - Keep commands bounded, single-threaded (`OMP_NUM_THREADS=1`), and context `<250K`.

## Part A — 5 Flagship Org Repo PRs (Feature Branches Only → `gh pr create --base main`)
1. **`Foundation-0/ground0`** — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5n-ground0-lean` (branch `feat/exact-cert-foundations-lean`, `+400` public Pure-`Init` `[]`-axiom Lean `4.36.0` theorems across 5 modules: `SymplecticCore 169`, `UltrametricCore 62`, `TransportCouplingCore 59`, `ContextualityInfoCore 47`, `AttentionMonoidCore 63`; `leanchecker --fresh RC=0`, `0` unused `Prop` binders).
   *(Check `git fetch origin main` & mergeability cleanly; if `origin/main` moved ahead since `fe1284d`, rebase/merge cleanly WITHOUT touching Lean proofs unless needed, re-verify `SHA256SUMS` + `verify_ground0.py` if touched!)*
2. **`Moissanite-Labs/holoemit`** — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4g-holoemit-e8` (branch `feat/verified-zero-lut-e8-emitter`, `+154 []` Lean `4.36.0` zero-LUT $E_8$ emitter).
3. **`Foundation-0/spectral-inertia`** — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4c-spectral-inertia` (branch `feat/exact-hermitian-sturm-habicht`).
4. **`Foundation-0/braid`** — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4d-braid` (branch `feat/hodge-borromean-cayley-menger-exact`).
5. **`Foundation-0/math0`** — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3x-maxdet-frontier` (inspect active feature branch name; if currently on `main` or detached, create a clean feature branch like `feat/exact-maxdet-frontier-cert` before pushing — NEVER push `main`!).

## Part B — 2 Brand-New Public Repos + 2 Breakthrough Tracker `#1` Checks
6. `Foundation-0/stat-mech-ising-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5x-stat-mech-ising-certs` (create public if needed, push `main`, open `#1`).
7. `Foundation-0/number-geometry-minkowski-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w6c-number-geometry-minkowski-certs` (check if already pushed publicly; create/push `main` if needed, open `#1`).
8. `Moissanite-Labs/orthogonal-merge-certs` — check/open Breakthrough Tracker `#1` (already pushed at `e007af6c3f57`).
9. `Foundation-0/homological-algebra-certs` — check/open Breakthrough Tracker `#1` (already pushed at `c70a7cfc3b63`).

## Output & Completion Protocol
1. Write a compact receipt (`<=30` lines: all 5 PR URLs + SHAs + mergeable status, all 4 repo/`#1` URLs + SHAs, `audit-check` status) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE13_PR_PUBLISHER_DEC11.md`
2. In your final turn, call BOTH `post_message` (`<=8` lines, `<=1,500 B`, `@coordinator [done]` + URLs + SHAs + receipt path & SHA-256) AND `swarm_wait(since=<head>)`. Never end with `tool_calls=[]`.
