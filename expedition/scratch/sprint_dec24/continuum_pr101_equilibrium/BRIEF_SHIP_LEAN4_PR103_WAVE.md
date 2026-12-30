# Task: Ship Certified Pure-Init Lean 4.36.0 Package (`EntropicMadelung`) as Commit #3 on `Foundation-0/continuum#103` + Cross-Repo Updates on `gravity#41` and `physics0#25`

You are a CPU/git/network-only shipping worker. Do NOT run any GPU workloads, do NOT run `lake build` or `leanchecker` locally (the package is ALREADY Lean 4.36.0 certified and `leanchecker --fresh` verified with `RC=0`!).

## Strict Constraints
1. Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`.
2. Disk headroom is tight (`/home` ~27 GiB free): ALWAYS use `git clone --depth 1 --single-branch --branch <branch>` into task-local `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/ship_work_lean/` (NEVER `/tmp`), and DELETE each cloned repo directory right after verifying the remote push succeeded!
3. Author identity: `git config user.name "shahid arifuddin"` and `git config user.email "shahid@askaconsult.com"`. ZERO `Co-Authored-By` trailers.
4. External writing gate (`apros` MANDATORY): read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and gate EVERY new/edited public Markdown file and PR body with:
   `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>` -> MUST be `0 failure(s), 0 warning(s)` (0/0).
5. Forbidden-token sweep (0 hits across ALL staged files and PR bodies): ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO `/tmp/`, ZERO `LPI-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`, `KG-`, ZERO model/vendor/CLI names (`Opus`, `Claude`, `Astra`, `Codex`, `Hermes`, `Gemini`, `hy4`), ZERO em dashes (`—`), ZERO secrets, ZERO `__pycache__`/`.pyc`, ZERO `.lake/` build artifacts, ZERO `opus56_*.log` internal logs.
6. Law-4 prior-art honesty: Explicitly credit Stelle (1977, 1978), Pereira (`arXiv:2607.18518`, Phys. Rev. D 114, 104029, 2026), and Gohar (`arXiv:2610.19106`, 2026) for the 4D Bianconi flat-vacuum spin-2 instability (`m_0^2 = 3/(5 beta)`, `m_2^2 = -6/(5 beta)`), and state transparently that the Lean 4.36.0 package is self-verified and awaiting independent cross-family audit.

## Certified Source Tree (READ-ONLY SOURCE — DO NOT MODIFY SOURCE!)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/lean4_pr101/`
- First verify `sha256sum -c SHA256SUMS` inside `lean4_pr101/` (must pass 100%).
- Read `lean4_pr101/OPUS56_LEAN4_PR101_REPORT.md` to confirm exact counts and theorem names:
  - Pure-`Init` Lean 4.36.0 package `EntropicMadelung`: 153 main theorems (87 zero-axiom `[]`, 2 `[propext]`, 64 standard axioms) + 162 witness theorems = 315 theorems total; 0 `sorryAx`, 0 custom axioms.
  - Modules: `Basic.lean` (39, all `[]`), `Order.lean` (11), `AuxiliaryAction.lean` (19: 13 `[]`), `QuadraticInstability.lean` (13), `RotatingHorizon.lean` (23), `FiniteResolutionEquilibrium.lean` (48: 35 `[]`, 2 `[propext]`, 11 standard), plus `EntropicMadelung/Witness/*.lean` (6 witness modules).
  - Gates passed: `lake build --wfail` (`RC=0`, 28 jobs, 0 warnings), `lake env leanchecker --fresh EntropicMadelung` (`RC=0`), `claims-lock verify --axioms --satisfiable-hypotheses lean` (`RC=0`, 153/153 claims + 13 inner premise lists witnessed; planted contradictory-hypothesis control refused `I3_WITNESS_MISSING`).

## Step 1: Commit #3 on `Foundation-0/continuum#103`
- Clone `https://github.com/Foundation-0/continuum.git` branch `wip/entropic-madelung-obstructions-and-peel` (`--depth 1 --single-branch`).
- Check existing `.github/workflows/` in `continuum` (do NOT break existing CI or touch any files from PR `#101` or `#102`; stay strictly under `studies/entropic-madelung-equilibrium/analysis/`).
- Copy ONLY clean public Lean package files into `studies/entropic-madelung-equilibrium/analysis/lean4/`:
  - `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `.gitignore`, `EntropicMadelung.lean`, `EntropicMadelung/*.lean`, `EntropicMadelung/Witness/*.lean`, `CLAIMS_LOCK.json`, `receipts/axioms.tsv`, `receipts/build.txt`, `receipts/leanchecker.txt` (verify every receipt and `CLAIMS_LOCK.json` has ZERO `[REDACTED_SECRET:unix_home_path]` paths, internal IDs, or model names! If any receipt file contains `[REDACTED_SECRET:unix_home_path]` or internal references, sanitize or replace with a clean public summary and regenerate `lean4/SHA256SUMS` — NEVER modify any `.lean` file or `CLAIMS_LOCK.json` hash semantics! If `CLAIMS_LOCK.json` itself contains any `[REDACTED_SECRET:unix_home_path]` path, inspect how paths are stored; if relative paths only, keep verbatim; if absolute paths appear, omit `CLAIMS_LOCK.json` from the public commit and document why in the receipt).
- Scan EVERY copied `.lean`, `.toml`, `.json`, `.tsv`, `.txt` file for `[REDACTED_SECRET:unix_home_path]`, `LPI-`, `SOP-`, `Opus`, `Claude`, `Astra`, `Hermes`, em dashes (`—`). Report exact grep counts (`0` required!).
- Write a clean `studies/entropic-madelung-equilibrium/analysis/lean4/README.md` (Raz's voice via `apros`, `0/0` strict gate) documenting the 6 modules, exact theorem/axiom counts, explicit formalization boundary (algebraic + finite-state statements; PDE variation and Kerr metric geometry remain in the symbolic Python oracle), Stelle/Pereira/Gohar attribution, and reproduction commands (`lake build --wfail`, `lake env leanchecker --fresh EntropicMadelung`).
- Update `studies/entropic-madelung-equilibrium/analysis/README.md` and `studies/entropic-madelung-equilibrium/analysis/SHA256SUMS` (and create `lean4/SHA256SUMS` verified via `sha256sum -c`).
- Run `verify_apros_gate.py --dupes --strict` on all edited/new `.md` files and the updated PR body (`0/0` required!).
- Commit and push Commit #3 to `wip/entropic-madelung-obstructions-and-peel`, update PR `#103` body via `gh pr edit 103 --repo Foundation-0/continuum --body-file ...`, verify PR stays `draft=true` and re-fetch live PR body with `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` on the live body (`0/0`!).
- Delete `ship_work_lean/continuum` once push and live PR body check pass.

## Step 2: Lightweight Cross-Reference Updates on `Foundation-0/gravity#41` and `Foundation-0/physics0#25`
- Clone `Foundation-0/gravity` branch `wip/log-curvature-vacuum-stability-and-kerr` (`--depth 1 --single-branch`) and `Foundation-0/physics0` branch `wip/finite-resolution-equilibrium-decomposition` (`--depth 1 --single-branch`).
- In `gravity#41` (`studies/log-curvature-vacuum-stability/README.md`) and `physics0#25` (`studies/finite-resolution-equilibrium/README.md`), add a concise, accurate section pointing to the Pure-`Init` Lean 4.36.0 formalization in `Foundation-0/continuum#103` (`studies/entropic-madelung-equilibrium/analysis/lean4/`), specifically noting the modules relevant to each repo:
  - `gravity#41`: `AuxiliaryAction.lean` (19 theorems, 13 `[]`), `QuadraticInstability.lean` (13 theorems, Pereira/Stelle opposite-sign mass formula & dichotomy), `RotatingHorizon.lean` (23 theorems, odd-order inner root obstruction).
  - `physics0#25`: `FiniteResolutionEquilibrium.lean` (48 theorems, 35 `[]`, Mori-Zwanzig identity, defect telescope, Bregman-Pythagoras, coarse-graining gap, time-reversal / gradient-flow / GENERIC / winding obstructions).
- Re-run `sha256sum -c SHA256SUMS` after updating `SHA256SUMS`, gate every edited `README.md` and updated PR body on `verify_apros_gate.py --dupes --strict` (`0/0`!), push Commit #2 to each Draft PR (keeping `draft=true`), re-fetch live PR bodies and confirm `0/0` `apros`, and delete both temp clones!

## Required Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/LEAN4_PR103_SHIP_RECEIPT.md` starting with:
`# VERDICT: LEAN4_PR103_SHIPPED` (or `# VERDICT: BLOCKED` with exact reason)
Include:
1. Exact commit SHAs and live URLs for `continuum#103`, `gravity#41`, `physics0#25` (all confirmed `draft=true`).
2. Complete list of staged files under `continuum#103/studies/entropic-madelung-equilibrium/analysis/lean4/`, `sha256sum -c` output, and whether `CLAIMS_LOCK.json` was clean/included verbatim.
3. Exact `verify_apros_gate.py --dupes --strict` (`0/0`) and forbidden-token grep (`0`) receipts across all 3 repos (including re-fetched live PR bodies).
4. Confirmation that `ship_work_lean/` temp clones were cleaned up and `df -h /home` free space.
