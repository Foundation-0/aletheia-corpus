# Monolithic Zoo Pre-Flight Audit Package for `Foundation-0/continuum#106` (SOP-12 Auto-Dispatch)

## Role & Scope
CPU-only read-only preparation (DO NOT push to GitHub, DO NOT open PRs, DO NOT comment on GitHub, DO NOT run `lake build` or `leanchecker` — GPU worker is active!).
Work strictly inside:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/zoo_preflight_continuum106/`

## Objective
Following `enuminous`'s **Monolithic Zoo** protocol (documented in `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/ENUMINOUS_ZOO_SPEC.md` and upstream `enuminous/papers/research/physlib-maxwell-zoo-2026-11-16/` + `enuminous/Monolithic-Zoo-Lean4`), assemble a crisp, self-contained, zero-leak **Monolithic Zoo Pre-Flight Audit Package** on **`Foundation-0/continuum#106`** (Kerr-Newman bounce-4 / equilibrium-resolution obstructions) ready to share directly with `enuminous` for his Zoo review!

## Concrete Deliverables inside `$PWD`
1. **`SOURCE_PINS.json` & `FREEZE.json`**:
   - Fetch exact current commit SHA, PR number (`#106`), base SHA, file tree SHA-256 hashes, and study paths from `Foundation-0/continuum#106` (via `gh api` / shallow read-only checkout into a temp subdir that you delete after hashing).
   - Pin the exact upstream Zoo reference commit SHAs from `enuminous/Monolithic-Zoo-Lean4` and `enuminous/papers` (`physlib-maxwell-zoo-2026-11-16`).
2. **`ELEPHANT_LINEAGE.md` & `CIRCUS_PROVENANCE.md`**:
   - Complete Git commit lineage of `continuum#106` (ELEPHANT gate) and circularity / non-tautology / claim-vs-evidence provenance matrix (CIRCUS gate), explicitly cross-referencing `ProofDependencies.tsv` (33 pure-`Init` Lean 4.37.1 theorems, zero `sorry`/`native_decide`, standard axioms only) and the independent exact-rational Python verifiers + mutation suites (`519/519` + `228/228`), while honestly preserving every unresolved obligation (SALMON/TURTLE gates: e.g. $E_c=100$ fourth-bounce numerical barrier left explicitly UNRESOLVED due to angular-momentum drift!).
3. **`FULL_ROSTER_46.md`**:
   - All 46 named animals from `enuminous/Monolithic-Zoo-Lean4/Registry.lean` (plus extensions CHIMERA, CIRCUS, MONSTER, WOODPECKER, NIGHTINGALE, PEGASUS; HUMMINGBIRD marked UNRESOLVED), each assigned an honest pre-flight status (`PASS`, `AMBER`, `UNRESOLVED`, or `NOT_APPLICABLE` — never inflating `NOT_APPLICABLE` into `PASS`!) with exact evidence pointer (`file:line` / commit SHA / metric) from `continuum#106`.
4. **`ZOO_PREFLIGHT_SUMMARY.md`** (<= 80 lines, `apros 0/0`-clean via `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict`, ZERO `/home/` paths, ZERO internal IDs, ZERO model/vendor/CLI names):
   - Ready-to-share note introducing `Foundation-0/continuum#106` to `enuminous`, explaining what is proved, what is explicitly left `UNRESOLVED`, and giving one-command reproduction steps.
5. **SOP-12 Ledger Hygiene**:
   - Check `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` open row count (`<= 25` WIP cap!) and append a clean 1-line completion/audit entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` with the SHA-256 of `FREEZE.json` and `FULL_ROSTER_46.md` (NEVER touch `PI_IDEAS_LEDGER.md` destructively; append only if clean).
