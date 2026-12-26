# REPO_RULES.md — facebookresearch/atlas-lean conventions & local environment

Fetched 2026-12-19 from upstream `main` (raw copies in `raw/repo/`).

## Toolchain & build pins

- `lean-toolchain`: `leanprover/lean4:v4.36.0`
- `lakefile.toml` (no lakefile.lean): package `atlas` v0.1.0
  - defaultTargets: `MathlibExt`, `CSLibExt`, `PhyslibExt`, `Domains`, `WantedExt`; testDriver `MathlibExtTest`
  - leanOptions: `pp.unicode.fun = true`, `autoImplicit = false`, `relaxedAutoImplicit = false`,
    `weak.linter.mathlibStandardSet = true`, `weak.linter.style.header = false`
  - requires: mathlib `v4.36.0` (leanprover-community), cslib `v4.36.0` (leanprover),
    Physlib `v4.36.0` (leanprover-community/physlib)
  - libraries (all `srcDir = "library"`): `MathlibExt` (globs `MathlibExt.+`),
    `CSLibExt`, `PhyslibExt`, `Domains`, `WantedExt`; test libs in `library/tests/`
    (`MathlibExtTest` etc., with `mathlibStandardSet = false`, `privateModule = false`)
- Full lakefile.toml: `raw/repo/lakefile.toml`

## Library roles & import policy (docs/contributing/code-style.md)

| Library | Contains | May import (project libs only) |
| --- | --- | --- |
| `MathlibExt` | Reusable, completed mathematics | none |
| `CSLibExt` | Reusable CS developments | `MathlibExt` |
| `PhyslibExt` | Reusable physics (Physlib ext) | `MathlibExt`, `CSLibExt` |
| `Domains` | Proved domain models | `MathlibExt`, `CSLibExt`, `PhyslibExt` |
| `WantedExt` | Target statements / open problems | all above |
| `*Test` libs | tests/diagnostics | that library and what it may import |

- Production libraries never import a test library; no other library imports `WantedExt`.
- Style: Mathlib style guide; weakest typeclasses that suffice; namespaces named after
  the mathematics, never after chapter/task-id/theorem number.
- Every Lean file outside `autoform/` starts with the Meta copyright header
  (`scripts/check_copyright.py --all` enforces in CI; `--fix FILE` prepends it).
  Adapted code keeps the original project's notice + a second "Portions of this file
  are adapted from:" block naming source file, copyright holder, license, authors.
- Repo hygiene: never commit agent notes/plans/logs/reports.

## Graph metadata required on Lean PRs (docs/contributing/working.md)

- PR description must carry a `Graph:` line: every `af_…` page the PR proves/fixes/extends
  (planned + multi-declaration compound pages included), plus `new` when adding documented
  declarations; `Graph: none` only if nothing shown in the graph; `Graph: batch` on
  graph-sync batches.
- Each new module of `MathlibExt`/`CSLibExt`/`PhyslibExt`/`Domains`/`WantedExt` needs a
  `Place: <module> -> <field>` (or `| <topic>`) line on a plain line after the `Graph:` line,
  outside code blocks/lists/quotes/comments, e.g.
  `Place: MathlibExt/Algebra/Ring/Idempotents -> Algebra/rings-and-fields`.
  Field must be a field/subfield of `scripts/taxonomy.json`; do not edit taxonomy.json.
  Without a line the module waits in the subject's `not-yet-classified/`.
- Docstrings must state exactly what the declaration states (every meaning-changing
  hypothesis, convention, source credit); the graph-sync batch builds pages straight
  from docstrings. Use "derived here" for Lean-proved clauses, "The source does not prove …"
  in wanted statements.
- Reviewers must NOT ask a Lean PR for new graph pages/rows/placements (next graph-sync
  batch handles those) — but DO check the PR's `Graph:`/`Place:` lines and docstrings.

## Sources & credits (docs/contributing/sources.md)

- Only own words; paraphrase with bare citation: authors, title, venue, year, exact locator.
- Declaration docstrings cite in a separate `Source:` paragraph with exact locator in
  parens, using BibTeX keys from `docs/references.bib`.
- Copied/adapted code keeps its notice and license (see headers above).
- Reviewers request changes if any sourced claim lacks a bare citation + exact locator.
- Fixed-version sources settle claims; for adapted Formal Conjectures material, pin the
  exact revision.

## Review standards (docs/contributing/reviewing.md)

- Priority: (1) mathematical faithfulness/correctness, (2) Lean/Mathlib API use & design,
  (3) repo structure/docs/maintainability.
- Reuse before adding: a duplication finding must name the existing declaration and show
  its assumptions/result replace the proposed API.
- Unused proof hypotheses are findings; check binders, quantifier order, domains,
  hypotheses, endpoints, indexing, constants, logical direction clause by clause.
- Reject `sorry`, `sorryAx`, `admit`, project-declared axioms, `native_decide`.
- Verdict format: findings first, then `Verdict: change requested` or `Verdict: approved`.

## CI / required checks (docs/infra/github-ci.md, .github/workflows/)

Required on every PR and merge group for `main`:
- `repository integrity` (ci.yml: `scripts/check.sh preflight` — layout, script tests,
  Lean copyright headers, import policy)
- `build` (ci.yml: compiles every library; no `sorry`/`native_decide`; only the three
  standard axioms `propext`, `Classical.choice`, `Quot.sound`)
- `check the graph` (ci.yml: `autoform check`)
- `source-diagnostics` (source-diagnostics.yml)
- `guard` (bump-guard.yml: toolchain pins + CLA)
- Plus `Public references` (leak check) required in merge groups; advisory on PRs.

Note: no Lean build runs on PRs themselves (ci.yml skipped on `pull_request`); the full
build runs on merge groups and pushes to main. PR-level checks seen on our PRs:
`Meta CLA Check` (pass) and `public-references` (pass).
CLA required: contributors must sign https://code.facebook.com/cla (meta-cla bot commented
on each of our PRs).

## Local environment ( inspected 2026-12-19 )

- Only upstream clone found: `[REDACTED_SECRET:unix_home_path]/.cache/atlas-lean-mirror`
  - remote: `origin https://github.com/facebookresearch/atlas-lean.git` (single branch `main`)
  - HEAD `c9960fc97fdb08b10499ce5a18dac813f9921462` (2026-12-01) — STALE vs upstream main
    (our PRs are from 2026-12-18/19); needs `git fetch origin main` before use.
  - `lean-toolchain`: `leanprover/lean4:v4.36.0` (matches upstream pin)
  - `.lake/` does NOT exist — no prebuilt Mathlib/packages; first `lake build` will be
    a full from-scratch build of mathlib v4.36.0 (hours).
  - No fork clone of `ahrazzle/atlas-lean` exists locally; no other atlas-lean checkouts
    under `[REDACTED_SECRET:unix_home_path]/Projects`.
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/` is NOT a git repo — it is
    a data-catalog directory (open_prs.json, branches.json, FINDINGS.md, etc.) from a prior
    recon session.
- elan toolchains installed in `$HOME/.elan/toolchains`: v4.11.0, v4.18.0, v4.19.0,
  v4.29.1, v4.31.0, v4.33.1, v4.34.1, v4.35.0(+rc3), **v4.36.0 (the repo pin)**, v4.37.0,
  v4.37.1. Default `lean` on PATH is v4.37.1 — must `cd` into a v4.36.0 checkout (or use
  `lake`/`lean +v4.36.0`) to build atlas-lean.
- `lake` and `lean` on PATH: `[REDACTED_SECRET:unix_home_path]/.local/bin/`.
