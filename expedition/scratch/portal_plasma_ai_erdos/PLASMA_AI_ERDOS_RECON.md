# Plasma-ai/erdos Reconnaissance & Our Verified Erdős Solve Inventory

Date: 2026-12-18 (all GitHub data as of this date). Read-only recon; no writes to any repo.

## 1. Target repo: `plasma-ai/erdos`

- **What it is:** "An open record of the Erdős problems." Not a fork. Apache-2.0 (code) / CC-BY-4.0 (writing). 22 stars. Default branch `main`; **only branch is `main`** (all work happens via PRs).
- **Purpose:** one wiki page per problem in Bloom's catalog (erdosproblems.com), claim pages recording who claimed what, a `library/` of sources, and a **Lean project** holding the record's formal proofs. Site: erdosproblems.ai.
- **Root layout:** `wiki/` (problems/research/theory), `library/` (sources by subject), `docs/` (rules), `lean/` (Lake project + axiom audit), `tools/`+`tests/`+`scripts/` (Python, `uv`-managed), plus `AGENTS.md`, `CONTRIBUTING.md`.

### Toolchain & Lean conventions (exact)
- `lean/lean-toolchain`: **`leanprover/lean4:v4.34.1`** (frozen; pin changes are corpus-level decisions).
- `lean/lakefile.toml`: lake project `Erdos`; `autoImplicit = false` everywhere; mathlib pinned at rev `d13f23b723b8a846827a245b89c10fc7d3f11612`; `[[lean_lib]] Erdos` with `globs = ["Erdos.+"]` (every module under `Erdos/` builds unconditionally; no root import file); separate `ErdosAudit` lib + `audit` exe.
- `lean/Erdos/` today holds only: `Core.lean` (comments only), `L17.lean` (rainbow odd-cycle threshold, Problem 809), `L20.lean`/`L21.lean` (roots-of-unity Sidon, Problem 774 research), `L22.lean` (near-logarithmic dissociation, Problem 963), plus `Library/`, `Problem963/`, `RootsOfUnitySidon/` dirs.
- **Axiom audit (the gate):** every constant under `Erdos/` may depend only on `propext`, `Classical.choice`, `Quot.sound` plus re-evaluated `native_decide`-shape compiler axioms (`@Eq Bool e Bool.true`). `sorryAx`, any other axiom, unsafe/opaque/partial constants, quotient-kind constants, `csimp`, and **all notation/macro/syntax** are refused. No `example` allowed (leaves no declaration). Imports restricted to corpus modules, toolchain library, or pinned dependency packages.
- Claim verification tiers: **2** = Lean proof passing the axiom audit + independent statement-fidelity check; **1** = independent adversarial review; **0** = author-recorded. New proofs of erdosproblems.com problems are accepted only after independent review of the whole argument against the exact statement.

### Contribution format (exact conventions, from CONTRIBUTING.md + merged PRs)
- **Problem pages:** `wiki/problems/<subject>/E<nnnn>/` (number zero-padded to 4 digits), page `_index.md` + claim pages under `claims/` named **`YYYY_MM_DD_<claimant>.md`**.
- **Claim page frontmatter** (verbatim shape from E0561 Leshner page):
  ```yaml
  ---
  name: problems/<subject>/E<nnnn>/claims/YYYY_MM_DD_<claimant>
  title: <one-line title>
  desc: |
    <2-4 line description incl. why accepted>
  authors: [<Name>]
  status: accepted        # or pending
  claim: proved           # proved | disproved | partial...
  scope: full             # full | partial
  evidence: [formalized]  # formalized | reviewed | refereed...
  published: YYYY-MM-DD   # earliest public date
  submitted: null         # or date submitted to erdosproblems(.ai)/Palomar
  links:
  - url: <proof repo URL>
    kind: formalization
    date: YYYY-MM-DD
  created: <ISO timestamp>
  updated: <ISO timestamp>
  ---
  ```
  Body sections: **Claim.** (statement in LaTeX, `$$...$$` display math on own lines) · **Depends on.** · **Acceptance.** (rebuild/replay/statement-fidelity narrative) · **Attribution.** (must name any AI system used).
- **PR body shape** (from merged PRs #72, #49): `## What changed` / `## Why` / `Closes #N.` / `## Checks` with checkbox items quoting exact commands (`uv run --no-sync erdos gate --strict`, `erdos problem-claims --write --problem E<nnnn>`, reflint, license-audit). Larger proof PRs add `## Verification` (rebuild receipts, kernel replay constant counts, statement-fidelity verdicts) and `## For review`.
- **Rules that bite:** no copyrighted text verbatim (own words; only Bloom's Statement quote and claimant submission quotes allowed); PDFs only under open licenses, each with a Markdown transcription; **never hand-edit generated files** (`wiki/lemmas.md`, `wiki/standing.md`, `lean/Manifest.json`, index link rows) — fix source and regenerate (`erdos problem-claims --write`); one topic per PR; branch from `main`; run `uv run --no-sync erdos gate` (add `--lean` when touching `lean/`); open an issue first for anything large.
- **PR activity:** 25 most recent PRs #42–#75, mostly merged by maintainers (`acturner`, `jacobparish`); only 3 open (#75, #70, plus #74/#73 etc. as issues). Open issues #55–#74 are claim proposals from external people — the repo actively accepts outside submissions.

### plasma-ai org public repos (20 listed)
- Erdős-record infra: `erdos` (this repo), `wiki` (plasma-wiki engine, 111 stars), `templates`, `dev`.
- **Standalone per-problem proof repos (plasma-ai's own solves):** `erdos-111`, `erdos-122`, `erdos-173`, `erdos-188`, `erdos-361` (open PR #1), `erdos-420`, `erdos-809`, `erdos-940`, `erdos-1131`, `erdos-1132`, `erdos-1160`, `erdos-1162`, `erdos-1163`.
- Other: `fractal` (805 stars), `kaphtor`, `linear-a-plugin`.

## 2. Our verified Erdős solves (inventory)

Sources: `Foundation-0/math0` issue #173 ("Erdős Problems — Solves, Records, and Open-Problem Progress", OPEN), math0 PRs #164–#190, and local files under `portal_lsernau_abc_lean/`.

### Class A — Standalone Lean 4 / pure-`Init` (NO `abc-lean` dependency)
Math0 PRs, `leanchecker --fresh` verified, dual exact Python oracles:
| Problem | PR | File | Notes |
|---|---|---|---|
| #600 | math0#186 (open) | `Erdos600.lean` (1,602 lines, Lean 4.37.1) | twin-clone monotonicity, blowup constructions, separation limsups |
| #195 | math0#186 (open) | `Erdos195.lean` (2,313 lines, 13 theorems, Lean 4.36.0) | AP-avoiding bijections ℕ≃ℤ, 3≤k(ℤ)≤4 |
| #361 | math0#187 (open) | `Erdos361Involution.lean` | exact involution collapse of d>1/2 barrier + 9,739 exact gates |
| #616 & #644 | math0#188 (open) | `Erdos616And644.lean` (2,330 lines, 13 theorems) | Helly-order Farkas bounds, Fano static killing |
| #30 (merged) | math0#59 (merged) | Sidon/Singer cores | 21 zero-axiom pure-Init theorems |

### Class B — Depends on `lsernau/abc-lean` (`Theorems.abc`)
Math0 PR #190 (open, branch `feat/abc-erdos-closures-and-sharpened-bound`) + local `astra_unlocks/`:
| Problem | Local file | Result |
|---|---|---|
| #936 | `Erdos936FromAbc.lean`, `Erdos936Unconditional.lean` | finiteness of powerful values for 2^n±1, n!±1 (conditional + unconditional via abc-lean) |
| #977 | `Erdos977FromAbc.lean`, `STRIKES_LPI152/Erdos977OrderClass.lean` | unbounded largest prime factor of n!+1 relative to n |
| #364 | `wave4_erdos/Erdos364FromAbc.lean` | finiteness of 3 consecutive powerful numbers |
| #367 | `wave4_erdos/Erdos367FromAbc.lean` | 2+o(1) bound on powerful parts of consecutive blocks |
| #935 | `wave4_erdos/Erdos935FromAbc.lean` | consecutive-block powerful-part bounds |
| #393 | `wave4_erdos/Erdos393FromAbc.lean` | finiteness of bounded-width factorial representations |
| — | `STRIKES_LPI152/ManyTermsUnlocks.lean`, `AbcSharp70.lean`, `FCBridge.lean` | many-terms abc unlocks, sharpened explicit abc constant |
Also live upstream: `facebookresearch/atlas-lean#59229` (#936/#977/#364), `#59231` (#367/#935/#393), `#59233` (Fermat–Catalan, Beal); `google-deepmind/formal-conjectures#10793/#10794/#10795` (all CI green).

### Class C — Natural-language / LaTeX / exact-computation (Python-verified) record improvements
Math0 open PRs #164–#185, #181–#184 (issue #173 lists ~50 problem numbers): #25, #28, #44, #61, #107, #142, #149, #151, #155, #160, #203, #217, #242, #243, #273, #276, #287, #307, #311, #317, #319, #461, #628, #634, #647, #668, #677, #686, #699, #835, #840, #850, #901, #1056, #1072, #1073, #1082, #1084, #1088, #1095, #1100, #1142, #1150, #1160, #1180, #1210. Highlights: #901 exact Property-B lower bounds m(7)≥135, m(8)≥276, m(9)≥565; #840 exact rational certificate C_1a<1.502664611731; #1100 exact G(8)=62; #307 prime-count bounds 213/70.

## 3. Collision check vs plasma-ai/erdos (all 60 candidate numbers checked live)

Status frontmatter of each `wiki/problems/<subject>/E<nnnn>/_index.md` fetched from `main`:

- **ALREADY RECORDED — do not resubmit:**
  - **E0977** — status `solved`, claim `proved` (collision with our #977 abc result)
  - **E0352** — status `claimed`, claim `proved`
  - **E1150** — status `solved`, claim `disproved`
  - **E1180** — status `solved`, claim `proved`
- **Plasma-ai's own parallel effort (coordinate, don't duplicate):**
  - **E0361** — wiki status `open`/`claim: none` BUT plasma-ai runs its own `plasma-ai/erdos-361` repo (open PR #1) and the page already has 5 claim pages. Our math0#187 #361 involution result overlaps in scope — coordinate before submitting.
  - Plasma-ai solo repos also cover #111, #122, #173, #188, #420, #809, #940, #1131, #1132, #1160, #1162, #1163 (none in our current batch except #1160 appears in issue #173 list — check before submitting #1160).
- **CLEAR (status `open`, claim `none`) — zero collision:** all other 52 candidates, including the entire Class B batch (#364, #367, #393, #935, #936) and Class A #195, #600, #616, #644, and all Class C numbers except #352/#1150/#1180.

## 4. Recommended submission batch for plasma-ai/erdos

1. **Best first batch (Class B, clear, high value):** #936, #364, #367, #935, #393 — abc-conditional closures, all `open`/`claim: none` in plasma-ai/erdos. Caveat: plasma-ai/erdos accepts only tier-2 (Lean proof passing *their* audit on Lean v4.34.1 + mathlib pin `d13f23b`) or tier-1/0 claims; our files target Lean 4.36.0/`Theorems.abc`, so they must be **ported** to their toolchain or submitted as tier-0/1 claims with the external proof linked (precedent: PR #72 recorded an external Lean proof as a claim page without importing it into `lean/`).
2. **Class A:** #195, #600, #616, #644 (pure-Init Lean, no abc dependency — easiest to port to their mathlib-pinned toolchain). **#361: coordinate first** (plasma-ai's own erdos-361 repo).
3. **Class C:** submit as claim pages (evidence: exact computation, `evidence/main.py` precedent) for the clear numbers; skip #352, #1150, #1180 (already recorded); verify #1160 against plasma-ai/erdos-1160 first.
4. **Skip:** #977 (already solved in their corpus).
