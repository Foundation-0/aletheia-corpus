# Upstream PR Eligibility Report

Date: 2026-12-18. All queries strictly read-only (`gh api`, `gh pr list`, `gh repo list`). No forks or PRs created.

## 1. Repository metadata (all three)

| Repo | archived | disabled | default_branch | license.spdx_id | allow_forking | open_issues |
|---|---|---|---|---|---|---|
| lsernau/abc-lean | false | false | main | Apache-2.0 | true | 0 |
| google-deepmind/formal-conjectures | false | false | main | Apache-2.0 | true | 2673 |
| facebookresearch/atlas-lean | false | false | main | NOASSERTION (Apache-2.0 + "not for ML training" header) | true | 25755 |

### lsernau/abc-lean
- **PRs:** 0 total (open + merged + closed). No external PR activity ever.
- **CONTRIBUTING.md:** does not exist. No CLA, no stated AI-disclosure policy, no formatting requirements beyond the repo's own style. Root contains `README.md`, `ATTRIBUTION.md`, `LICENSE` (Apache-2.0), `NOTICE`, `lakefile.toml`, `lean-toolchain`.
- **Lean toolchain:** `leanprover/lean4:v4.36.0`.
- **Erdős problems:** repo is about the abc-conjecture challenge itself (`Challenge.lean`, `Statements.lean`, `Check.lean`, `src/`, `third_party/`); no per-problem ErdosProblems files.
- **Assessment:** small personal/research repo by lsernau. External PRs are possible in principle (forking allowed) but there is no contribution policy, no CI-visible history of external PRs, and zero track record of outside contributions. Eligibility unknown/unwritten — treat as "maintainer's discretion".

### google-deepmind/formal-conjectures
- **PR activity:** very high — 30 open PRs in the latest page alone (Kourovka, Palomar link bots, Wikipedia, OEIS additions by many external users, including user `ahrazzle` PR #10780 "feat(OEIS/54767)"). 1026+ merged PRs since 2026-09-01. External contributions are the norm.
- **CONTRIBUTING.md (key requirements):**
  - **Google CLA required** (once per contributor) — https://cla.developers.google.com/.
  - Process: open/link a GitHub issue → fork → branch → add file under `FormalConjectures/<Source>/` → definitions in `FormalConjecturesForMathlib` → register in `FormalConjecturesForMathlib.lean` → `lake build` → PR linked to the issue.
  - **Category attribute semantics:** `@[category research open]` for open conjectures; `@[category research solved]` for solved (status change needs no `formal_proof`; Palomar entry preferred only when a formal proof is linked); `@[category textbook]`, `@[category API]`, `@[category test]` for other roles.
  - **Solved-problem policy:** new additions of *solved* problems are out of scope for `Arxiv`, `OEIS`, `Mathoverflow` dirs (open problems only there). Short proofs (≤ ~25-50 lines) appreciated; longer proofs must live in the contributor's own repo and be linked via the `formal_proof` mechanism, which **must link a Palomar (palomar-registry.org) entry for research problems**.
  - File header: Apache-2.0 copyright header required; every file needs the standard license block; consider adding yourself to AUTHORS.
- **Lean toolchain:** `leanprover/lean4:v4.34.1`.
- **Target-file presence (all exist on main):**
  - `FormalConjectures/ErdosProblems/936.lean` — all 4 variants `research open`
  - `ErdosProblems/977.lean` — main + schinzel/stewart/lai solved; `factorial` open; **`variants.factorial_of_abc` already `research solved` with formal_proof** (PR #9926, closed/merged)
  - `ErdosProblems/367.lean` — parts.i open; parts.ii, k_le_two, k_ge_three_lower, higher_full_parts, five_full_lower solved
  - `ErdosProblems/935.lean` — parts.i and parts.iii open; **`variants.parts_i_of_abc` and `variants.parts_iii_of_abc` already `research solved` with formal_proof** (PRs #10671, #7699 closed)
  - `ErdosProblems/373.lean` — main open; **`variants.of_abc` already `research solved` with formal_proof** (PR #10113 closed); of_limit/of_lower_bound solved; maximal_solution, suranyi open
  - `ErdosProblems/393.lean` — main `erdos_393` open (plus test-category helper lemmas)
  - `ErdosProblems/208.lean` — parts.i, parts.ii, variants.log_bound all open
  - `FormalConjectures/Wikipedia/ABC.lean` — `abc` conjecture itself `research open`; 32 PRs mention ABC (e.g. #10402 "ABC: add OpenAI abc reference (claimed proof)", #10631, #9920, #9921 ABCConsequences)
- **Collisions / already-in-flight work touching the targets:**
  - 936: open PR #10594 "prove 2^n +/- 1 eventually not powerful assuming abc"; closed PR #2974 solved a `known_result` variant
  - 977: open PR #10782 (Palomar links); closed #9926 added `factorial_of_abc`
  - 367: open PR #8117 "prove k_le_two variant" (note: k_le_two already shows solved on main — possible stale PR); closed #8897 (r-full parts under abc)
  - 935: closed #10671, #7699 (abc-implied parts)
  - 373: open PRs #9603, #10390; closed #10113 added `of_abc`
  - 393: open PR #10405 "Erdős 393: add OpenAI abc reference (claimed route via Luca)"
  - ABC: many open PRs (#10402, #10631, #9920, #10595, #10609, #10607, ...)
- **Assessment:** fully open to external PRs, but **heavily collided** — several of the seven target problems already have `of_abc` variants solved/merged or open PRs in flight. Any new PR must pick genuinely unclaimed variants (e.g. 936 factorial variants, 208 parts, 393 main statement) and follow the Palomar `formal_proof` rule for research proofs.

### facebookresearch/atlas-lean
- **PR activity:** very high volume (25k+ issues; latest page of 30 open PRs all external-looking contributors, mostly `Paul-Antoine-Bonin`, `Anuj-meta`, `CharlesArnal`). 680 PRs mention "erdos". External PRs are clearly accepted.
- **CONTRIBUTING.md (key requirements):**
  - **Meta CLA required**: "In order to accept your pull request, we need you to submit a CLA… Complete your CLA here: https://code.facebook.com/cla". The required `guard` check fails until the CLA app marks the PR as signed.
  - Workflow: pick/claim a task per `docs/contributing/picking-work.md`, hand in a PR, review others' PRs. AGENTS.md is the entry point for agents.
  - **Code style:** Lean code follows the Mathlib style guide; **every Lean file carries a copyright header** (see `docs/contributing/code-style.md`).
  - **License terms:** "By contributing to ATLAS, you agree that your contributions will be licensed under the LICENSE file in the root directory."
  - Toolchain bumps handled by maintainers; update PRs on the new toolchain if blocked.
- **LICENSE:** Apache License 2.0 **with an additional header line**: "Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models" (hence spdx NOASSERTION).
- **Lean toolchain:** `leanprover/lean4:v4.36.0`.
- **Erdős problem presence:** repo is a graph/roadmap + library structure (43,584 files), not ErdosProblems/NNNN.lean layout. Graph search found **no nodes for problems 936, 977, 367, 935, 373, 393, 208** (only unrelated erdos-problemNNNN nodes like 119, 1150, and lemniscate Erdős problems). No abc-conjecture related files either (only bioinformatics "abc score" nodes).
- **Assessment:** external PRs accepted but **Meta CLA is a hard gate** (`guard` check). None of the seven target Erdős problems or the abc conjecture exist in the repo — no collision, but also no existing scaffold; a contribution would be net-new area coverage. Eligible only if a Meta CLA has been signed.

## 2. Existing forks of `ahrazzle`

`gh repo list ahrazzle --fork --limit 50` → 50 forks returned. Relevant:
- **formal-conjectures** — FORK EXISTS (parent: google-deepmind/formal-conjectures). Already used: open PR #10780 (OEIS/54767).
- **abc-lean** — no fork.
- **atlas-lean** — no fork.

## 3. Fork/branch readiness

| Repo | Fork exists? | Ready state |
|---|---|---|
| lsernau/abc-lean | No | Would need fork creation; no CONTRIBUTING policy to satisfy; toolchain v4.36.0 |
| google-deepmind/formal-conjectures | **Yes** | Ready to branch immediately; needs Google CLA + issue-first workflow + Palomar for formal_proof links; toolchain v4.34.1 |
| facebookresearch/atlas-lean | No | Would need fork + **Meta CLA (guard check)** + copyright headers on every Lean file; toolchain v4.36.0 |
