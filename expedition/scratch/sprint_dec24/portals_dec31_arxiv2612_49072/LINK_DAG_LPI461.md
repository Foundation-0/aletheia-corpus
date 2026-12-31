# LINK DAG — LPI-461 / arXiv:2612.49072v1 ("Existential Modular Bootstrap")

Excavation date: 2026-12-31 (environment date). SOP-18 (lossless T0 harvest) + SOP-9 (non-main branches + open PRs via `gh api`) + SOP-10 (author/org public repos, `isPrivate==false`). Public pages/repos only; zero CAPTCHA bypass.

## Depth 0 — The paper

| Field | Value |
|---|---|
| arXiv ID | 2612.49072v1 [hep-th] |
| Title | Existential Modular Bootstrap |
| Authors | Simeon Hellerman (Kavli IPMU / U. Tokyo), Sage Xu (U. Tokyo) |
| Submitted | 30 Dec 2026 (v1) |
| Pages | 71 (52 main + 14 appendices + 5 bibliography), 5 figures |
| Comment | "includes formal verification of the principal result in Lean 4. formalization and technical companion available at this https URL" |
| Harvest | HTML 1,499,387 B + ABS 42,542 B + PDF 730,081 B → `arxiv_2612.49072v1.txt` (555,858 B, 3 parts: HTML text w/ TeX alttext, pdftotext cross-check, all 124 unique outbound links) |

## Depth 1 — Outbound links from the paper (non-DOI, non-arXiv-internal)

| # | Link | Anchor in paper | Resolved status (2026-12-31) |
|---|------|-----------------|------------------------------|
| L1 | `github.com/simeonhellerman1-coder/emb-formal-verification/releases/download/v1.0.0/EMB-FV-r8.pdf` | "Companion document" [FV] | HTTP 200 (release asset) |
| L2 | `github.com/simeonhellerman1-coder/emb-formal-verification/releases/tag/v1.0.0` | "release v1.0.0" | exists, published 2026-12-29T20:22:25Z |
| L3 | `github.com/simeonhellerman1-coder/emb-formal-verification/commit/86a9f5121ecbb9392c7ff9cf71806fb1e3c3c5e7` | "verified revision" | exists; == `main` HEAD |
| L4 | `github.com/simeonhellerman1-coder/emb-formal-verification/actions/runs/52604144475` | "verification record" | exists; workflow "EMB library", conclusion **success**, head_sha == L3 |
| L5 | `alpo.ge/remark.pdf` | citation [74]/[75] (Levent Alpöge, RH proof 2026) | external personal site |
| L6 | `leanprover-community.github.io/blog/posts/riemann-hypothesis/` | citation context | external blog |
| L7+ | 30+ `doi.org/...` bibliography DOIs + ~90 arXiv abs links | references | bibliographic only |

No Hugging Face links. No other GitHub orgs. Single linked repo: **`simeonhellerman1-coder/emb-formal-verification`** → SOP-9/10 triggered.

## Depth 1 — SOP-9/SOP-10 on `simeonhellerman1-coder/emb-formal-verification`

Repo metadata (`gh api repos/...`): `private: false`, owner type **User** (not org), created 2026-12-29T20:05:28Z, pushed 2026-12-29T20:22:25Z, default branch `main`, 0 stars, 0 forks, 0 open issues, **no license**, description: "Formal verification of the existential modular bootstrap with sub-threshold prescriptive freedom, in Lean 4."

**SOP-9 — branches + PRs:**
- Branches: **exactly one** — `main` @ `86a9f5121ecbb9392c7ff9cf71806fb1e3c3c5e7` (unprotected). **Zero non-main branches.**
- Open PRs: **0**. PRs of any state: **0**.
- Commits (2): `b081ccc755ba` "Initial commit" (2026-12-29T20:05:30Z) → `86a9f5121ecb` "Publish standalone certified EMB library and reproducibility workflow" (2026-12-29T20:11:11Z).
- Release `v1.0.0` "existential modular bootstrap — certified formal verification v1.0.0" (2026-12-29T20:22:25Z), assets: `EMB-FV-r8.pdf`, `EMB-FV-r8.tex`.
- Actions: run `52604144475` "EMB library", status completed, conclusion **success**, head_sha `86a9f512...` (2026-12-29T20:11:19Z) — independently certifies the standalone repo.
- Root: `EMB.lean` (imports 30 modules), `EMB/` (Common.lean 27,816 B; GateD.lean 116,312 B; GateDE.lean 58,710 B; Schauder.lean 127,349 B; SchauderApply.lean 71,410 B; Principal.lean 21,435 B; dirs Foundations/, GateA/, GateB/, GateC/, GateE/, Integration/), `audit/` (Audit.lean, Usage.lean, targets.txt 52,738 B), `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `.github/`.
- README: principal theorem = `EMB.principal_result` in `EMB/Principal.lean`; modular completion = `WP14.Terminal.emb_modular_completion`; reproduce via `lake exe cache get && lake build EMB && lake env lean audit/Audit.lean && lake env lean audit/Usage.lean`; audit checks **1,202 named targets and axioms**.

## Depth 2 — SOP-10: all public repos of user `simeonhellerman1-coder` (4 total, all `isPrivate==false`)

| Repo | Created | Pushed | Description | Branches | PRs (any state) |
|---|---|---|---|---|---|
| `emb-formal-verification` | 2026-12-29T20:05Z | 2026-12-29T20:22Z | Lean 4 formalization of the principal result (linked from paper) | 1 (`main` @ 86a9f512) | 0 |
| `emb-lean-verification` | 2026-12-18T23:18Z | 2026-12-29T19:49Z | "some extemely boring research you wouldn't care about..." — the **certified development revision** (source of the standalone repo) | **15** (see below) | 0 |
| `schauder-lean` | 2026-12-29T20:40Z | 2026-12-29T21:01Z | "formalization of the Schauder fixed-point theorem in lean 4" — the fixed-point engine of the paper's proof | 1 (`main` @ 17e69dc9) | 0 |
| `souls` | 2026-12-11T04:10Z | 2026-12-17T12:45Z | "KAIROS institutional biographical archive" — unrelated to the paper | 1 (`main` @ 5f945a70) | 0 |

User account: created 2026-05-04, `public_repos: 4`, type User, no name set. Second author (Sage Xu) has no GitHub handle linked in the paper (email only: sage.xu.114514@gmail.com) — no SOP-10 expansion possible for them from public paper data.

### Depth 2a — `emb-lean-verification` non-main branches (SOP-9, 14 non-main + main)

| Branch | HEAD SHA (12) | Note |
|---|---|---|
| `main` | `a571e1be53dd` | "TP09 C03.1b R01 genuine carrier properties" (2026-12-22) |
| `tp12/emb02-r19-corrected` | `91530a4e40a2` | **certified development revision** — README of `emb-formal-verification` states source copied unchanged from commit `91530a4e40a2157567990db4dd3037bb4840df3d` |
| `tp11/emb01-r44-normalized` | `4f8fefb4c888` | earlier normalization round |
| `tp12-a/gate-b` | `fb8979a7c9e8` | gate B line |
| `tp12-b/gate-c` | `aa0e72305774` | gate C line |
| `tp12-c/gate-d` | `1a58f39d746c` | gate D line |
| `tp12-e/gate-e` | `7fad35db1528` | gate E line |
| `tp09/emb01-r01` | `3a24d8baa384` | TP09 round |
| `juliusz/schauder-publication` | `9b755bc3a899` | Schauder publication line |
| `juliusz/schauder-division-b` | `37776436081b` | Schauder division line |
| `juliusz/mini-a-brouwer` | `fbe207a26246` | mini-Brouwer line |
| `juliusz/mini-b-approximation` | `ef61ea0a13e8` | mini-approximation line |
| `minijules-d/schauder-modern` | `afa1333991bd` | modern Schauder line |
| `claude/integration` | `b48eb9521835` | integration line |
| `claude/paper-match` | `b48eb9521835` | paper-match line (same SHA as integration) |

Commit history on `main` uses TP09/TP11/TP12 round naming ("TP09 C03.1b R01 genuine carrier properties", "TP09 C02.4a R02 explicit empty-face substitution correction", …) — a multi-round certified development with gate structure (GateA…GateE) mirroring the paper's five steps A–E. Zero open PRs across all 15 branches.

### Depth 2b — `schauder-lean` (SOP-9)

Single branch `main` @ `17e69dc9e450`, 6 commits (2026-12-29T20:40→21:01Z): "Initialize Lake dependencies before standalone verification" → "Import certified standalone Schauder R14 and configure audit" → "Use certified Lean 4.19 axiom audit implementation for Schauder" → "Explain mathematical architecture and public interfaces" → "Polish public theorem docstrings…". Zero PRs. Created **after** `emb-formal-verification` (20:40 vs 20:05) — the Schauder fixed-point theorem (the paper's key functional-analytic tool, applied in Prop 2.1) was spun out as its own certified standalone repo the same day.

### Depth 2c — `souls`

Unrelated ("KAIROS institutional biographical archive", commits about "Tower III public historical record", "FV01 commission transcript"). Included for SOP-10 completeness; no connection to arXiv:2612.49072v1 found. Zero PRs, single branch.

## DAG summary (edges)

```
arXiv:2612.49072v1 (paper, 30 Dec 2026)
 ├── L1→ emb-formal-verification release v1.0.0 asset EMB-FV-r8.pdf   [companion document]
 ├── L2→ emb-formal-verification release tag v1.0.0
 ├── L3→ emb-formal-verification commit 86a9f512…  [== main HEAD, "verified revision"]
 ├── L4→ emb-formal-verification actions run 52604144475 [conclusion: success, same SHA]
 │        emb-formal-verification (public, User-owned, no license, 0 stars)
 │         ├── branch: main only; PRs: 0 open / 0 total
 │         ├── release v1.0.0 (EMB-FV-r8.pdf + .tex)
 │         └── README ──copied-unchanged-from──▶ emb-lean-verification@91530a4e40a2
 │                                                      (branch tp12/emb02-r19-corrected)
 │                                                      emb-lean-verification (public)
 │                                                       ├── 15 branches (14 non-main), 0 PRs
 │                                                       └── gates A–E ↔ paper steps A–E
 ├── (SOP-10 sibling) schauder-lean (public, 1 branch, 0 PRs)
 │        └── formalizes Schauder fixed-point theorem ← the Prop 2.1 engine
 ├── (SOP-10 sibling) souls (public, unrelated archive)
 ├── L5→ alpo.ge/remark.pdf (Alpöge RH remark, cited)
 └── L6→ leanprover-community.github.io RH blog (cited)
```

**Honest gaps:** (1) The Lean repos contain no LICENSE file — reuse rights unclear. (2) `gh api` shows 0 PRs everywhere; all development happened via direct branch pushes. (3) The Actions "success" run is self-hosted certification by the same author account — independent reproduction (`lake build EMB && lake env lean audit/Audit.lean`) has not been performed in this excavation. (4) No HF repo is linked; SOP-10 found no org account, only the single user.
