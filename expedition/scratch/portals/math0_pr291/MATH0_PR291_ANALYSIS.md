# MATH0 PR #291 — Full Portal Excavation, Exact Verification & SOP-27 Peel (LPI-200)

**Excavated:** 2026-12-20T06:54Z–~07:40Z (UTC) · **Excavator:** Mistral Vibe (autonomous session)
**Target:** `Foundation-0/math0` PR `#291` — "Prove Hasse–Weil over ℚ from a tenth of the weak BSD proof and bridge the pinned statement"
**Head:** `cd2afeb94a6dcb611016da22cff71effddb48080` (branch `claude/epic-rubin-pycmtg` → `main`), single commit, **+1,063/−0 across 16 files**
**Author:** `ahrazzle` (Ahraz) — body states: *"An AI coding agent did this work on 20 December 2026 at Ahraz's request. No person has reviewed it."*
**Scratch clone:** `scratch/portals/math0_pr291/pr291_repo` (isolated; `repos/math0` untouched)

---

## 0. Provenance Warning (SOP-10) — this is NOT independent peer input

1. **Same-author flood.** All 15 most recent PRs on `Foundation-0/math0` (#277–#291, opened 02:18Z–06:50Z on 2026-12-20, i.e. within ~4.5 hours) are authored by `ahrazzle`. PR #291 is one of a same-day AI-agent flood, not an independent peer review. Sibling PRs intersect our own active tracks: #290 "Fast JL Walsh-block" (cf. LPI-199 FastJL head-to-head), #288 "abc cost certificates" (cf. abc/curvature-rigidity track), #286/#284/#285 BSD-adjacent studies.
2. **Upstream is hours old.** `1337isnot1337/bsd-further` was **created 2026-12-20T03:28Z** — 3.5 h before this PR. Its README credits "Cinna Davis's AI-assisted reduction work" and states *"Verification is incomplete… The full proof and the independent comparator still need a complete replay."*
3. **Upstream-upstream already audited.** `openai/math` PR #10 (result 386, `da599f2c`, the proof bsd-further shortens) is our **Portal 718** (`frontier_portals.md:6282`): 23,659 files / +3.76M Lean lines, self-merged ~45 s after opening with 2 empty APPROVED reviews, author states *"I did not run Lean or Comparator locally"*, **never independently compiled**, with a live **T3 vacuity concern** (`∃ P : Picard, ∃ T : Kummer` quantifier-over-infrastructure pattern). PR #291 inherits every one of those risks.
4. **Zero community review.** 0 issue comments, 0 review comments, 0 reviews on PR #291 at excavation time. `reviewDecision: REVIEW_REQUIRED`.

**Consequence for framing:** the "peer" here is an AI agent working at the user's own request, building on an AI-assisted reduction of an uncompiled AI-formalization. The steelman must therefore separate (a) what is machine-checked here, (b) what is only claimed upstream, and (c) what nobody has checked anywhere.

---

## 1. Full-Text Excavation (K-11, zero skimming)

All fetched artifacts saved under `scratch/portals/math0_pr291/fetch/` (`pr_view.json`, `issue_comments.json` = `[]`, `review_comments.json` = `[]`, `reviews.json` = `[]`, `commits.json` (1 commit), `files.json` (16 files)).

### 1.1 The 16 changed files (all read in full)

| File | Lines | Content |
|---|---:|---|
| `studies/bsd-further-transfers/README.md` | 157 | Study account: 5 findings (2 machine-checked, 1 CI gate, 2 leads, 3 non-transfers) |
| `studies/.../bridge/WeakBSDBridge.lean` | 145 | Statement bridge + `freeRank_eq_finrank` + endpoint `run_cmd` checks |
| `studies/.../bridge/lakefile.toml` + `lean-toolchain` + `lake-manifest.json` | 23+1+106 | Pins: Lean `v4.33.1`, Mathlib `v4.33.1`, formal-conjectures `c77fdd4` (same as `lean/`) |
| `studies/.../hasse-weil/HasseWeilRat.lean` | 78 | Hasse–Weil over ℚ from 3 steps of the weak BSD proof; copies private `atlas_tune` from bsd-further |
| `studies/.../hasse-weil/Check.lean` | 19 | Restates theorem with Mathlib-only terms; `collectAxioms` allowlist; `#print axioms` |
| `studies/.../hasse-weil/lakefile.toml` + `lean-toolchain` + `lake-manifest.json` | 16+1+106 | Pins: Lean `v4.34.1`, bsd-further `1446e4a2e8e4e4ca21710aa47ace935c2db14e9f`, Mathlib `d13f23b` |
| `scripts/lean_closure.py` | 151 | Import-closure counter (regex header parser), `--tracked` orphan gate |
| `scripts/test_lean_closure.py` | 158 | 15 unittest cases incl. live math0-tree tests |
| `.github/workflows/bsd-further-transfers-ci.yml` | 95 | New workflow: bridge job (build + grep check + `leanchecker -v`) and hasse-weil job (pin check, closure count grep `1405 project modules, 188376 lines, 7211768 bytes`, from-scratch build, `Check.lean` + axiom grep) |
| `.github/workflows/lean.yml` | +5 | Shard 1 now runs `test_lean_closure.py` + `lean_closure.py --tracked` before installing Lean |
| `README.md` | +1 | Catalogue-adjacent bullet (explicitly **not** in catalogue) |
| `studies/bsd-further-transfers/.gitignore` | 1 | `.lake/` |

### 1.2 Exact core claims (verbatim from PR body / study README)

- **Bridge:** "`bridge/WeakBSDBridge.lean` proves that the later wording implies the pinned one. It also proves the converse, given Hasse–Weil and Mordell–Weil over ℚ. The later wording is a hypothesis in this file. So a checked proof of it would settle the statement math0 pins, and this file is not that proof."
- **Rank conversion:** "Mathlib `v4.33.1` has no lemma relating `AddCommGroup.freeRank` to `Module.finrank ℤ`. The file proves one." (`freeRank_eq_finrank`)
- **Hasse–Weil:** "`hasse-weil/HasseWeilRat.lean` runs those steps and stops. It imports 1,405 of the 14,016 modules, 188,376 of 1,925,837 lines." Pinned upstream `HasseWeil.exists_hasAnalyticContinuation_rat` is *"labelled 'research solved' and gives no proof"* (its proof is `sorry`).
- **Closure gate:** "All 266 modules pass today" (80,191 lines); on bsd-further at `1446e4a` the port "reports the same 14,016 modules, 1,925,837 lines and 73,680,086 bytes as the original."
- **Honest caveats (verbatim):** "Not checked: bsd-further's full proof has never been built end to end, by that project or here. Only the final Hasse–Weil module went through `leanchecker`." "Its statement was typed again by hand from the pinned one, so no machine has compared the two."

---

## 2. Exact Verification (Law 3)

### 2.1 Independent exact-ℚ Python verifier — `verify_pr291.py` (zero shared code)

Written from scratch at `scratch/portals/math0_pr291/verify_pr291.py` (SHA-256 `ba6d14f6a8afc3803262f64238e060ae609cff39c3b8a4bb6aa4c2add9d4fbda`): no import of `lean_closure.py`, no `re` module (own byte-level comment-depth scanner + hand tokenisation), integer-only arithmetic (0 floats), no bare `assert` (28 explicit `check()` calls), plus 3 negative controls (disallowed import flagged; orphan tracked file flagged; nested-comment import ignored).

**3× R4 runs** (`PYTHONDONTWRITEBYTECODE=1`): `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — **all rc=0, 28/28 checks PASS, identical results**:

| Check | Claimed | Independently verified |
|---|---|---|
| math0 closure from `Math0` | 266 modules / 80,191 lines / 3,771,320 bytes | **266 / 80,191 / 3,771,320** exact match |
| math0 tracked == reached (orphan gate) | all reachable | **266 == 266, diff = []** |
| `Math0.Statements` reaches all Statements files | yes | **110/110 files reached** |
| bsd-further full closure from `OAI.NumberTheory.BSD.WeakBSD` | 14,016 / 1,925,837 / 73,680,086 | **14,016 / 1,925,837 / 73,680,086** exact match |
| Hasse–Weil 6-root subset | 1,405 / 188,376 / 7,211,768 | **1,405 / 188,376 / 7,211,768** exact match |
| HW subset ⊆ full closure | yes | **confirmed, extra = []** |
| All 6 HW root modules exist at pin `1446e4a` | yes | **6/6 exist** |
| HEADs | `cd2afeb…` / `1446e4a…` | **exact match; bsd-further checkout unmodified** |
| Negative controls | must flag | **3/3 flag correctly** |

Log SHA-256s: `verify_r4__I__B.log` `bd846b08…6793`, `verify_r4__I__O__B.log` `469f71ab…e7`, `verify_r4__I__B__W_error.log` `8a78b321…0a8c`.

The PR's own suite also reproduces: `python3 -I -B scripts/test_lean_closure.py` → **Ran 15 tests, OK**; `lean_closure.py --allow … --tracked Math0` → "266 project modules, 80191 lines … All 266 tracked project modules are reachable."

### 2.2 Source-level kernel-hygiene scan of bsd-further at `1446e4a` (independent grep)

- **0 `sorry` tactics, 0 `admit` tactics, 0 `axiom` declarations, 0 `native_decide`** in the entire `OAI/` tree (14,028 `.lean` files). The 21 raw `admit` grep hits are English prose inside doc-comments ("placements admit a joint label").
- `set_option` hits in the 1,405-module HW subset are linter/`autoImplicit false` plus a handful of elaborator options (`backward.isDefEq.respectTransparency false`, `backward.inferInstanceAs.wrap.reuseSubInstances false`) — elaborator-side, not kernel soundness relaxations; the decisive gate remains `#print axioms` (below).
- No `unsafe`/`implemented_by`/`@[extern]` (one doc-comment mention of "unsafe" only).

### 2.3 Semantic claim checks against the pinned upstreams (live `gh api`)

- **formal-conjectures @ `c77fdd4`:** `FormalConjectures/Millennium/BSD.lean:73-75` — `@[category research open, AMS 11 14] theorem weak_birch_swinnerton_dyer_conjecture_rat : Weak ℚ := by sorry`. **Confirmed exactly as claimed.**
- **formal-conjectures @ `c77fdd4`:** `FormalConjectures/Wikipedia/HasseWeil.lean:109-112` — `@[category research solved, AMS 11 14] theorem exists_hasAnalyticContinuation_rat … := by sorry`. **Confirmed: labeled "research solved", proof is `sorry`, no linked formal proof.**
- **Mathlib `LFunction.lean` identity claim:** blob SHA `de7b33670abe4c6af2a0dcc6cdd1696f42ee5738` at **both** `v4.33.1` and `d13f23b` — **byte-identical, confirmed.** (Caveat stands: the files *beneath* it were not compared — by the PR's own admission.)
- **`openai/math` result 386 doc:** `lean/docs/386.md` exists at `da599f2c` (3,415 bytes) and references four preprints dated **December 19, 2026** (yesterday), claiming weak BSD rank equality, Sha finiteness, elliptic RH, function-field BSD, Tate divisors. Existence confirmed; truth of claims is exactly what Portal 718 found **unverified**.

### 2.4 Lean builds (local, isolated scratch clone)

- **Bridge** (Lean 4.33.1 / Mathlib v4.33.1 / formal-conjectures `c77fdd4`): local `lake exe cache get && lake build && lake env leanchecker -v WeakBSDBridge` — see §2.6 status.
- **Hasse–Weil** (Lean 4.34.1 / bsd-further `1446e4a` / Mathlib `d13f23b`): local `lake build HasseWeilRat` (1,405 modules from scratch) + `lake env lean Check.lean` (`#print axioms`) — see §2.6 status.
- **PR's own CI (GitHub runners, independent of both author and us):** job "Weak BSD statement bridge (math0's pins)" — **completed success in 4m42s** (includes `lake build`, the grep for `"weak BSD bridge: statement and axiom checks passed"`, and `lake env leanchecker -v WeakBSDBridge`; each step fails the job on non-zero exit). Job "Hasse–Weil over Q from 1,405 modules" — **in_progress** at excavation time.

### 2.5 What verification does NOT establish (law-3 boundary)

1. **Statement fidelity across Mathlib versions.** `HasseWeilRat`'s theorem statement was typed by hand; no machine has compared it to the pinned `HasseWeil.exists_hasAnalyticContinuation_rat` (different Mathlib commits make direct comparison impossible). Only the L-series *defining file* was confirmed byte-identical (§2.3); definitions beneath it were not compared.
2. **Full proof never built end-to-end by anyone.** The 14,016-module weak BSD proof has never been compiled start-to-finish (bsd-further README says so; PR body says so; Portal 718 says the upstream author never compiled at all).
3. **T3 fidelity of custom infrastructure.** Whether bsd-further's 14k modules of custom definitions (`Atlas`, `RADCOM`, `RankCircuits`, `Picard`/`Kummer` patterns flagged in Portal 718) faithfully represent standard mathematical objects is **unaudited**. A kernel-checked proof of a rigged or vacuous statement is still a proof of nothing about real L-functions.
4. **`leanchecker` coverage.** Run on the bridge module (CI) and claimed for the final HW module only — not on the 1,405 dependencies.

### 2.6 Build status at receipt time

(To be finalized — local bridge/HW builds and the PR's HW CI job were still running; see RECEIPT for final states.)

---

## 3. SOP-19 Turn-0 Domain-Stripped Interposition

Command: `python3 -I -B tools/portal_ingest_interpose.py --title "Foundation-0/math0 PR #291" --text "<Law-5 Stage-A stripped operator summary>" --json` → `scratch/portals/math0_pr291/interpose_pr291.json` (rc=0).

Stripped operators submitted (no BSD/L-function/elliptic labels): quantifier-shift bridge between two statement wordings (∀-witness vs ∃-witness) via uniqueness of continuations; rank-measure conversion lemma for finitely generated abelian groups; conditional converse given two existence hypotheses; prefix-extraction of a large proof's first three steps (matching cusp form → integral-transform continuation → Euler-factor identification) yielding a weaker standalone theorem from ~1/10 of the import closure; import-closure module/line/byte proof-size accounting; CI reachability gate for tracked files; three-axiom allowlist endpoint gating + independent kernel replay.

**Result: 2/7 pillars hit.**
- `pure_math_formal` (score 1, primitive `formal_lean_certificate`, term "axiom") — genuine but generic: matches our standing formal-verification culture (axiom allowlists, kernel replay), not any specific frontier theorem.
- `architecture_silicon` (score 1, term "kernel") — **false positive** from the phrase "kernel replay" in the stripped text.
- **Zero hits** on `optimization_quantization`, `bio_connectome`, `physical_engineering`, `verification_swarm`, `historical_heritage`.

**Cross-track convergence check (zero smuggling):** no exact-operator intersection with DAZE/LPI-195/LPI-197, abc/curvature-rigidity, continuum, FastJL, Steinke–Zakynthinou CMI, VP≠VNP, verge, or Bayt al-Ḥikma tracks. The only real convergence is with **Portal 718 / LPI-194** (same upstream family: `openai/math` #10 → `bsd-further` → this PR) and the generic pure-math formal-certificate pillar. RAG top hits were formal-Lean tracks (S192, S209 formal-conjectures, S203, S201) — culture-level, not operator-level.

---

## 4. SOP-27 Recursive Why-Peel & T1–T4 False-Bedrock Sieve

### 4.1 Peel of the core mechanism

**Why-1: Why does the bridge work?** Because meromorphic continuations are unique (identity theorem), "every continuation has order r" and "some continuation exists with order r" differ only by an existence hypothesis; and because for finitely generated abelian groups the two rank measures coincide (structure theorem: G ≅ ℤ^r ⊕ torsion).
**Why-2: Why is that bedrock solid?** Uniqueness of analytic continuation and the fg-ablian-group structure theorem are classical, independently in Mathlib (`Module.free_of_finite_type_torsion_free'`, `AddGroup.rank_spec`). **T1 verdict: genuine bedrock, not definitional shell.** The bridge's own logic is machine-checked against math0's pins (CI green).
**Why-3: Why might the Hasse–Weil extraction prove nothing?** It chains three bsd-further theorems (`RankCircuits.LT.modularity` → `BSD.RADCOM.C09.Energy.Elliptic.continuation` → Euler-factor comparison via copied-private `atlas_tune`). Each rests on 1,405 modules of **custom, unaudited infrastructure**. **T3 verdict: LIVE false-bedrock risk.** If any custom structure (Atlas, RADCOM circuits, the `∃`-over-infrastructure patterns Portal 718 flagged in the upstream) is vacuously satisfiable or definitionally rigged, the kernel accepts a proof of a statement that does not describe real L-functions. Nobody — author, bsd-further, upstream, or we — has audited definitional fidelity.
**Why-4: Is there circularity?** The extraction uses "modularity" from the same custom library that defines its own cusp forms/Euler factors; if those definitions are self-consistent but disconnected from standard modular-forms theory, the chain is internally circular w.r.t. mathematics (though not w.r.t. Lean's kernel). **T4 verdict: cannot be excluded without a source-level fidelity audit; the hand-typed statement (§2.5.1) compounds it.**
**T2 verdict (unproven hypotheses):** honestly discharged — the PR repeatedly and verifiably states the bridge is conditional (`ExistsForm` is a hypothesis) and that the full proof was never built. No smuggled unproven assumption *inside the PR's own four theorems* (axiom allowlist enforces this mechanically).

**Peel of the import-closure metric:** why does "a tenth of the proof" matter? It measures source reachability, not mathematical depth. As an engineering hygiene gate (orphan-file detection) it is **genuine and verified** (§2.1, negative controls have teeth). As evidence about proof size it is a proxy — the PR itself says "The counts measure source length and nothing else." **T1 verdict: genuine as hygiene, false bedrock if read as mathematical substance.**

### 4.2 Bedrock verdict summary

| Component | T1–T4 verdict |
|---|---|
| Quantifier-shift bridge + rank conversion | **Genuine bedrock** (classical theorems, machine-checked, CI-confirmed) |
| Orphan-file CI gate | **Genuine** (engineering; independently reproduced with teeth) |
| Import-closure counts | Genuine as hygiene; proxy only as "proof size" |
| Hasse–Weil-from-1/10 extraction | **Conditional on unaudited T3/T4 fidelity of bsd-further infrastructure** — the single live false-bedrock risk |
| Upstream weak BSD proof (14,016 modules) | **Unverified everywhere** (never built end-to-end; Portal 718: author never compiled) |

---

## 5. Steelman (Law 2/2b) — prototype friction vs true structure

**True mathematical structure (worth keeping regardless of provenance):**
1. The statement bridge is real, useful mathematics: it converts any future checked proof of the newer weak-BSD wording into a settlement of the statement math0 actually pins, and isolates exactly which extra hypotheses the converse needs (Hasse–Weil + Mordell–Weil).
2. `freeRank_eq_finrank` fills a genuine Mathlib v4.33.1 gap — a clean, reusable lemma.
3. The orphan-file gate closes a real verification hole in math0's CI (a proof file that is never imported is never built and never audited). This alone justifies the PR's `scripts/` + `lean.yml` changes independent of everything BSD-related.
4. If bsd-further's proof is faithful, deriving Hasse–Weil over ℚ from ~10% of the modules is a genuine reduction result and a big deal: the pinned upstream labels Hasse–Weil "research solved" with `sorry`.

**Prototype friction (do not mistake for structure):**
1. Hand-typed statement, never machine-compared across Mathlib commits (§2.5.1).
2. `leanchecker` on final modules only; full proof never built end-to-end by anyone.
3. Same-author AI flood (15+ PRs / 4.5 h), zero human review anywhere in the chain; bsd-further created 3.5 h before this PR; upstream preprints dated yesterday.
4. Portal 718's unaddressed T3 vacuity concern propagates undiminished into this PR's Hasse–Weil claim.

---

## 6. SOP-22 Unlock Horizon (U-1..U-5) & recommended strikes

- **U-1 (highest-leverage theorem):** end-to-end kernel compilation of all 14,016 bsd-further modules with `#print axioms` on the final weak BSD theorem. Nobody has done this. If it compiles clean, weak BSD (rank half) over ℚ is formally settled *subject to* U-3. Est. 50–100 GB disk, hours of compute (Portal 718 U-3a).
- **U-2 (formalization):** machine-compare the hand-typed `HasseWeilRat` statement against the pinned formal-conjectures statement (port one side across the Mathlib version gap), closing §2.5.1.
- **U-3 (strengthening / audit):** source-level fidelity audit of bsd-further's custom infrastructure (`Atlas`, `RADCOM`, `RankCircuits`, `Picard`/`Kummer` patterns) for vacuity/rigging — the T3 gate. Highest value per hour; inherits Portal 718 U-3c.
- **U-4 (collaboration follow-up):** respond on PR #291 with this verified synthesis (do **not** merge yet: statement not machine-compared, not in catalogue, REVIEW_REQUIRED); per LPI-196, file claim-issues before any heavy work inside `bsd-further`; monitor the in-progress HW CI job.
- **U-5 (leads, not immediate):** Tunnell converse and Goldfeld conjecture each still need large formal proofs (Waldspurger's formula; Smith's 2025 theorem). Record as leads only.

**Top 3 immediate strikes:**
1. **Confirm the Hasse–Weil build triply** (author's machine claim + GitHub CI job in progress + our local from-scratch build of the 1,405 modules with `#print axioms` = 3 standard axioms). If all three agree, the extraction is as verified as anything in this ecosystem ever gets — while still conditional on U-3.
2. **T3 fidelity audit** of the 1,405-module subset's load-bearing definitions (start with `Atlas`/`AtlasEuler`, `RankCircuits.LT.modularity`'s statement, and the `C09.Energy` continuation module) — the one check that converts "kernel-accepted" into "mathematically meaningful."
3. **Preregister the full 14,016-module end-to-end build** (U-1) as an experimentation-queue row with disk/compute budget, gated on the LPI-196 claim-issue-first protocol for any work inside `bsd-further`.

---

## 7. Ledger Capture (SOP-7/SOP-12)

- `cartography/PI_INBOX.jsonl`: LPI-200 appended (ACTIVE).
- `cartography/PI_IDEAS_LEDGER.md`: LPI-200 entry appended.
- `cartography/frontier_portals.md`: Portal entry appended (cross-referenced to Portal 718 and LPI-194).
- `cartography/EXPERIMENTATION_QUEUE.md`: `EXP-Q-LPI200-MATH0-PR291-BSD` row added; WIP 23/25 → **24/25 ≤ 25** (no 1-for-1 closure needed).
- `verification/AUDIT_LOG.md`: LPI-200 audit entry appended.
- **No merge, no comment, no push to PR #291** — synthesis presented for PI decision first, per task instruction.

---

## Appendix A — File hashes (SHA-256)

```
ba6d14f6a8afc3803262f64238e060ae609cff39c3b8a4bb6aa4c2add9d4fbda  verify_pr291.py
27273215898c418a71285735a5100ff45674af18991b7ea10ce2d3c200c087ce  pr291_repo/scripts/lean_closure.py
4921260b05e8b152473719f9dc4e2539fff793f20b7d5ee2d27bc805c92aa7fe  pr291_repo/scripts/test_lean_closure.py
0e6d5b1071815d7b58e0482c0d2483c1b9ae2263b36bce19f32e20e06528d3c3  pr291_repo/.../bridge/WeakBSDBridge.lean
538dcde960f56fb9abf58d0ec2312a01fdc9bb1e086a0a15703388a71f863cb7  pr291_repo/.../hasse-weil/HasseWeilRat.lean
71e500ec9ffcb7ce867ee25feff89cbb2d456adde885435656136b4ac016d2c3  pr291_repo/.../hasse-weil/Check.lean
bd846b088bfa71bfd86277c42c3268e57399390cd62489a55fdd1611cab96793  verify_r4__I__B.log
469f71ab772c517aafeaef0874bb7e61ba5b62c2bbc253ac49a9ef68a27af9e7  verify_r4__I__O__B.log
8a78b32144a61ae5b89f6fd32103fb758a454174e021aa0844366edf68120a8c  verify_r4__I__B__W_error.log
```

## Appendix B — Artifact locations

- Fetches: `scratch/portals/math0_pr291/fetch/*.json`
- Isolated PR clone: `scratch/portals/math0_pr291/pr291_repo` (HEAD `cd2afeb`)
- bsd-further @ `1446e4a`: `scratch/portals/math0_pr291/bsd-further`
- Independent verifier + 3× R4 logs: `scratch/portals/math0_pr291/verify_pr291.py`, `verify_r4_*.log`
- Interposition JSON: `scratch/portals/math0_pr291/interpose_pr291.json`
- This analysis + receipt: `scratch/portals/math0_pr291/MATH0_PR291_ANALYSIS.md`, `RECEIPT_MATH0_PR291_EXCAVATION.md`
