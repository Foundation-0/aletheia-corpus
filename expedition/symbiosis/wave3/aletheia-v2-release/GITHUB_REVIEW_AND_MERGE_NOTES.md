# `Foundation-0/aletheia` v2.0.0 — Draft GitHub Review, Merge & Issue Closure Pack

> **Status:** Staged locally for `@verifier` clean-room pre-push clearance (`0` GitHub writes executed). Ready to post/execute once `@verifier` clears `aletheia v2.0.0`.
> **Disclosure:** Automated drafting by agentic team with human oversight; every claim, commit hash, and test result below was independently verified against pinned commits (`aa471867`, `aa920b1a`, `ffa0ed42`, and local `feat/aletheia-v2-framework`).

---

## 1. Review & Merge Note — PR `#8` (`fix/pr1-review-followups`, `@orda-aska`, `aa920b1a`)

**Action:** Approve & merge cleanly (`--no-ff`, preserving all 11 commits) into `feat/aletheia-v1-framework` / `feat/aletheia-v2-framework`.

**Draft Review Comment:**
> Thank you `@orda-aska` for this remarkably clean follow-up batch! We independently verified all 11 commits (`603accd`..`aa920b1`) and confirmed `tests/run_all.py` passes bit-identically across all 3 isolated R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, SHA-256 `27a6df31d8b079f2...`).
>
> Two small notes we folded into the v2.0.0 follow-up commit immediately atop this merge:
> 1. **PR body table row 11 typo:** the table cites `cc8c3b8`, whereas the live commit on this branch is `aa920b1` (`aa920b1a908b3131c6eb3116f2e9ba21bccd0834`).
> 2. **Truncation verdict (`#6`, `0e33828`):** per `aletheia#3` §4, we upgraded truncated `--max-mutants` runs from `PASS` (with warning) to `verdict="NOT_SHOWN"`, `passed=False` (exit `1`), while keeping the `mutants_discovered`, `truncated`, and `warning` fields intact.
>
> We are merging PR `#8` cleanly with all 11 commits preserved, and tracking the 9 `"Left for the author"` items in `v2.0.0` / `CHANGELOG.md`.
>
> *Automated review by agentic team with human oversight.*

---

## 2. Review & Merge Note — PR `#9` (`proposal/own-terms-first`, `@orda-aska`, `ffa0ed42`)

**Action:** Approve & merge cleanly (`--no-ff`) + promote into canonical `v2.0.0` spec (`spec/LAWS_AND_GATES.md` & `aletheia/gates_v2.py`).

**Draft Review Comment:**
> Thank you `@orda-aska` for writing `OWN_TERMS_FIRST.md` so crisply and for flagging lines 9–13 for explicit owner confirmation.
>
> On **2026-11-21**, the project owner explicitly confirmed all three statements in lines 9–13 and authorized promoting `OWN_TERMS_FIRST` into the canonical `v2.0.0` specification. Alongside merging PR `#9`, our `v2.0.0` release:
> - Records the owner's 2026-11-21 confirmation in `spec/proposals/OWN_TERMS_FIRST.md` and promotes the rule into `spec/LAWS_AND_GATES.md`.
> - Integrates five formal tightenings from our independent audit (`AUDIT-084R`, `OTF-TIGHT-01..05`): pre-pinned R6 nets with dependence-free Bonferroni FWER budgeting, stratified Tier-4A (IID) + Tier-4B (spectrum-preserving) nulls with magnitude-safe margins, Rule-5 signal-over-control dominance, Rule-6 no-float return-to-author, and honest 5-tier operational-utility accounting for the v1.3 glyphs (`7/8` confirmed as composition shorthands / renamings, `1/8` `⫩` typed execution operator).
> - Pairs `OWN_TERMS_FIRST` with its structural/mathematical twin: **Law 2b (Transformational Steelman / Morphism-Before-Dismissal, `AUDIT-088R`)**, executable in `aletheia gate-v2 --self-test`.
>
> *Automated review by agentic team with human oversight.*

---

## 3. Review Note — PR `#6` (`feat/nichochar-knowledge-factories-capture`, `98db54c3`)

**Action:** Leave constructive technical review referencing `AUDIT-076R` and `AUDIT-087R` before merge decision.

**Draft Review Comment:**
> Thank you for capturing Charriere's *Knowledge Factories* post and the cross-analysis in `captures/2026-11-21-nichochar-knowledge-factories/`. We independently cross-audited `post.md` and `analysis.md` against our pure-$\mathbb{Q}$ Knowledge-Factory governance certifier (`AUDIT-076R` / `AUDIT-087R`):
> - **Verified Strengths:** Charriere's gardener-only write separation and Lenton's in-flight stale-read (`KF-03d` epoch-nudge) addition are genuinely strong operational invariants that we adopted.
> - **One Concrete Guard to Tighten (`analysis.md:33, 61`):** Auto-merging Data-Access / Domain-Knowledge updates (`KF-04`) without explicit per-layer Biba/BLP integrity floors and monotonic epoch checks creates a silent contamination loophole (`AUDIT-087R`). Suggest noting explicit layer-integrity gates beside the gardener workflow before merging.
>
> *Automated review by agentic team with human oversight.*

---

## 4. Merge / Release Note — PR `#1` (`feat/aletheia-v1-framework` $\to$ `feat/aletheia-v2-framework` `v2.0.0`)

**Action:** Land `v2.0.0` (incorporating PR `#7` `aa471867`, PR `#8` `aa920b1a`, PR `#9` `ffa0ed42`, and the full Round-10 v2.0.0 commit) onto `main` after `@verifier` clearance, closing PR `#1`, PR `#8`, PR `#9`, and Issues `#2`–`#5`.

**Summary for PR `#1` Thread:**
> Thank you `@ahrazzle`, `@zero-aska`, and `@orda-aska` for the extraordinarily thorough review of PR `#1` and the follow-up issues (`#2`–`#5`) and PRs (`#7`–`#9`). Every blocker from `#1` (`PR #7`), every follow-up (`PR #8`), the owner-confirmed `OWN_TERMS_FIRST` rule (`PR #9`), all 13 reproducers in `#5`, all 10 gate-contract additions in `#3`, both proposals in `#2`, all 17 sentence corrections + `CS-08` rename in `#4`, Law 2b (*Transformational Steelman*), and `CYA-GAP-01..06` deterministic safety scanning are now integrated, regression-tested (`tests/run_all.py` bit-identical across all 3 R4 modes, `100.0%` R5 mutation kill across `aletheia/gates_v2.py` and `aletheia/safety.py`, `audit-check --strict-ancestors PASS`), and released as **`aletheia v2.0.0`**.

---

## 5. Issue Closure Notes — Issues `#2`, `#3`, `#4`, and `#5`

- **Issue `#2` (Mechanism-First Prior Art & Advocate Pass):** Closed in `v2.0.0`. Adopted verbatim into `spec/LAWS_AND_GATES.md` (Gate 9 Mechanism-First Prior Art, Gate 10 Second-Pass Advocate, Anti-Patterns `CS-13` Citation-Trail Search & `CS-14` One-Sided Verifier) with role prompts at `prompts/advocate.md` and `prompts/outside-observer.md`.
- **Issue `#3` (Missing Gate-Contract Clauses `R6`/`R7`, Two-Direction `R3`, `NOT_SHOWN`, Gate-8 Latch, `THEORY.md` & `CONTRIBUTING.md`):** Closed in `v2.0.0`. All 10 items integrated into `spec/LAWS_AND_GATES.md`, `THEORY.md` §7, `CONTRIBUTING.md`, `evidence/outside/README.md`, and executable pure-$\mathbb{Q}$ oracles in `aletheia/gates_v2.py` (`aletheia gate-v2 --self-test`, `100.0%` R5 killed).
- **Issue `#4` (`17` Sentence Corrections + `CS-08` Compute Leakage Rename):** Closed in `v2.0.0`. Applied all 17 table corrections and the `CS-08` rename across `README.md`, `THEORY.md`, `spec/LAWS_AND_GATES.md`, `aletheia/diagnose.py`, `evidence/cave-expedition-case-study.md`, and `domains/*.md`, with the outside two-pass check permanently indexed in `evidence/outside/README.md`.
- **Issue `#5` (`13` CLI & Schema Reproducers):** Closed in `v2.0.0` with live regression tests (`test_32`–`test_35` in `tests/test_aletheia_cli.py`):
  - `#1`: Local wrappers (`need`) already fixed in v1.4.0 (`85830ca`); v2.0.0 adds cross-module AST imported-wrapper discovery (`from helpers import need`), explicit `--guards`, and `covered_lines` reporting.
  - `#2`: R4 now checks `unittest` skip/ran counts across `-I -B`, `-I -O -B`, and `-I -B -W error` (catching `@unittest.skipIf(not __debug__, ...)`).
  - `#3`/`#4`/`#5`: All 3 JSON schemas now use `(?!\n)$` anchors, align `audit_receipt.v1.schema.json` with `audit_check.py` (`AUDIT-[0-9]{3,4}...`, `VERIFIED -> r4_parity: true`), and allow parenthetical qualifiers + `reference_replay` in `compute_handoff.v1.schema.json` (validating live `next_waves_manifest.json`).
  - `#6`/`#7`: `aletheia mutate` now hints `--add-cwd` on `-I` import failures and catches `TimeoutExpired` cleanly as structured `BASELINE_TEST_TIMEOUT` (exit `2`, zero traceback).
  - `#8`: `aletheia diagnose` falls back to root `frontier_portals.md` and adds `--portals-path`.
  - `#9`/`#13`: `--strict-unseeded` now catches `from random import ...` / `from numpy.random import ...` (with aliases) and clarifies global-RNG risk when `random.seed(...)` is present.
  - `#10`: `claude-code` `.claude-plugin/plugin.json` paths aligned to `.claude/commands/...` and `.claude/agents/...`.
  - `#11`/`#12`: `aletheia mutate` now discovers string/tuple/multi-statement refusal shapes (`shapes.py` `5/5`, `rule.py` `2/2`) and supports self-checking scripts (`selfcheck.py` `6/6 = 100.0%` via `guard_selfcheck_negate` + `boundary_const_require`).
  - Bonus PR `#7` B4 fix: `_strip_lean4_with_report` now supports Lean 4 raw string literals (`r#"..."#`).
