# RECEIPT — math0 PR #291 Excavation (LPI-200) — 2026-12-20

**Target:** `Foundation-0/math0` PR `#291` · **Author:** `ahrazzle` (AI-agent work "at Ahraz's request", no human review) · **Branch:** `claude/epic-rubin-pycmtg`→`main` · **Head:** `cd2afeb94a6dcb611016da22cff71effddb48080` · **1 commit, +1,063/−0, 16 files, 0 comments, 0 reviews, REVIEW_REQUIRED**
**Title:** "Prove Hasse–Weil over ℚ from a tenth of the weak BSD proof and bridge the pinned statement"

**Core claims (verbatim):** "`bridge/WeakBSDBridge.lean` proves that the later wording implies the pinned one… The later wording is a hypothesis in this file… this file is not that proof." · "`hasse-weil/HasseWeilRat.lean` runs those steps and stops. It imports 1,405 of the 14,016 modules, 188,376 of 1,925,837 lines." · "Mathlib `v4.33.1` has no lemma relating `AddCommGroup.freeRank` to `Module.finrank ℤ`. The file proves one." · "Not checked: bsd-further's full proof has never been built end to end, by that project or here."

**Provenance warning (SOP-10):** all 15 latest math0 PRs (#277–#291, 4.5 h) are same-author `ahrazzle` AI PRs; `bsd-further` created 3.5 h before this PR ("AI-assisted", self-declared "Verification is incomplete"); upstream `openai/math`#10 = Portal 718 (self-merged 45 s, never compiled by author, T3 vacuity risk). **Not independent peer input.**

**Verification (Law 3):**
- Independent zero-shared-code exact verifier `verify_pr291.py` (sha256 `ba6d14f6…d4fbda`): **28/28 checks × 3× R4 (`-I -B`/`-I -O -B`/`-I -B -W error`) all PASS rc=0** — math0 266 modules/80,191 lines/3,771,320 bytes, tracked==reached; bsd-further@`1446e4a` full 14,016/1,925,837/73,680,086; HW subset 1,405/188,376/7,211,768 (⊆ full); 3 negative controls flag correctly. Log sha256s `bd846b08…`/`469f71ab…`/`8a78b321…`. PR's own 15 tests OK.
- Source scan: **0 `sorry`/`admit`/`axiom`/`native_decide`** in all 14,028 bsd-further `.lean` files.
- Live pins confirmed: weak BSD @`c77fdd4` = `research open`+`sorry`; HasseWeil = `research solved`+`sorry`; Mathlib `LFunction.lean` blob identical at `v4.33.1`/`d13f23b`.
- Lean: PR CI **bridge job GREEN 4m42s** (build + axiom-check grep + `leanchecker -v`). Local builds: bridge (Lean 4.33.1) and HW from-scratch 1,405 modules (Lean 4.34.1) — final states below.
- **Not established:** HW statement hand-typed, never machine-compared to pinned upstream; definitions beneath `LFunction.lean` uncompared; full 14,016-module proof never built end-to-end by anyone; T3 fidelity of custom infrastructure unaudited.

**SOP-19 interposition** (`interpose_pr291.json`): 2/7 pillars — `pure_math_formal` (genuine-generic, "axiom"), `architecture_silicon` (false positive, "kernel"). **Zero exact-operator convergence** with DAZE/LPI-195/197, abc, continuum, FastJL, CMI, VP≠VNP, verge, Bayt al-Ḥikma.

**SOP-27 bedrock peel (T1–T4):** bridge + `freeRank_eq_finrank` + orphan CI gate = **genuine bedrock** (machine-checked, CI-confirmed). HW-from-1/10 extraction = **T3/T4 LIVE gap** — conditional on unaudited fidelity of bsd-further custom definitions (inherits Portal 718 vacuity risk). Import counts = genuine hygiene, proxy only as proof size. T2 honestly discharged.

**Top 3 follow-up strikes:** (1) triple-confirm HW build (local + PR CI + author) with `#print axioms` = `[propext, Classical.choice, Quot.sound]`; (2) T3 source-level fidelity audit of the 1,405-module subset's load-bearing definitions (Portal 718 U-3c); (3) preregister full end-to-end 14,016-module kernel build (est. 50–100 GB, LPI-196 claim-issue-first). **No merge/comment/push on PR #291 before PI review.**

**Lean build final states:** (appended at completion — see below)

**Ledger:** `PI_INBOX.jsonl` LPI-200 (202 lines valid JSONL) · `PI_IDEAS_LEDGER.md` · `frontier_portals.md` Portal 720 · `EXPERIMENTATION_QUEUE.md` `EXP-Q-LPI200-MATH0-PR291-BSD` (WIP **24/25**) · `verification/AUDIT_LOG.md`. Full analysis: `scratch/portals/math0_pr291/MATH0_PR291_ANALYSIS.md`.
