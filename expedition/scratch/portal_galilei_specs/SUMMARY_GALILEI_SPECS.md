# SUMMARY: Galilei "Who Specs the Provers?" — Coordinator Ingestion (≤35 lines)

**Portal:** galilei.com/research/who-specs-the-provers/ (2026-12-16, Galilei Labs)
**Thesis:** Verified kernels for Lean/Rocq exist but NONE had a clear specification. Rocq4All is the first checker with all 4 guarantees: Specification + Consistency + Soundness + Completeness. The typing judgment `Γ ⊢ t : T` AS an inductive predicate IS the spec. Gödel draws the line: `kernel_correct` (↔) is provable; consistency needs an external set-theoretic model.

**4-Axis Failure Taxonomy (Fig 1):** Lean/Rocq kernels (no spec). Lean4Lean (partial spec, no inductives). con-leche (consistency✓ via model but NO spec → optimizations can silently reject valid terms — critical blind spot). MetaLean (sound✓ but incomplete → declines real Mathlib). MetaRocq (sound✓+complete✓ but no consistency model). Only Rocq4All has all 4.

**Key Empirical Data (Fig 2):** Rocq4All(fast) checks full Mathlib in 54m17s vs Lean kernel 45m14s (1.2×). CSLib 19m41s vs 8m42s. GRH 44m44s vs 46m33s. MetaLean DECLINED on all three libraries. Rocq4All(safe) 10–18× slower.

**Lean-Specific Barrier:** Typing judgment is a nested inductive type that Lean's positivity checker REJECTS. Why Rocq4All is in Rocq, not Lean.

**Outbound Repos (SOP-9/10):** MetaRocq/Rocq4All (45★, 100+ branches, 16 PRs), MetaRocq/metarocq (576★, 72 branches, 21 PRs), digama0/lean4lean (300★, 18 branches, 33 PRs), leanprover/con-leche (227★, 45 `agent/*` branches, 6 PRs), intgrah/metalean (22★, 4 branches). 11 authors, 13 papers, 5 kernel-bug blog posts. Full DAG in `LINK_DAG.json`.

**Self-Audit — Where We CLOSE Galilei's Modes:**
- R4_AST_LEAN_HYGIENE §3: NonVacuity checks, explicit witnesses, zero-axiom enforcement → closes vacuous hypotheses + axiom smuggling.
- lean_guard.md: `leanchecker --fresh RC=0` + `VerifyAxioms.lean` → closes unverified optimization (partially).
- PREREG/STAGE1_VERDICT parity (R4 §4) → closes definition drift.
- math0#191 files: explicit imports, `autoImplicit false`, honest docstring scoping → good spec hygiene.

**Self-Audit — GENUINE BLIND SPOTS:**
1. No machine-checked spec-to-informal binding (docstring ↔ formal statement). Galilei's `kernel_correct` is exactly this; we lack it.
2. No completeness guarantee — our formalizations could be vacuously weak (trivialized statements).
3. No mechanized set-theoretic consistency model — we inherit Mathlib/Lean kernel trust (same position Galilei criticizes in Lean4Lean).
4. No optimization-invariance proof — `leanchecker --fresh` passing doesn't prove an optimization didn't silently weaken the statement (con-leche blind spot applies to us).

**Gestalt Peel (SOP-27):** Q1 Attractor: semantic witnessability under bidirectional checking — typing judgment as single object = spec + verification target + consistency anchor. Q2 Erasure Boundary: kernel verification ends at the specification itself; formal rules → informal math intent is irreducibly ambiguous. Q3 Dual Pistons: (1) Positive = completeness (traps over-restrictive specs); (2) Negative = soundness (traps vacuous specs). Empty Slots: (a) spec-informal alignment checker, (b) completeness mutation oracle, (c) optimization-invariance prover, (d) transitive-closure axiom auditor.

**SOP-19 Interposition:** 2/7 pillars hit. `pure_math_formal` (score 1) = GENUINE resonance. `architecture_silicon` (score 1, "kernel") = lexical coincidence (rejected). `verification_swarm` = FALSE NEGATIVE (conceptual overlap high but lexical patterns missed it). RAG: 8 hits, all our own Lean/formalization tracks.

**Top 2 Next Actions:**
1. Build `spec-alignment` auditor for `aletheia audit-check --lean-audit`: parse docstrings vs formal statements + trace full transitive import axiom closure. Kill gate: run against math0#191 files.
2. Extend `aletheia mutate` with `--spec-completeness` mode: generate well-typed statement variants, verify proofs fail for the right reason. Kill gate: run against `AbcSharp70.lean`.

**Artifacts:** `REPORT_GALILEI_SPECS.md` (full), `LINK_DAG.json`, `INTERPOSE_GALILEI.json`, `source.md`, `article_text.txt`, `raw_portal.html` — all in `scratch/portal_galilei_specs/`.
