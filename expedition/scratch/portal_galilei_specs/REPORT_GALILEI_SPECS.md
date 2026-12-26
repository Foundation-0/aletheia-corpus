# REPORT: Galilei "Who Specs the Provers?" — Full Portal Excavation

**Portal:** `https://galilei.com/research/who-specs-the-provers/`
**Date:** 2026-12-16 | **Author:** Galilei Labs | **Method:** Aletheia Laws 1–5 + SOPs 9, 10, 16, 18, 19, 27, 28
**Workspace:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/`

---

## 1. Core Thesis (Own Terms First — Stage A)

The article's central claim is razor-sharp:

> **Verified kernels for Lean and Rocq exist, but NONE came with a clear specification.**
> Rocq4All is the first proof checker that is simultaneously **fully specified**, **consistent**, **sound**, AND **complete** — for both Lean and Rocq.

The governing principle is **"Specification First"**: the typing judgment `Γ ⊢ t : T`, defined as an inductive predicate inside the proof assistant itself, IS the specification. Everything else — the checker algorithm, caching, lazy unfolding, optimized data structures — is proven correct *against* this specification via:

```rocq
Theorem kernel_correct : ∀ t T, kernel empty_context t T = true ↔ empty_context ⊢ t : T.
```

**Gödel's second incompleteness theorem draws the line precisely where they want it:** you cannot prove `consistency : ¬ (∃ t, empty_context ⊢ t : False)` from within (that would require extra assumptions), but you CAN prove `kernel_correct` — a statement about provability, not about consistency. Consistency is discharged separately via a **set-theoretic model**. The specification is "the one thing that cannot be proven correct from within" — *all you need is the specification.*

---

## 2. Failure-Mode Taxonomy (The 4-Axis Matrix, Figure 1)

The article evaluates 7 checkers across 4 guarantees:

| Checker | Language | Specification | Consistency | Soundness | Completeness |
|---|---|---|---|---|---|
| Lean kernel | Lean | ✕ | ✕ | ✕ | ✕ |
| Rocq kernel | Rocq | ✕ | ✕ | ✕ | ✕ |
| Lean4Lean | Lean | Partial¹ | ✕ | Partial¹ | ✕ |
| con-leche | Lean | ✕ | ✓ | ✕ | ✕ |
| MetaLean | Lean | Partial² | ✓ | ✓ | ✕ |
| MetaRocq | Rocq | Partial³ | ✕ | ✓ | ✓ |
| **Rocq4All** | **Lean + Rocq** | **✓** | **✓** | **✓** | **✓** |

¹ Lean4Lean: no inductive types in spec; soundness proof WIP.
² MetaLean: no nested inductive types.
³ MetaRocq: no extensional rules (eta for functions) — conversion is untyped.

### Mapped to Our Failure-Mode Vocabulary

| Galilei Failure Mode | Our Taxonomy Equivalent | Severity |
|---|---|---|
| **No specification** (Lean/Rocq kernels, con-leche) | Vacuous hypotheses — nothing to verify against | Critical |
| **Partial specification** (Lean4Lean, MetaLean, MetaRocq) | Definition drift — spec gaps = unverified regions | High |
| **Consistency without soundness** (con-leche) | Spec-to-informal misalignment — model exists but no typing spec to check against | High |
| **Soundness without completeness** (MetaLean) | Over-restrictive spec — valid proofs rejected | Medium |
| **Soundness+Completeness without consistency** (MetaRocq) | Axiom smuggling risk — no model to catch inconsistency | High |
| **Optimization blind spot** (con-leche) | "Preserving consistency does not guarantee preserving the set of accepted terms" — optimizations can silently reject valid terms, only caught by regression suites | Critical |

### The con-leche Blind Spot (Direct Quote)

> "Preserving consistency does not by itself guarantee that an optimisation preserves the set of accepted terms. The con-leche approach is **blind to optimisations that start rejecting valid terms**, a risk that can only be mitigated by large regression test suites. This is where Rocq4All provides stronger guarantees: because each optimised checker is proven both sound *and* complete, an optimisation is guaranteed to accept exactly the same terms as before, just faster."

This is the single most important engineering insight in the article for our stack.

---

## 3. Empirical Performance Data (Figure 2)

Setup: Lean 4.35.0, one worker, full unfiltered export. Measured 10–14 Dec 2026.

| Library | Checker | Result | Total | Parsing | Translation | Checking |
|---|---|---|---|---|---|---|
| CSLib | Lean kernel | Accepted | 8m42s | 1m22s | — | 7m20s |
| CSLib | con-leche | Accepted | 4m39s | 14s | — | 4m25s |
| CSLib | Rocq4All (fast) | Accepted | 19m41s | 1m33s | 6m0s | 12m7s |
| CSLib | Rocq4All (safe) | Accepted | 2h35m14s | 2m15s | 8m47s | 2h24m12s |
| CSLib | MetaLean (fast/safe) | **Declined** (nested inductive / literal) | — | — | — | — |
| Mathlib | Lean kernel | Accepted | 45m14s | 3m42s | — | 41m29s |
| Mathlib | con-leche | Accepted | 15m9s | 34s | — | 14m34s |
| Mathlib | Rocq4All (fast) | Accepted | 54m17s | 3m46s | 16m48s | 33m42s |
| Mathlib | Rocq4All (safe) | benchmark in progress | — | — | — | — |
| Mathlib | MetaLean (fast/safe) | **Declined** | — | — | — | — |
| GRH | Lean kernel | Accepted | 46m33s | 2m36s | — | 42m47s |
| GRH | con-leche | Accepted | 13m6s | 25s | — | 12m42s |
| GRH | Rocq4All (fast) | Accepted | 44m44s | 1m53s | 13m16s | 28m46s |
| GRH | Rocq4All (safe) | benchmark in progress | — | — | — | — |
| GRH | MetaLean (fast/safe) | **Declined** | — | — | — | — |

**Key takeaway:** Rocq4All (fast) is within 1.2–4.2× of the Lean kernel. The "safe" (direct extraction) variant is 10–18× slower. MetaLean cannot handle real-world libraries at all.

---

## 4. Implementation Method (5-Step Pipeline)

1. **Fully annotated "paranoid" syntax** — metatheory is straightforward; only termination and injectivity of type constructors need logical relations.
2. **Consistency via set-theoretic model.**
3. **Declarative conversion ≡ eta-long comparison of deep typed normal forms** (and untyped deep normal forms work too).
4. **Erasure to bidirectional typing** — fully annotated term is well-typed iff its erasure has a bidirectional derivation. Most annotations reconstructed during typing.
5. **Optimizations with proven invariants** — lazy delta-unfolding, locally nameless representation, aggressive caching.

**Critical Lean-specific obstruction:** The typing judgment is a *heavily nested inductive type* that **Lean's positivity checker rejects** (Lean doesn't unfold definitions during positivity checking; nested occurrence parameters must be closed). This is why Rocq4All is implemented in Rocq, not Lean — a direct, concrete specification-fidelity barrier.

**Guard condition abstraction:** Treated abstractly, assuming only stability under renaming, substitution, and universe instantiation. Different guard strengths pluggable without redoing proofs. Consistency proven for minimal structural guard.

---

## 5. Linked Repos & Authors (SOP-9, SOP-10 Enumerate)

### GitHub Repos (Depth 1)

| Repo | Stars | Forks | Open Issues | Default Branch | Branches | Open PRs | Notes |
|---|---|---|---|---|---|---|---|
| `MetaRocq/Rocq4All` | 45 | 2 | 17 | `main` | 100+ | 16 | Main project. Branches incl. `Rocq4Lean-spec-only`, `annotated-syntax`, `backup/fully-annotated-syntax-before-squash-20261213` |
| `MetaRocq/metarocq` | 576 | 103 | 85 | `9.1` | 72 | 21 | Foundation. Active PRs on erasure, evar_map, CI |
| `digama0/lean4lean` | 300 | 51 | 44 | `master` | 18 | 33 | Carneiro's Lean verified kernel. Active PRs on isDefEq, inductive elimination, structure eta |
| `leanprover/con-leche` | 227 | 21 | 11 | `master` | 45 | 6 | Breitner's consistency-proven checker. Many `agent/*` branches (AI-assisted development visible) |
| `intgrah/metalean` | 22 | 0 | 0 | `master` | 4 | 0 | Jeremy Chen's sound-but-incomplete checker. Branch `nested-inductives` exists |
| `leanprover-community/mathlib4` | — | — | — | — | — | — | Benchmark library |
| `leanprover/cslib` | — | — | — | — | — | — | Benchmark library |
| `digama0/lean-type-theory` | — | — | — | — | — | — | Carneiro 2019 thesis (Lean type theory, set-theoretic model on paper only) |

### Key PRs / Commits
- `leanprover/lean4#13851` — Lean kernel decidability update (Gallinette team research: POPL 2023, ESOP 2024, LICS 2026, POPL 2027)
- `leanprover/con-leche@ac26ce1b` — GRH benchmark commit (30 Nov 2026)

### Authors (11 on Rocq4All scientific team)
Arthur Adjedj, Thiago Felicissimo, Yannick Forster, Thomas Lamiaux, Meven Lennon-Bertrand, Yann Leray, Kenji Maillard, Matthieu Sozeau, Nicolas Tabareau, Éric Tanter, Théo Winterhalter. Built on MetaRocq + Gallinette team (Inria). Supported by Galilei Labs.

### Referenced Blog Posts (Kernel Soundness Bug Hunt)
- Tristan Stérin, "In search of falsehood" (Mar 2026)
- Leonardo de Moura, "Who Watches the Provers?" (Mar 2026)
- de Moura, "Postmortem for Kernel Soundness Bug #14576" (Aug 2026)
- de Moura, "Postmortem for the Kernel Soundness Bug Hunt" (Aug 2026)
- de Moura, "Lean Now Ships with Verified Kernels" (Oct 2026)

### Papers (13 references)
JCSS 1978 (Milner), ICFP 2002 (Grégoire/Leroy), FSCD 2018 (Timany/Sozeau), Carneiro 2019 thesis, POPL 2020 (Coq Coq Correct), POPL 2023 + ESOP 2024 (Pujet/Tabareau — observational equality), PLDI 2024 (verified extraction), POPL 2025 (sort polymorphism), POPL 2026 (elimination constraints), LICS 2026 (definitional proof irrelevance), POPL 2027 (consolidating equality), Carneiro et al. 2027 (definitional inversion without normalisation, arxiv:2607.13662).

Full DAG: `LINK_DAG.json`.

---

## 6. Forensic Self-Audit Against Our Stack (Laws 2, 3, 4, 5)

### 6.1 Where We ALREADY Close Galilei's Failure Modes

| Galilei Failure Mode | Our Closing Mechanism | Evidence |
|---|---|---|
| **No specification** | `R4_AST_LEAN_HYGIENE.md` §3: Unified `_normalize_prop_expr()`, closed-world manifest, `PREREG` theorem/constant table parsing, exact `set(thms) == set(expected)` | Our Lean audit enforces that every theorem has an explicit, checked specification |
| **Vacuous hypotheses** | R4 §3: "positive-conjunct NonVacuity (`And`/`Exists`)" check; "non-trivial explicit witnesses (`ZSqrt2`/`V720`/nonzero `2x2` minor)" | We require concrete witnesses, not just `∀` statements |
| **Axiom smuggling** | `lean_guard.md`: "Zero `sorry`, zero `admit`, zero custom `axiom`. `#print axioms <thm>` must show literal `[]` or standard `[propext, Classical.choice, Quot.sound]` only" | `leanchecker --fresh RC=0` + `VerifyAxioms.lean` on every formalization |
| **Definition drift** | R4 §4: "Dynamic `PREREG` & `STAGE1_VERDICT` parity" — re-derive all summaries from raw metrics, assert `_strict_json_eq(rederived, verdict)` | Spec-to-artifact binding is machine-checked |
| **Autoformalization gaming** | R4 §2: Full AST walk (zero whitelist shortcuts), strict allowlists, fail-closed oracle lock (`ORACLE_MISSING` / `ORACLE_SYMLINK_REFUSED`) | Our pure-Q oracle AST gates prevent bypass |
| **Unverified optimization** | R4 §3: "Live Kernel Default (`--live-lean`)" — isolated temp `lake build`, exact-line `#print axioms`, `PINNED_LEAN_SHA256` | Every optimization must pass fresh kernel check |

### 6.2 Our math0#191 Formalizations vs. Galilei's Taxonomy

Files examined: `UniversalCurvatureRigidity.lean` (1022L), `AbcSharp70.lean` (2848L), `Erdos977OrderClass.lean` (510L), `ManyTermsUnlocks.lean` (327L), `BrownianGramDirichlet.lean` (264L).

**What they do well (closing Galilei modes):**
- All import from `Mathlib` / `New.*` / `Theorems.*` — explicit dependency chain = explicit specification context.
- `set_option autoImplicit false` in several files — prevents silent binder introduction (a form of spec drift).
- `noncomputable section` used explicitly — no hidden classical axioms smuggled.
- Structured namespaces (`Astra`, `Abc.Sharp70`, `Erdos977`, `BrownianGram`) — modular specification boundaries.
- Doc comments state exact scope ("The order argument and multiplicity estimates are independent of abc") — honest Law-4 scoping.

**Where we have a GENUINE BLIND SPOT (Galilei would flag these):**

1. **No bidirectional spec-to-informal check.** Our `.lean` files have doc comments describing intent, but there is no machine-checked binding between the informal docstring and the formal statement. Galilei's `kernel_correct` theorem is exactly this binding — we lack an equivalent. *Gap: spec-to-informal misalignment is possible.*

2. **No completeness guarantee.** Our `lean_guard.md` enforces soundness (zero sorry/axioms) but says nothing about completeness — whether our formalizations actually capture the full intended mathematical content. A theorem could be technically correct but vacuously weak (trivialized statement). *Gap: weak/trivialized statements.*

3. **No set-theoretic model / consistency proof.** Galilei proves consistency via a model in set theory. Our formalizations rely on Mathlib's consistency (which itself relies on Lean's kernel + Carneiro's paper model, not mechanized). We inherit the "consistency without mechanized model" position that Galilei criticizes in Lean4Lean. *Gap: axiom smuggling via inherited inconsistency risk.*

4. **No optimization-invariance proof.** When we optimize a Lean proof (e.g., `AbcSharp70.lean` at 2848 lines with `maxHeartbeats 1500000`), we have no `kernel_correct`-style theorem proving the optimized version accepts exactly the same terms. We rely on `leanchecker --fresh` passing, which is necessary but not sufficient — it doesn't prove the optimization didn't silently weaken the statement. *Gap: the con-leche blind spot applies to us.*

5. **Nested inductive / positivity barriers.** Galilei notes Lean rejects their typing judgment as a nested inductive. Our formalizations use `import Mathlib` which brings in the full elaborator — we don't face this barrier directly, but we also don't have a verified kernel-level check that our elaborated terms match our intended specifications.

### 6.3 Against `plasma-ai/erdos#76..#80` / `atlas-lean` / `formal-conjectures`

From `BRIEF_S209_FORMAL_CONJECTURES.md`: Our formal-conjectures work (Track S209) already implements:
- Pure-`Init` zero-axiom Lean 4.36.0 with `VerifyAxioms.lean` (0 axioms on ALL theorems)
- Zero-shared-code pure-Q Python exact verifier with ≥15 R5 must-fail adversarial controls
- `aletheia mutate --max-mutants 0` (100% kill target)
- 3x `-I` parity checks

This is strong on **soundness** and **adversarial robustness** but shares blind spots #1, #2, #4 above: no bidirectional spec-informal binding, no completeness proof, no optimization-invariance theorem.

### 6.4 Against `anthropics/rattle` (from `portal_rattle/FINDINGS.md`)

Rattle (AnTT) has an "honest soundness ledger (21 cache-caused false statements, kernel counter-wrap ⊥, open items)" — they explicitly track where their kernel has failed. This is a maturity signal Galilei would approve of. Their SOP-27 bedrock stop: "TCB shrinks but never reaches zero." Our stack should adopt a similar **soundness ledger** practice.

---

## 7. Gestalt-First Puzzle-Artwork Peel (SOP-27 §10)

### Q1 — Attractor: What single formal/epistemic principle governs specification fidelity?

**Semantic witnessability under bidirectional checking.** The specification must be (a) expressive enough to distinguish all intended terms from all unintended terms (non-vacuity), and (b) executable enough that a algorithm can decide membership (decidability). The attractor is the **typing judgment as inductive predicate** — a single mathematical object that is simultaneously the specification, the verification target, and the consistency anchor. Everything else is proven *relative to* this object.

### Q2 — Erasure Boundary: Where does kernel verification end and specification ambiguity begin?

The boundary is exactly at **the specification itself**. Gödel shows the specification cannot be proven correct from within the system. Kernel verification (`kernel_correct`) proves the *implementation* matches the *specification*, but cannot prove the *specification* matches *informal mathematical intent*. That final mile — from formal typing rules to human mathematical meaning — is the irreducible ambiguity. Rocq4All pushes the boundary as far as possible (set-theoretic model for consistency) but cannot cross it.

### Q3 — Dual Pistons: What two opposing checks trap vacuous or drifted specs?

1. **Positive piston — Witness existence / completeness:** For every well-typed term, the checker accepts it. Traps over-restrictive specs (MetaLean's failure: declining valid nested inductives). Machine-checkable as: generate valid terms, verify acceptance.
2. **Negative piston — Falsification / soundness:** For every ill-typed term, the checker rejects it. Traps under-restrictive specs (vacuous hypotheses, axiom smuggling). Machine-checkable as: generate invalid terms (mutants), verify rejection.

Together they form the `↔` in `kernel_correct`. Neither alone is sufficient — this is precisely the con-leche (consistency-only, no completeness) and MetaLean (soundness-only, no completeness) failure modes.

### Empty Slots: What concrete, machine-checkable spec-auditor mechanism is missing in current Lean 4 / aletheia tooling?

1. **Spec-informal binding checker.** A tool that parses doc comments / informal statements and checks them against the formal Lean statement for semantic alignment (e.g., does the docstring mention a hypothesis that's missing from the formal `∀`?). Currently manual.
2. **Completeness oracle.** A mutation-based tool that generates well-typed variants of a theorem statement and checks the formalization doesn't reject them (i.e., the spec isn't vacuously strong). We have `aletheia mutate` for verifier robustness but not for spec completeness.
3. **Optimization-invariance prover.** Given two versions of a Lean file (original + optimized), mechanically prove they accept/reject the same set of terms. Today we rely on `leanchecker --fresh` passing both, which doesn't catch silent statement weakening.
4. **Inherited-consistency auditor.** A tool that traces the full axiom/dependency closure of a formalization (including all transitively imported Mathlib modules) and flags any unaudited axioms or `sorryAx` in the dependency chain. Our `VerifyAxioms.lean` checks the target file but not the full transitive closure.

---

## 8. SOP-19 Turn-0 Domain-Stripped Interposition Verdict

**Input:** Bare-operator summary of Galilei's primitives (typing judgment as inductive predicate, kernel_correct ↔, soundness/completeness/consistency axes, bidirectional typing, erasure, guard condition abstraction, nested inductive positivity barrier, benchmark data).

**Result:** `INTERPOSE_GALILEI.json` — **2/7 pillars hit.**

| Pillar | Score | Matched Primitive | Verdict |
|---|---|---|---|
| `architecture_silicon` | 1 | `fast_transform_fourier_hadamard` ("kernel") | **Lexical coincidence** — proof kernel ≠ GPU kernel. Required action: AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION. |
| `pure_math_formal` | 1 | `formal_lean_certificate` ("lean 4", "mathlib", "formalized", "axiom", "certificate", "unconditional") | **Genuine resonance.** Our math0/formal-conjectures stack operates in the same specification-fidelity problem space. |
| `verification_swarm` | 0 | — | **Surprising non-hit.** The interposition text did not contain enough verification-swarm vocabulary (audit, mutate, fail-closed, etc.) to trigger. The conceptual overlap is actually very high — see §6. |
| `optimization_quantization` | 0 | — | Correct non-hit. |
| `bio_connectome` | 0 | — | Correct non-hit. |
| `physical_engineering` | 0 | — | Correct non-hit. |
| `historical_heritage` | 0 | — | Correct non-hit. |

**RAG hits (8):** track-s62c (Lean4 dissipative epistemic foundations), track-s201 (upstream patch readiness), track-s209 (formal-conjectures ISMI), track-s59 (E8 vs A16 Hadamard), track-s253 (flagship scaleup), track-s19d (aletheia v21), track-s203 (Petersen Lean), track-s152 (3SAT timecut audit). All are our own prior Lean/formalization tracks — confirming the `pure_math_formal` resonance is real and deep.

**Law-5 honesty:** The `architecture_silicon` hit is a lexical coincidence (rejected as smuggle). The `pure_math_formal` hit is a genuine exact-operator resonance. The `verification_swarm` non-hit is a **false negative** — the conceptual overlap (spec verification, audit gates, fail-closed design) is very high but the domain-stripped text didn't lexically trigger it. This suggests our interposition patterns for `verification_swarm` may need broadening to catch specification-fidelity language.

---

## 9. Concrete Stage-1 Engineering/Math Strikes

### Strike 1: Build a `spec-alignment` auditor for `aletheia`
**Gap addressed:** Empty Slot #1 (spec-informal binding) + #4 (inherited-consistency auditor).
**Mechanism:** Extend `aletheia audit-check --lean-audit` to (a) parse doc comments on each theorem and flag hypotheses mentioned in prose but absent from the formal statement, and (b) trace the full transitive import closure and run `#print axioms` on every dependency, not just the target file.
**Kill gate:** Run against `math0#191` files — must flag at least one docstring/formal mismatch or zero (if truly aligned), and must enumerate every axiom in the transitive `Mathlib` import chain.

### Strike 2: Implement a completeness mutation gate
**Gap addressed:** Empty Slot #2 (completeness oracle) + blind spot #2 (weak/trivialized statements).
**Mechanism:** Extend `aletheia mutate` with a `--spec-completeness` mode: given a Lean theorem, generate well-typed syntactic variants (weakening hypotheses, strengthening conclusions, removing conjuncts) and verify the proof still goes through or fails *for the right reason*. A spec that accepts all mutations is vacuous; one that rejects all is over-restrictive.
**Kill gate:** Run against `AbcSharp70.lean` — must detect that removing the `maxHeartbeats 1500000` option changes the accepted term set (proving the option is load-bearing, not decorative).

### Strike 3: Contribute `kernel_correct`-style invariance proofs to `lean4lean`
**Gap addressed:** Blind spot #4 (optimization-invariance) + Galilei's core insight.
**Mechanism:** `digama0/lean4lean` has 33 open PRs and active development. Propose a PR that adds a `checker_invariant` theorem: for any two checker configurations (e.g., with/without caching), prove they accept exactly the same terms. This directly addresses the con-leche blind spot Galilei identifies.
**Kill gate:** If lean4lean maintainers reject the PR as out of scope, that itself is a finding about specification-first culture adoption.

---

## 10. Artifact Inventory

| File | Description | SHA-256 |
|---|---|---|
| `raw_portal.html` | Raw HTML fetch (56,540 bytes) | (compute) |
| `source.md` | Authoritative markdown source (41,177 bytes) | (compute) |
| `article_text.txt` | Extracted plain text (25,314 chars) | (compute) |
| `LINK_DAG.json` | Outbound link DAG (depth 1) | (compute) |
| `INTERPOSE_GALILEI.json` | SOP-19 interposition results | (compute) |
| `REPORT_GALILEI_SPECS.md` | This report | (compute) |
| `SUMMARY_GALILEI_SPECS.md` | ≤35-line coordinator summary | (compute) |

---

*Excavation completed under The Aletheia Method. Zero CAPTCHA bypass. All URLs strictly public.*
