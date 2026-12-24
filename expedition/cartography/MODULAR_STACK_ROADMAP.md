# Modular Research Stack Roadmap (`Foundation-0` / `Moissanite-Labs`)

> **Date:** `2026-12-11 UTC` | **Origin:** `LPI-27` (`EXP-LPI27-BRAID-CONVERGENCE-ENGINE`)
> **Principle:** Extract core reusable mathematical, verification, and memory primitives into standalone, cleanly scoped, open-source repositories — **only when real, formally verified or R4-tested code exists** (zero empty placeholder repos, strict `WC_PRIV=0` public hygiene).

---

## 1. Active Modular Extraction (`SHIPPING NOW`)

| Component | Target Repository | Status | Core Responsibility & Formal/R4 Contract | Consumers |
| :--- | :--- | :---: | :--- | :--- |
| **Braid Convergence Engine** | **`Foundation-0/braid`** | **`ACTIVE (PR #1)`** | Replaces flat DAG and pairwise-similarity discovery with a cyclic $k$-ary hypergraph, exact-$\mathbb{Q}$ 1-key & 2-key Borromean Lock$\times$Key obstruction solver, Hodge 1-Laplacian ($L_1 = B_1^\top B_1 + B_2 B_2^\top$) harmonic hole detector, and Cayley–Menger 3-body resonance operator. Backed by Pure-`Init` Lean `4.36.0` `BraidCore` (`[]` axioms, `leanchecker --fresh RC=0`), temporal leave-future-out benchmark vs DAG/RAG/Rewired-Null, and live expedition CLI wrapper (`expedition/tools/braid_converge.py`). | `aletheia` (`portal_ingest_interpose.py`, `@kaizen-core` `SOP-21`), `Foundation-0/*`, `Moissanite-Labs/*`, `aska-physical/*`, `siliconcordat/*` |
| **Shared Pure-`Init` Lean `4.36.0` Core** | **`Foundation-0/core-init`** | **`SHIPPED (PR #1 CI GREEN, Issue #2)`** | Consolidates the `328` duplicated Pure-`Init` theorem stems (`178` cross-repo) identified by `LPI-26`'s 16-core `Verge` audit into 6 zero-Mathlib Lean `4.36.0` modules (`NatArith`, `IntDiffRing` w/ Grothendieck `D` + reflective `zring_eq`, `RatExact`, `LinAlg`, `Farkas`, `Quant`) + `PrintAxioms`. Verified **`234/234` public (`253/253` user) literal `[]` axioms**, `0` warnings `-DwarningAsError=true`, `leanchecker --fresh CoreInit RC=0`, `0/199` dead `Prop` hyps, `0/751` unused val binders, `16.061x` intra-DAG sharing, `1,132.443x` EF lemma reuse, and `3x` R4 exact-$\mathbb{Q}$ witness parity. | `Foundation-0/{verge,math0,braid,continuum,incentre-lattices,bayt-al-hikma,ground0}`, `Moissanite-Labs/{hone,pc-wsc,siliquant,silikernels,holoemit,transverse-interp}` |

---

## 2. Staged Next Modular Extractions (`CREATE ONLY WHEN REAL VERIFIED CODE LANDS`)

| Priority | Planned Component | Candidate Repository | Promotion Gate (Must Pass Before Repo Creation) | Source & Upstream Seed |
| :---: | :--- | :--- | :--- | :--- |
| **1** | **R4 / Holm-Bonferroni Statistical & Parity Verifier** | `Foundation-0/oracle-gate` | Extract standalone stdlib-only exact-$\mathbb{Q}$ / R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) parity runner, bare-`assert` AST linter, seeded permutation/rewired null harness, and exact Holm–Bonferroni / Fisher / Wilcoxon step-down gate with `100%` mutation-kill test coverage and zero external dependencies. | `Foundation-0/aletheia`, `Foundation-0/verge`, `Foundation-0/braid` (`braid/bench.py`), `Moissanite-Labs/hone` |
| **2** | **Hot-Cache Mind-Crystal Formula Verifier** | `Foundation-0/crystal-mem` | Extract standalone patch-in-place 5-slot crystal schema, verbatim LaTeX/equation survival auditor, compaction-evaporation telemetry (`S129`), and bounded context-budget gate once `k >= 5` longitudinal cycle telemetry (`EXP-S129-CRYSTAL-LONGITUDINAL-TELEMETRY`) passes with verified retention bounds. | `Foundation-0/aletheia#151` (`S129`), `expedition/cartography/crystals/`, `crystal_formula_check.py` |

---

## 3. Repository Creation & Governance Invariants

1. **No Speculative Shells:** Staged repositories above are NOT created on GitHub until their promotion gate passes locally with passing tests/proofs.
2. **Zero Private Contamination (`WC_PRIV=0`):** All modular repositories ingest and ship strictly public code, public data, and domain-stripped mathematical abstractions (`aletheia audit-check` `0` secrets, `0` `/home/` paths, `0` internal IDs in external prose).
3. **Zero-Heavy-Dependency Portability:** Python libraries stay pure stdlib (optional `numpy`/`scipy` only where clearly isolated) and pass R4 3-mode interpreter parity; Lean libraries target Pure-`Init` Lean `4.36.0` with `LEAN_NUM_THREADS=1` and `leanchecker --fresh` in CI.
4. **Canonical Packaging & CI (`SOP-11b`/`SOP-14`/`SOP-15`):** Every modular repo initializes `main`, develops via feature-branch PR `#1` with green GitHub Actions CI, checks CodeQL default-setup before workflow creation, and opens a Breakthrough Tracker issue.
