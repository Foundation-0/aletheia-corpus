# AUDIT FLASH VERDICT — LPI396 Graph Compute Inference Deliverable

## Top-Line Verdict: PASS

**Audit date:** 2024-12-27
**Auditor:** Independent blinded cross-family verification
**Python:** 3.12.16 (`[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`), NumPy 2.5.5
**Lean:** leanprover/lean4:v4.37.1

---

## 7-Row Check Table

| # | Check | Result | Key Counts / Exit Codes |
|---|-------|--------|------------------------|
| 1 | **Pre-audit Checksums** | PASS | `sha256sum -c SHA256SUMS`: **17/17 OK**. Clean copy to `audit_lpi396/pkg` confirmed. |
| 2 | **Static Hygiene Scan** | PASS | 18 files scanned. AST parse of 3 `.py` files: **0 bare `assert`**. Forbidden strings: **0 genuine leaks** (only `lake`/`leanchecker` — Lean build toolchain names, not AI vendor/model names). No `/home/`, usernames, internal IDs, em-dashes (U+2014). No stray `.lake/`, `__pycache__/`, `.pyc`. |
| 3 | **3-Mode Python Parity & Oracle** | PASS | `inspect_inputs.py`: exit 0, byte-identical to `input_checks.txt`. `verify_exact_oracle.py` all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`): **exit 0, empty stderr, byte-identical stdout (320 bytes) across all 3 modes AND byte-identical to `oracle_replay.txt`**. Source inspection confirms real independent checks: frozen weight SHA-256 across 8 seeds, 14 central-difference gradient probes, exact rational sign tests + Holm adjustment, full numerical replay per seed, no hardcoded outputs, no skipped checks. |
| 4 | **Lean 4 Formal Verification** | PASS | Forbidden constructs (`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`Float`): **0 each**. Imports: **`Init` only** (no Mathlib). Theorem count: **61** (0 lemmas). `lake build`: **exit 0, 0 errors, 0 warnings** (5 jobs). `lake env leanchecker --fresh`: **exit 0**. `lake env lean CheckAxioms.lean`: **exit 0**. Independent `#print axioms` audit (own script, 61/61 theorems): **exit 0**. Axiom breakdown: 10 theorems axiom-free, 9 `[propext]`, 3 `[propext, Quot.sound]`, 1 `[Quot.sound]`, 38 `[propext, Classical.choice, Quot.sound]`. **Zero `sorryAx`, zero custom axioms.** |
| 5 | **Independent Zero-Shared-Code Spot-Audit** | PASS | Standalone script importing nothing from `pkg/`. Verified: 8 seeds (101–108), 23 arms + 1 program, 345 pareto points, 96 fit/96 test. **All 9 headline table rows recomputed from `results.json`/`pareto.csv` (flop_low panel) — every cell matches FINDINGS.md exactly.** Frozen bank: `before==after!=initial` for all 8 seeds (1,544 weights frozen per seed). 1,561 total params = 1,544 + 17 bridge coefficients. Spacing moves 677/768, renaming 0/768, quotient unchanged 768/768. T4 noisy mixing: bridge(375) − bytes(399) = **−24**. Graph+coupling work: 1,512,192 total / 768 = **1,969 per example**. All **4,140 sign tests** recomputed from per-seed scores — raw p-values match exactly; **all Holm-adjusted p-values = 1**; unanimous 8–0 signs give raw **1/128**. Both Lean counterexamples independently verified: stochastic swap matrix `[[1,0,0],[0,0,1],[0,1,0]]` increases path energy (2→5); `mirror(1,0)=(1,0)` with `mirror(0,1)≠(0,1)` (nonidentity loop fixing nonzero vector). |
| 6 | **External Prose Gate** | PASS | `verify_apros_gate.py --dupes --strict` on README.md, FINDINGS.md, GRAPH_INFERENCE_ARCHITECTURE_REPORT.md: **PASS all 3, 0 failures, 0 warnings** (exit 0). `pareto.html`: **zero external URLs, zero CDNs, zero external scripts** — only local relative links (`pareto.csv`, report `.md`); CSV data embedded (45 arm-name matches). |
| 7 | **Cleanup & Post-Audit Checksums** | PASS | `audit_lpi396` directory removed. Post-audit `sha256sum -c SHA256SUMS` on original `deliverable/`: **17/17 OK** (exit 0). Deliverable untouched. |

---

## Independent Zero-Shared-Code Spot-Audit Summary

The spot-audit script was written from scratch, importing nothing from `pkg/`. It parsed `results.json` and `pareto.csv` directly and independently recomputed:

- **Headline table (FINDINGS.md):** All 45 cells (9 rows × 5 columns) match exactly when using the `flop_low` panel ("Equal floating-point budgets"). The table maps arms: `I_bpe_rope_tf`→Greedy merges, `I_byte_rope_tf`→Bytes, `II_qdag_kron_sheaf_exp`→Cayley and transport, `II_hodge_tropical_braid`→Edge flow and minimum cost, `IIIa_tf_plus_egraph_mem`→Relational memory, `IIIb_tf_plus_sheaf_coproc`→Cycle attachment, `IIIc_frozen_tf_plus_graph_bridge`→Frozen combined bridge, `IIIc_interlayer_only`→Frozen bridge through hidden state only, plus the unmatched program control.
- **Frozen weights:** Each of the 8 seeds has `bank.before == bank.after != bank.initial`, confirming the 1,544 pretrained weights were frozen during all experiments. Each seed has a distinct hash (different initialisation), which is correct — the claim is immutability within each seed, not equality across seeds.
- **Sign tests:** All 4,140 two-sided sign tests recomputed from raw per-seed hit counts using exact binomial null distribution. Every raw p-value matches the shipped value. Holm-Bonferroni adjustment independently recomputed — all 4,140 adjusted p-values equal 1, matching the shipped data. 1,678 tests have unanimous 8–0 or 0–8 signs, each with raw p = 1/128.
- **Lean counterexamples:** (1) The permutation matrix swapping positions 1↔2 is doubly stochastic and increases fixed-path energy from 2 to 5 (path [0,1,2] → [0,2,1]). (2) The mirror map `p ↦ (p.1, −p.2)` is a nonidentity isometry that fixes the nonzero vector (1,0).

---

## Pre-Ship Fixes

**None.**

All 7 mandatory checks pass. The deliverable is internally consistent, formally verified, hygienic, and reproducible. No modifications were made to the original `deliverable/` directory at any point during this audit.
