# Limitations, Honest Verification Boundaries & R7 10-Class Diagnosis

> **Preprint (not peer reviewed).** **Erdős Problem #142 remains OPEN for all $k \ge 3$.**

## Scope & Honest Limitations

1. **Erdős Problem #142 Remains Open:** None of `N001`–`N100` resolves the asymptotic behavior of $r_k(N)$ as $N \to \infty$ for any $k \ge 3$, nor improves Raghavan's March 2026 asymptotic $k=3$ bound ($N\exp(-c(\log N)^{1/6})$), Green–Tao's $k=4$ bound ($N(\log N)^{-c}$), or Leng–Sah–Sawhney's $k\ge 5$ bound ($N\exp(-(\log\log N)^{c_k})$).
2. **Finite & Structural Scope:** Our theorems formalize exact algebraic identities, sharp discrete thresholds, constructive lower-bound compressions/gluings, exact finite kernel-certified upper bounds ($r_3(19)\le 8$, $r_4(14)\le 9$, $r_4(16)\le 10$, $r_5(22)\le 16$), and structural barrier/duality theorems over $\mathbb{N}$ and $\mathbb{Z}$ without requiring Mathlib real analysis.
3. **Local `lean4lean.exe` ABI Mismatch (R7 `issue`, Not Masked):** On the local Windows authoring machine, `lean4lean.exe` embeds `4.35.0-nightly-2026-09-06` and reports `incompatible header` against Release `leanprover/lean4:v4.35.0`. All 135 declarations are independently verified by the **5/5 ABI-compatible Lean 4.35.0 kernels** (`lean --wfail`, `leanchecker-paranoid --fresh`, `con-leche`, `con-ron`, and Rust `nanoda_bin` with `permitted_axioms = ["propext", "Quot.sound"]`).
4. **No Peer Review / No Fabricated Identifiers:** This preprint has not undergone external journal peer review. No DOI or SWHID is claimed until actually minted by Zenodo or Software Heritage.
5. **Transparent AI-Assistance Disclosure:** This repository, its Lean 4.35.0 formalizations, Python scripts, figures, and AMS-LaTeX manuscripts were authored by Alexander Stephen Donahue with assistance from AI coding and mathematical formalization tools. All formal proofs and numerical results are deterministically verified by independent Lean kernels and exact-arithmetic software.

## Build Standard v1.2.0 R7 Ten-Class Defect Diagnosis

| # | Defect Class | Status | Concrete Evidence |
|---|---|---|---|
| 1 | Axiom / `sorry` / `Choice` leaks | **CLEAN** | 135/135 strictly `⊆ [propext, Quot.sound]`, 0 `Classical.choice`, 0 `sorryAx` (`data/verify_axioms_output.txt`) |
| 2 | Vacuous hypotheses | **CLEAN** | 20 constructive witnesses (`lean/NonVacuity.lean`, `nv01`–`nv20`) across all 10 pillars |
| 3 | Boundary overclaiming | **CLEAN** | 15 formal adversarial counterexamples (`lean/AdversarialTests.lean`, `at01`–`at15`) |
| 4 | Statement drift | **CLEAN** | Compact `lean/Challenge.lean` (222 lines, 24.6 KiB) + tamper probe 4 |
| 5 | Compiler trust (`native_decide`) | **CLEAN** | Zero `native_decide`, zero `partial def`, zero `unsafe` + tamper probe 3 |
| 6 | Kernel monoculture | **ISSUE (Documented)** | 5/5 ABI-compatible kernels PASS; local `lean4lean.exe` nightly ABI mismatch honestly reported |
| 7 | Formal-vs-oracle divergence | **CLEAN** | Exact `N001`–`N100` Python oracle (`data/frontier100_oracle_results.json`) matches Lean 100/100 (incl. exact `trinomM3 3 = 10`, `trinomM3 4 = 15`) |
| 8 | Citation / literature hallucination | **CLEAN** | Live-verified 2026 frontier (Raghavan Mar 2026 `arXiv:2603.27045`); zero fabricated DOIs/SWHIDs |
| 9 | Legal / attribution hygiene | **CLEAN** | Strictly `Alexander Stephen Donahue`, `Independent Researcher, Spokane, Washington, USA`, ORCID `0009-0006-8168-9648` |
| 10 | Reproducibility & provenance | **CLEAN** | Zero-Mathlib Lean 4.35.0, Ubuntu CI + Sigstore SLSA, SHA-256 + DigiCert TSA `.tsr` + 3-Calendar Bitcoin `.ots` |
