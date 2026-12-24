# Limitations, Honest Verification Boundaries & R7 10-Class Diagnosis

> **Preprint (not peer reviewed).** **Erdős Problem #142 remains OPEN for all $k \ge 3$.**

## Scope & Honest Limitations

1. **Erdős Problem #142 Remains Open:** None of `M001`–`M100` resolves the asymptotic behavior of $r_k(N)$ as $N \to \infty$ for any $k \ge 3$, nor improves Raghavan's March 2026 asymptotic $k=3$ bound ($N\exp(-c(\log N)^{1/6})$), Green–Tao's $k=4$ bound ($N(\log N)^{-c}$), or Leng–Sah–Sawhney's $k\ge 5$ bound ($N\exp(-(\log\log N)^{c_k})$).
2. **Finite & Structural Scope:** Our theorems formalize exact algebraic, geometric, spectral, harmonic, Ramsey, zero-sum, and coding-lattice results over $\mathbb{N}$ and $\mathbb{Z}$, together with five exact kernel-certified finite ceilings ($r_3(29)=11$, $r_4(26)=15$, $r_5(26)=18$, $r_6(30)=23$, $r_7(44)=36$) and universal all-$d\ge 2$ $\mathrm{GL}_d(\mathbb{F}_2)$ Gowers obstructions, without requiring Mathlib real analysis.
3. **Local `lean4lean.exe` ABI Mismatch (R7 `issue`, Not Masked):** On the local Windows authoring machine, `lean4lean.exe` embeds `4.35.0-nightly-2026-09-06` and reports `incompatible header` against Release `leanprover/lean4:v4.35.0`. All 135 declarations are independently verified by the **5/5 ABI-compatible Lean 4.35.0 kernels** (`lean --wfail`, `leanchecker-paranoid --fresh`, `con-leche`, `con-ron`, and Rust `nanoda_bin` with strict `permitted_axioms = ["propext", "Quot.sound"]`).
4. **No Peer Review / No Fabricated Identifiers:** This preprint has not undergone external journal peer review. No DOI or SWHID is claimed until actually minted by Zenodo or Software Heritage.
5. **Transparent AI-Assistance Disclosure:** This repository, its Lean 4.35.0 formalizations, Python scripts, figures, and AMS-LaTeX manuscripts were authored by Alexander Stephen Donahue with assistance from interactive AI tools (Google Antigravity / Gemini). Every formal proof and numerical computation is deterministically verified by five independent Lean 4.35.0 kernels and exact-arithmetic software.

## Build Standard v1.2.0 R7 Ten-Class Defect Diagnosis

| # | Defect Class | Status | Concrete Evidence |
|---|---|---|---|
| 1 | Axiom / `sorry` / `Choice` leaks | **CLEAN** | 135/135 strictly `⊆ [propext, Quot.sound]`, 0 `Classical.choice`, 0 `sorryAx` (`data/verify_axioms_output.txt`) |
| 2 | Vacuous hypotheses | **CLEAN** | 20 constructive witnesses (`lean/NonVacuity.lean`, `nv01`–`nv20`) across all 10 pillars |
| 3 | Boundary overclaiming | **CLEAN** | 15 formal adversarial sharpness/boundary proofs (`lean/AdversarialTests.lean`, `at01`–`at15`) |
| 4 | Statement drift | **CLEAN** | Compact `lean/Challenge.lean` (322 lines, 45.5 KiB) + live tamper probe 4 (`r_3(29) ≤ 10` rejected) |
| 5 | Compiler trust (`native_decide`) | **CLEAN** | Zero `native_decide`, zero `partial def`, zero `unsafe` + live tamper probe 3 |
| 6 | Kernel monoculture | **ISSUE (Documented)** | 5/5 ABI-compatible kernels PASS across all 135 declarations; local `lean4lean.exe` nightly ABI mismatch honestly reported |
| 7 | Formal-vs-oracle divergence | **CLEAN** | Exact `M001`–`M100` Python oracle (`data/frontier100_c17_oracle_results.json`) matches Lean 100/100 |
| 8 | Citation / literature hallucination | **CLEAN** | Verified bibliography covering Raghavan (Mar 2026 `arXiv:2603.27045`), GGMT (2025), Leng–Sah–Sawhney (2024); zero fabricated DOIs/SWHIDs |
| 9 | Legal / attribution hygiene | **CLEAN** | Strictly `Alexander Stephen Donahue`, `Independent Researcher, Spokane, Washington, USA`, ORCID `0009-0006-8168-9648` |
| 10 | Reproducibility & provenance | **CLEAN** | Zero-Mathlib Lean 4.35.0, Ubuntu CI + Sigstore SLSA, SHA-256 + DigiCert RFC 3161 `.tsr` + 3-Calendar Bitcoin `.ots` |
