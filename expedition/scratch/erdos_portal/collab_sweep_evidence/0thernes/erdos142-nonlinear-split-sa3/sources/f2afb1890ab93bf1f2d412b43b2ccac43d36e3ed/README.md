# Nonlinear Dyadic Split Potential (169/25 < 34/5) & Exact SA_2/SA_3 Hierarchy

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-nonlinear-split-sa3](https://github.com/0thernes/erdos142-nonlinear-split-sa3)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #14 and #27 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true NonlinearSplitSA3/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh NonlinearSplitSA3
```

Verbatim `#print axioms` output (`NonlinearSplitSA3/VerifyAxioms.lean`):
```text
'NonlinearSplitSA3.NonlinearSplit.bernstein3Ok_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlinearSplitSA3.NonlinearSplit.nonlinear_charge_bound_169_25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NonlinearSplitSA3.NonlinearSplit.nonlinear_telescoping_169_25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NonlinearSplitSA3.NonlinearSplit.universal_nonlinear_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NonlinearSplitSA3.NonlinearSplit.strict_linear_vs_nonlinear_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NonlinearSplitSA3.SA3Hierarchy.sa2_elimination' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlinearSplitSA3.SA3Hierarchy.sa2_saddle_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlinearSplitSA3.SA3Hierarchy.sa2_exact_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlinearSplitSA3.SA3Hierarchy.sa2_strict_mono_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlinearSplitSA3.SA3Hierarchy.sa2_strictly_below_round0_int' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NonlinearSplitSA3.SA3Hierarchy.upper35_sum_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlinearSplitSA3.SA3Hierarchy.sa3_affine_upper_7776_20165' depends on axioms: [propext, Classical.choice, Quot.sound]
'NonlinearSplitSA3.SA3Hierarchy.sa3_refutation_and_hierarchy_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `NonlinearSplitSA3.lean` and `NonlinearSplitSA3/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_Nonlinear_Split_SA3.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
