# Sharp Dyadic Split Slope (34/5 < 7) & Local-vs.-Global Decoupling Quartet

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-dyadic-split-slope-decoupling](https://github.com/0thernes/erdos142-dyadic-split-slope-decoupling)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #05, #14, and #25 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true SplitDecoupling/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh SplitDecoupling
```

Verbatim `#print axioms` output (`SplitDecoupling/VerifyAxioms.lean`):
```text
'SplitDecoupling.ImprovedCharge.charge_bound_34_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'SplitDecoupling.ImprovedCharge.charge_slope_34_5_is_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SplitDecoupling.ImprovedCharge.charge_coeff_2_is_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'SplitDecoupling.ImprovedCharge.first_shell_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'SplitDecoupling.ImprovedCharge.dyadic_split_telescoping_34_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SplitDecoupling.ImprovedCharge.b_le_1_sharpness_countermodel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SplitDecoupling.DecouplingQuartet.is3APFreeMask_iff' depends on axioms: [propext, Quot.sound]
'SplitDecoupling.DecouplingQuartet.triangular_weight_decoupling_n9' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SplitDecoupling.DecouplingQuartet.k9_N17_unique_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'SplitDecoupling.DecouplingQuartet.is9APFree26B_iff' depends on axioms: [propext, Quot.sound]
'SplitDecoupling.DecouplingQuartet.prefix_poisoning_k9_17_to_26' depends on axioms: [propext, Quot.sound]
'SplitDecoupling.DecouplingQuartet.submultiplicativity_and_lp_nonmonotonicity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SplitDecoupling.DecouplingQuartet.strong_doubling_ramp_and_curvature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SplitDecoupling.DecouplingQuartet.r3_small_exact_and_curvature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `SplitDecoupling.lean` and `SplitDecoupling/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_dyadic_split_slope_decoupling.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
