# Bounded-Step Period Explosions, Prime Cantor Plateaus & Karp Potentials

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-bounded-step-periodicity](https://github.com/0thernes/erdos142-bounded-step-periodicity)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomaly #29 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true BoundedStepPeriodicity/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh BoundedStepPeriodicity
```

Verbatim `#print axioms` output (`BoundedStepPeriodicity/VerifyAxioms.lean`):
```text
'BoundedStepPeriodicity.RothAndPeriods.roth_escape_D12_period177' depends on axioms: [propext]
'BoundedStepPeriodicity.RothAndPeriods.k6_D11_period89_certified' depends on axioms: [propext]
'BoundedStepPeriodicity.RothAndPeriods.two_digit_cantor_avoids_pAP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'BoundedStepPeriodicity.RothAndPeriods.prime_cantor2_instances' depends on axioms: [propext, Quot.sound]
'BoundedStepPeriodicity.RothAndPeriods.cantor_tripling_3ap_free' depends on axioms: [propext, Quot.sound]
'BoundedStepPeriodicity.RothAndPeriods.doubling_reversal_exact' does not depend on any axioms
'BoundedStepPeriodicity.SparseStepKarp.karp13_verified' does not depend on any axioms
'BoundedStepPeriodicity.SparseStepKarp.sparse13_upper_bound_all_N' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'BoundedStepPeriodicity.SparseStepKarp.sparse13_lower_witness_period7' depends on axioms: [propext, Quot.sound]
'BoundedStepPeriodicity.SparseStepKarp.sparse12_upper_bound_all_N' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'BoundedStepPeriodicity.SparseStepKarp.sparse12_lower_witness_period3' depends on axioms: [propext, Quot.sound]
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `BoundedStepPeriodicity.lean` and `BoundedStepPeriodicity/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_Bounded_Step_Periodicity.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
