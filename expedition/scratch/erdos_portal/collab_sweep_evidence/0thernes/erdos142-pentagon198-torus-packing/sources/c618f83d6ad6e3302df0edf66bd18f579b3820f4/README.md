# Order-3 Pentagon Census (198 vs. 202) & Optimal 4x4 Torus Packing

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-pentagon198-torus-packing](https://github.com/0thernes/erdos142-pentagon198-torus-packing)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomaly #31 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true PentagonTorus/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh PentagonTorus
```

Verbatim `#print axioms` output (`PentagonTorus/VerifyAxioms.lean`):
```text
'PentagonTorus.PentagonOrder3.isPentagon_iff_components' depends on axioms: [propext]
'PentagonTorus.PentagonOrder3.dfsFCount_eq_113' does not depend on any axioms
'PentagonTorus.PentagonOrder3.canonAssoc24_length' does not depend on any axioms
'PentagonTorus.PentagonOrder3.rawCanonSols_count_eq_266' does not depend on any axioms
'PentagonTorus.PentagonOrder3.pentagonReps198_length' does not depend on any axioms
'PentagonTorus.PentagonOrder3.refutes_mazzotta_202' does not depend on any axioms
'PentagonTorus.PentagonOrder3.pentagon_unique_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
'PentagonTorus.PentagonOrder3.isPentagon_iff_mem_allLabeled' depends on axioms: [propext, Classical.choice, Quot.sound]
'PentagonTorus.PentagonOrder3.allLabeledPentagonSols_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'PentagonTorus.PentagonOrder3.allLabeledPentagonSols_length' depends on axioms: [propext]
'PentagonTorus.PentagonOrder3.orbit_size_partition_exact' depends on axioms: [propext]
'PentagonTorus.PentagonOrder3.subclass_census_exact' depends on axioms: [propext]
'PentagonTorus.TorusPacking.cosetLift_isIndep4_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PentagonTorus.TorusPacking.pack4_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PentagonTorus.TorusPacking.hales2D_isIndep2' depends on axioms: [propext, Classical.choice, Quot.sound]
'PentagonTorus.TorusPacking.mod3_cosetLift_strictly_beaten' depends on axioms: [propext, Classical.choice, Quot.sound]
'PentagonTorus.TorusPacking.pack4Opt_length' depends on axioms: [propext, Quot.sound]
'PentagonTorus.TorusPacking.pack4Opt_isPack4' depends on axioms: [propext, Classical.choice, Quot.sound]
'PentagonTorus.TorusPacking.mod1_universal_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PentagonTorus.TorusPacking.concrete_shannon_capacity_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `PentagonTorus.lean` and `PentagonTorus/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_pentagon198_torus_packing.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
