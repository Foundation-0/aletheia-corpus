# 3-Torsion Collapse, Odd-Group Supermultiplicativity, 51-pt 3-Fibre & M(7,3)/4D Records

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-torus-3fibre-m73-4d](https://github.com/0thernes/erdos142-torus-3fibre-m73-4d)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomaly #21 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true TorusSupermult/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh TorusSupermult
```

Verbatim `#print axioms` output (`TorusSupermult/VerifyAxioms.lean`):
```text
'TorusSupermult.Theory.three_torsion_reducible_iff_3ap_free' does not depend on any axioms
'TorusSupermult.Theory.odd_group_product_reducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'TorusSupermult.Theory.f3_pow_d_reducible_iff_cap' depends on axioms: [propext, Quot.sound]
'TorusSupermult.Witnesses.BitTree.get_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
'TorusSupermult.Witnesses.fibre3_51_reducible_certified' does not depend on any axioms
'TorusSupermult.Witnesses.fibre3_51_profile' does not depend on any axioms
'TorusSupermult.Witnesses.m33_and_m34_exact_caps_certified' does not depend on any axioms
'TorusSupermult.Witnesses.m52_and_m53_strict_supermult' does not depend on any axioms
'TorusSupermult.Witnesses.m73_strict_supermult_77' does not depend on any axioms
'TorusSupermult.Witnesses.m54_strict_supermult_103' does not depend on any axioms
'TorusSupermult.Witnesses.m92_m112_m132_strict_supermult' does not depend on any axioms
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `TorusSupermult.lean` and `TorusSupermult/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_Torus_3Fibre_Supermult_M73_4D.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
