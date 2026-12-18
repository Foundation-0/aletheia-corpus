# Lee-Yang 2pi/3 Sector Escape, Product Healing & Log-Concavity Census

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-logconcavity-leeyang-sector](https://github.com/0thernes/erdos142-logconcavity-leeyang-sector)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomaly #23 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true LogConcavityLeeYang/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh LogConcavityLeeYang
```

Verbatim `#print axioms` output (`LogConcavityLeeYang/VerifyAxioms.lean`):
```text
'LogConcavityLeeYang.SectorEscape.factorPoly_top3_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogConcavityLeeYang.SectorEscape.factorTop3_vieta_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogConcavityLeeYang.SectorEscape.sector_2pi3_implies_top_logconcave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogConcavityLeeYang.SectorEscape.top_logconcavity_failure_forces_sector_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogConcavityLeeYang.SectorEscape.sector_2pi3_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogConcavityLeeYang.SectorEscape.sector_pi2_implies_2x_logconcave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogConcavityLeeYang.TailCensus.product_healing_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogConcavityLeeYang.TailCensus.product_healing_threshold_N63' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogConcavityLeeYang.TailCensus.spectator_discriminant_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogConcavityLeeYang.TailCensus.spectator_preservation_N63' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogConcavityLeeYang.TailCensus.unique_maximizer_fragility_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogConcavityLeeYang.TailCensus.census_all17_verified' does not depend on any axioms
'LogConcavityLeeYang.TailCensus.failing_intervals_force_leeyang_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `LogConcavityLeeYang.lean` and `LogConcavityLeeYang/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_LogConcavity_LeeYang_Sector.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
