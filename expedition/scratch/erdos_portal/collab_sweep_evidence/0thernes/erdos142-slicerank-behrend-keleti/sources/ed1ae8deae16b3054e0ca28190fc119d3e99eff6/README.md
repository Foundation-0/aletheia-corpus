# Universal Cyclic Full Slice Rank, Behrend-Keleti Chasm & Spectral Flip

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-slicerank-behrend-keleti](https://github.com/0thernes/erdos142-slicerank-behrend-keleti)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #03, #06, #07, and #19 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true SliceRankBehrendChasm/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh SliceRankBehrendChasm
```

Verbatim `#print axioms` output (`SliceRankBehrendChasm/VerifyAxioms.lean`):
```text
'SliceRankBehrendChasm.CyclicSliceRank.exists_nonzero_in_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SliceRankBehrendChasm.CyclicSliceRank.lower_triangular_rank_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SliceRankBehrendChasm.CyclicSliceRank.cyclic_add_tensor_full_slice_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SliceRankBehrendChasm.CyclicSliceRank.cyclic_3ap_tensor_full_slice_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SliceRankBehrendChasm.CyclicSliceRank.eg_onset_certified' depends on axioms: [propext]
'SliceRankBehrendChasm.BehrendKeleti.behrend_sphere_3ap_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'SliceRankBehrendChasm.BehrendKeleti.kronecker_lift_3ap_free' depends on axioms: [propext, Quot.sound]
'SliceRankBehrendChasm.BehrendKeleti.keleti_sqrt_S_penalty' depends on axioms: [propext, Classical.choice, Quot.sound]
'SliceRankBehrendChasm.BehrendKeleti.salem_spencer_envelope_bounds' does not depend on any axioms
'SliceRankBehrendChasm.BehrendKeleti.cantor_energy_spectral_flip' does not depend on any axioms
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `SliceRankBehrendChasm.lean` and `SliceRankBehrendChasm/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_SliceRank_Behrend_Keleti.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
