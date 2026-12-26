# k=4 (5/9) & 4-Band k=6 (11/18) Lifts, Odd-Group Bregman Stability & 2D Corners

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-multistate-k4-k5-towers](https://github.com/0thernes/erdos142-multistate-k4-k5-towers)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #09, #20, #35, and #36 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true MultistateTowers/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh MultistateTowers
```

Verbatim `#print axioms` output (`MultistateTowers/VerifyAxioms.lean`):
```text
'MultistateTowers.DigitLiftK4.k4_cost_vanishes_on_affine' depends on axioms: [propext, Quot.sound]
'MultistateTowers.DigitLiftK4.k4_quadratic_energy_identity' depends on axioms: [propext, Quot.sound]
'MultistateTowers.DigitLiftK4.k4_five_ninths_unique_bad_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'MultistateTowers.DigitLiftK4.k4_finite_radix_s1_s3_s5' depends on axioms: [propext, Classical.choice, Quot.sound]
'MultistateTowers.DigitLiftK4.k4_five_ninths_density_and_constant_bracket' does not depend on any axioms
'MultistateTowers.MultiBandK6.k6_farkas_column_zero_sum' depends on axioms: [propext, Quot.sound]
'MultistateTowers.MultiBandK6.k6_four_band_eleven_eighteenths_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MultistateTowers.MultiBandK6.k6_feasible_counts' does not depend on any axioms
'MultistateTowers.MultiBandK6.k6_beats_twoband_three_fifths' does not depend on any axioms
'MultistateTowers.BregmanStability.odd_group_second_variation_eq' depends on axioms: [propext, Quot.sound]
'MultistateTowers.BregmanStability.odd_group_zero_hessian_on_tangent' depends on axioms: [propext, Quot.sound]
'MultistateTowers.BregmanStability.bregman_critical_beta_gpu_brackets' does not depend on any axioms
'MultistateTowers.BregmanStability.corner_to_3ap_projection' depends on axioms: [propext, Quot.sound]
'MultistateTowers.BregmanStability.corners_constant_improves_deldor14' does not depend on any axioms
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `MultistateTowers.lean` and `MultistateTowers/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_Multistate_K4_K6_Bregman_Corners.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
