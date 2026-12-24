# Exact UT_4(F_3) Caps (486/567/648), Order-64 Renyi-2 Split & Frontier Sub-Pokes

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-ut4f3-renyi64-frontier](https://github.com/0thernes/erdos142-ut4f3-renyi64-frontier)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #04, #12, #15, #16, #25, #32, and #33 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true NilpotentRenyiFrontier/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh NilpotentRenyiFrontier
```

Verbatim `#print axioms` output (`NilpotentRenyiFrontier/VerifyAxioms.lean`):
```text
'NilpotentRenyiFrontier.UT4F3Caps.ut4f3_mul_assoc' depends on axioms: [propext, Quot.sound]
'NilpotentRenyiFrontier.UT4F3Caps.ut4f3_cube_formula' depends on axioms: [propext, Quot.sound]
'NilpotentRenyiFrontier.UT4F3Caps.ut4f3_pow9_eq_one' depends on axioms: [propext, Quot.sound]
'NilpotentRenyiFrontier.UT4F3Caps.ut4f3_order9_iff' depends on axioms: [propext, Quot.sound]
'NilpotentRenyiFrontier.UT4F3Caps.ut4_fp_exponent_dichotomy' depends on axioms: [propext, Quot.sound]
'NilpotentRenyiFrontier.UT4F3Caps.ut4f3_order_spectrum' depends on axioms: [propext]
'NilpotentRenyiFrontier.UT4F3Caps.orbit_bijection_left' depends on axioms: [propext]
'NilpotentRenyiFrontier.UT4F3Caps.orbit_bijection_right' depends on axioms: [propext]
'NilpotentRenyiFrontier.UT4F3Caps.ut4f3_five_exact_caps' depends on axioms: [propext, Quot.sound]
'NilpotentRenyiFrontier.Order64RenyiAndGauge.left_trans_3ap_iff' does not depend on any axioms
'NilpotentRenyiFrontier.Order64RenyiAndGauge.order64_inverses_and_spectra_match' does not depend on any axioms
'NilpotentRenyiFrontier.Order64RenyiAndGauge.order64_h4_vs_twist2_purity_split' does not depend on any axioms
'NilpotentRenyiFrontier.Order64RenyiAndGauge.h4_purity_not_inv_pow2' depends on axioms: [propext, Quot.sound]
'NilpotentRenyiFrontier.Order64RenyiAndGauge.clock_xy_3ap_gauge_invariant' depends on axioms: [propext, Quot.sound]
'NilpotentRenyiFrontier.FrontierSubpokes.half_density_oscillation_witnesses_certified' does not depend on any axioms
'NilpotentRenyiFrontier.FrontierSubpokes.half_density_parity_oscillation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'NilpotentRenyiFrontier.FrontierSubpokes.sat3_plateaus_certified' does not depend on any axioms
'NilpotentRenyiFrontier.FrontierSubpokes.pairing_strategy_avoids_kap' does not depend on any axioms
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `NilpotentRenyiFrontier.lean` and `NilpotentRenyiFrontier/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_UT4F3_Caps_Renyi64_Frontier.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
