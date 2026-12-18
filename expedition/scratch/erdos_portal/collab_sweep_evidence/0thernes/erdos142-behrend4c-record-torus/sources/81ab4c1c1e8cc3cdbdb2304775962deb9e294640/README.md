# New Behrend 4c World Record (C_4c < 2.505332603), Bregman Trap & 1D Tori

**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-behrend4c-record-torus](https://github.com/0thernes/erdos142-behrend4c-record-torus)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #09, #20, #21, and #35 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true Behrend4cTorus/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh Behrend4cTorus
```

Verbatim `#print axioms` output (`Behrend4cTorus/VerifyAxioms.lean`):
```text
'Behrend4cTorus.CarryExclusion.lemma1_surplus_identity' depends on axioms: [propext, Quot.sound]
'Behrend4cTorus.CarryExclusion.lemma1_no_high_branch' depends on axioms: [propext, Quot.sound]
'Behrend4cTorus.CarryExclusion.lemma2_midpoint_carry' depends on axioms: [propext, Quot.sound]
'Behrend4cTorus.CarryExclusion.lemma3_height_gap_pos' depends on axioms: [propext, Quot.sound]
'Behrend4cTorus.Behrend4cNewRecord.beats_all_prior_records' does not depend on any axioms
'Behrend4cTorus.Behrend4cNewRecord.geometry_and_concavity_verified' depends on axioms: [propext, Quot.sound]
'Behrend4cTorus.Behrend4cNewRecord.zInvLam_exact' does not depend on any axioms
'Behrend4cTorus.Behrend4cNewRecord.lnInvLam_tail_denom_ok' depends on axioms: [propext, Quot.sound]
'Behrend4cTorus.Behrend4cNewRecord.new_behrend_4c_world_record_2_505332603' depends on axioms: [propext, Quot.sound]
'Behrend4cTorus.BregmanAndTorus.bregman_uniform_zero_hessian_trap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Behrend4cTorus.BregmanAndTorus.entropy_hessian_strictly_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Behrend4cTorus.BregmanAndTorus.carry_4ap_double_neg_impossible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Behrend4cTorus.BregmanAndTorus.carry_4ap_neg_zero_ceiling_5_6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Behrend4cTorus.BregmanAndTorus.carry_4ap_zero_zero_height' depends on axioms: [propext, Classical.choice, Quot.sound]
'Behrend4cTorus.BregmanAndTorus.lp_sphere_scaling_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Behrend4cTorus.BregmanAndTorus.half_interval_midpoint_reducible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Behrend4cTorus.BregmanAndTorus.reducible_1d_upper_bound' depends on axioms: [propext, Quot.sound]
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `Behrend4cTorus.lean` and `Behrend4cTorus/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_Behrend4c_World_Record_Torus_Bregman.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
