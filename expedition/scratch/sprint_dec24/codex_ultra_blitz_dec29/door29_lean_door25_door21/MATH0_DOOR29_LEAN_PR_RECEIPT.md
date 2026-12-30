# Math0 Lean PR Receipt

## Publication

- PR: https://github.com/Foundation-0/math0/pull/458

- Branch: `feat/lean-bilinear-rank-and-coxeter-cutoff`

- Commit: `ed3314a19c6377719837436a7b4b6b807905abd8`

- Study: `studies/bilinear-rank-and-coxeter-cutoff`

- The remote branch head matches the commit. The published README, PR title and PR body are byte-identical to the gated copies.

## Verification

- Exact theorem count: **651** across seven library modules.

- Final guarded `lake build`: exit **0**, **0** warnings, 21 jobs completed.

- Fresh kernel replay: exit **0** for **8 of 8** modules, with **0** warnings.

- Replay passed for `BilinearRankAndCoxeter.Coxeter`, `.Linear`, `.Products`, `.Torus`, `.Rank`, `.Parabolic`, the root `BilinearRankAndCoxeter` module and `AxiomAudit`.

- Axiom audit: exit **0**, 651 logical entries and 651 unique theorem names. Custom axiom declarations: **0**.

- Every axiom dependency is within `propext`, `Classical.choice` and `Quot.sound`.

- Dependency totals: 46 theorems with none; 72 with `propext`; 11 with `Quot.sound`; 79 with `propext` and `Quot.sound`; 35 with `propext` and `Classical.choice`; 408 with all three.

- Static audit: 8 Lean files, no `sorry`, `admit`, axiom declarations, `unsafe`, `implemented_by`, `native_decide`, `extern` or `partial`. Imports are limited to `Init` and local modules. External packages: **0**.

- Hygiene grep: **0** hits across all 14 staged files and the staged diff for internal identifiers, host paths, em dashes and AI tool names.

- `SHA256SUMS`: **13 of 13** hashes verified, covering every study file except the checksum file itself.

- Prose gate: README, PR title and PR body each passed with **0 errors and 0 warnings**. The published copies passed the same gate after readback.

- Cleanup: pre-cleanup Git status was clean. The staging directory was removed and verified absent.

## Proof repairs

- `BilinearRankAndCoxeter/Products.lean`, `contract_term`: added `ac_rfl` after the existing simplification.

- `BilinearRankAndCoxeter/Rank.lean`, `field_scheme`: added `simp only [mul_assoc]` after the existing simplification.

- No theorem statement or theorem count changed.

## Evidence

Final logs and exit codes are under `receipts/final/`, including `lake-build.log`, `lake-build.exit`, `leanchecker.tsv`, `axioms.log`, `axioms.exit`, `static-audit.log`, the prose-gate logs, `pr-view.json`, `remote-branch.log` and `cleanup.log`.
