# Stiefel rigidity and information saturation shipment

| Item | Result |
| :--- | :--- |
| Pull request | [Foundation-0/math0 PR 333](https://github.com/Foundation-0/math0/pull/333), open against `main` |
| Branch | `feat/study-stiefel-orthogonal-rigidity-and-info-saturation` |
| Commit | `88b28946b2b51a952ab819ae597e344cdb350dca` matches the remote branch and the PR head |
| Scope | 19 files under `studies/stiefel-orthogonal-rigidity-and-info-saturation/` |
| SHA-256 | 18 entries passed `sha256sum -c --strict SHA256SUMS`. Manifest SHA-256 `b2eb4c8842bd286ffe1915b6ce52cd8861bf27b46edd550274569f693a998c0d` |
| Prose gate | `--dupes --check-code` exited 0 with 0 errors and 0 warnings for both study documents, the commit message, and the PR title and body. The live title and body matched the checked files byte for byte and passed the gate again. |
| Lean build | `lake build` exited 0 with 0 warnings on Lean 4.36.0 and Mathlib 4.36.0 (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). The study built from an empty build directory using a copied dependency cache. |
| Kernel replay | All 7 study modules passed `leanchecker`, one process per module. The axiom audit matched the committed log byte for byte and covered 214 declarations and 105 named theorems. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. There were 0 `sorry`, `admit`, `native_decide` or custom axioms. |
| Oracle | `-I -B`, `-I -O -B` and `-I -B -W error` each reproduced `certificate.json` byte for byte at seed 20261225. Seeds 1, 2 and 3 also matched across the three modes. All four seeds passed 1,749 checks each. There were 0 bare asserts and 0 float literals. |
| Working tree | Clean after replay, with 0 tracked or untracked `.lake` files and 0 `__pycache__` directories. `WEIGHTS=0`, 0 model weights and 0 GPU usage. |

The checker path in the task was absent. The gate ran from `expedition/scripts/verify_apros_gate.py`, the location specified by the apros skill.
