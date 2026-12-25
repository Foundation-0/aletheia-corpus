# ContractingMemory shipment receipt

- Open PR [Foundation-0/math0#339](https://github.com/Foundation-0/math0/pull/339)
- Branch `feat/study-contracting-workspace-and-protected-memory`
- Base `main` at `703532a6695bafeede3a56d60b84b68aac6c1472`
- Head `2abb21ee3527971cad447197d2b3683cd632bd24` matches the local commit and remote branch.
- `SHA256SUMS` `0877baad6e278a2dff067b8122137ef99231900bced65a76e7a316af10921153`. All 20 entries passed strict verification in both trees.
- Both builds and warning-as-error audits passed (exit 0, zero warnings). The audit logs matched byte for byte.
- The committed study contains 21 files. No cache or bytecode is tracked. `WEIGHTS=0`. All runs used `CUDA_VISIBLE_DEVICES=`.

| Module | Declarations | Named theorems | Replay in source / commit |
| --- | ---: | ---: | --- |
| `ContractingMemory.TaskQuotient` | 71 | 26 | Pass / Pass |
| `ContractingMemory.GridMemory` | 167 | 71 | Pass / Pass |
| `ContractingMemory.FeedbackWindow` | 82 | 29 | Pass / Pass |
| `ContractingMemory.DelayParity` | 132 | 41 | Pass / Pass |
| `ContractingMemory.IdleCycles` | 118 | 38 | Pass / Pass |
| `ContractingMemory.GroupCodes` | 109 | 38 | Pass / Pass |
| `ContractingMemory.RoundingFloor` | 68 | 30 | Pass / Pass |
| `ContractingMemory.PairHorizon` | 42 | 15 | Pass / Pass |
| `ContractingMemory.OddGrid` | 54 | 13 | Pass / Pass |
| `ContractingMemory` | 0 | 0 | Pass / Pass |
| `VerifyAxioms` | 0 | 0 | Pass / Pass |
| **Total** | **843** | **301** | **11 / 11 in each tree** |

- Each replay used one module per process. The umbrella was selected by exact name with its compiled imports available.
- Observed axioms `{propext, Classical.choice, Quot.sound}`. All 270 explicit reports and the full declaration scan passed.
- The kernel and `leanchecker` each rejected the deliberately false theorem with a kernel type mismatch (exit 1). The temporary fixture was removed.
- Oracle in each tree. `-I -B`, `-I -O -B` and `-I -B -W error` each passed 70,497 checks in 17 groups.
- No bare assertions, floating-point arithmetic or `__pycache__`. The span mutation failed the first autonomous check and was removed.
- All six runs matched `certificate.json` byte for byte. SHA-256 `90d87d034cd3aff7e05b098f959b052c5bee152feb47979817eefc92d7f8d0f9`.
- Apros before publication. Both documents, the commit message, and the PR title and body passed `--dupes --check-code` (exit 0, zero errors and warnings). The title and body also passed `--dupes`.
- Live PR readback matched the submitted title and body. Apros `--dupes` passed on both (exit 0, zero errors and warnings).
- The two documents, checksum manifest, axiom audit and certificate were copied to the source study.
