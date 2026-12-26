# SpinorWY shipping receipt

- PR https://github.com/Foundation-0/math0/pull/338
- Branch `feat/study-spinor-wy-hopf-llg` → `main`. Base `703532a6695bafeede3a56d60b84b68aac6c1472`.
- Head `18f90d2b9b78d3f66a416f56d0a7a528db81e588` matches the live PR and remote branch.
- `SHA256SUMS` SHA-256 `a7c950a24baaeae9256d88940ef7be6cff7efe3463d188f38ca8877c8beb48fa`, 18 entries verified, 19 tracked files including the manifest.
- CPU only, `CUDA_VISIBLE_DEVICES=""`. Both builds and axiom audits returned 0 with 0 warnings. Zero `sorry`, `admit`, `native_decide` or custom axioms.
- Packaged tree has zero `.lake/`, zero `__pycache__/` and `WEIGHTS=0`.
- Axiom set `propext`, `Classical.choice`, `Quot.sound`. Audit SHA-256 `2dcf71902b0926d560e7b07a84303d99b0c9d4bb39ddd145520ad94bd6852fb7`.
- False theorem rejected by the kernel and leanchecker in both trees (type mismatch, both rc=1). Replay used a temporary object emitted with kernel checking disabled. Fixtures removed.

| Module | Declarations | Named theorems | Replay rc (source / commit) |
|---|---:|---:|---:|
| `SpinorWY.CompactWY` | 69 | 37 | 0 / 0 |
| `SpinorWY.Factor` | 68 | 45 | 0 / 0 |
| `SpinorWY.Flow` | 48 | 33 | 0 / 0 |
| `SpinorWY.GeneralField` | 47 | 33 | 0 / 0 |
| `SpinorWY.Hopf` | 46 | 20 | 0 / 0 |
| `SpinorWY.PolarMap` | 63 | 50 | 0 / 0 |
| `SpinorWY.Rotation` | 44 | 19 | 0 / 0 |
| `SpinorWY.Schemes` | 49 | 33 | 0 / 0 |
| `SpinorWY` | 0 | 0 | 0 / 0 |
| `VerifyAxioms` | 0 | 0 | 0 / 0 |
| **Total** | **434** | **270** | **10 / 10 modules passed in each tree** |

- Oracle `-I -B`, `-I -O -B` and `-I -B -W error` each passed 6,140 checks in both trees (seeds 1, 2 and 3 ran 2,043, 2,048 and 2,049 checks).
- All six certificates match. SHA-256 `34b54b37311b1f73df7599adda51d4360a6fccea0babc5efd039a50967d9a5c6`. Zero bare asserts and inexact arithmetic. Factor-sign mutant rejected in every mode and removed.
- Prose gate before push (`--dupes --check-code`) and on live title and body (`--dupes`) returned 0 with 0 errors and 0 warnings. Duplicate PR search returned zero matches before push.
- README, proof guide, checksum manifest and audit log copied back to the source study.
