# D4 Laplacian, spherical precession and carrier demodulation

[Foundation-0/math0 PR #334](https://github.com/Foundation-0/math0/pull/334) is open against `main`.

| Field | Verified value |
| --- | --- |
| Branch | `feat/study-d4-isotropic-laplacian-and-spherical-precession` |
| Commit | `524dc064cfe7396a9957189fbfc7e6745a23e2e3` |
| Study | `studies/d4-isotropic-laplacian-and-spherical-precession/` |
| Manifest entries | 19, all passed `sha256sum -c --strict SHA256SUMS` |
| Manifest SHA-256 | `fb1e3bffad43009b45dd5f0e01317591aafbb115450aea943393466963c357cd` |
| Certificate SHA-256 | `b81b562de6987ff063bff910d479e42c617b0b84e3706558b0a5d4927e8aee62` |

- Both the remote branch and the live PR point to the local commit. The live title and body match the checked files byte for byte, including the closing disclosure.
- The README, proof notes, commit message and PR text passed `apros --dupes --check-code` with exit 0, zero errors and zero warnings. The live title and body passed the same check. The requested checker path was absent, so verification used the maintained checker at `expedition/scripts/verify_apros_gate.py`, as documented by the skill.
- Lean and Mathlib `v4.36.0`. A fresh study build passed with warnings treated as errors, reusing the Mathlib dependency cache outside the checkout. All eight modules passed separate `leanchecker` processes. The replay used the compiled Mathlib imports.
- The axiom audit matched the committed log byte for byte. It checked 327 declarations and 146 named theorems and found only `propext`, `Classical.choice` and `Quot.sound`. The sources contain zero `sorry`, `admit`, `native_decide` or custom axiom declarations.
- The oracle passed 2,477 checks in each of `-I -B`, `-I -O -B` and `-I -B -W error` at seed 20261225. Each output matched the committed certificate byte for byte. The source contains zero bare asserts and zero float literals.
- `WEIGHTS=0`. The study has zero build cache files and zero `__pycache__` directories. The checkout is clean. GPU usage was zero.
