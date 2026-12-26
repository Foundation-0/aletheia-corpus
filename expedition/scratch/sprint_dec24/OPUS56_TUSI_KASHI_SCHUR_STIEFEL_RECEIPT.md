# Tusi, Kashi, Schur and Stiefel study receipt

The pull request is open against `main` in `Foundation-0/math0`. It adds 18 files under `studies/tusi-kashi-schur-stiefel-geometry/` in one commit. The live title and body match the checked files byte for byte. [Pull request](https://github.com/Foundation-0/math0/pull/337)

| Item | Verified value |
| --- | --- |
| Head branch | `feat/study-tusi-kashi-schur-stiefel-geometry` |
| Base at checkout | `703532a6695bafeede3a56d60b84b68aac6c1472` |
| Local commit, pushed branch and PR head | `48ff657127acf39d375d14a2025aaa1f1c682dc8` |
| SHA-256 of `SHA256SUMS` | `afa72f3e7ae417f29f45aac4db0d602be7510d1ee5aa4f5de2dadcf94389cd78` |
| SHA-256 of `certificate.json` | `dcbd40525161841304535353fb101cc94fe7bb2f2b92422caee4de50ca6b3bfd` |
| Toolchain | Lean 4.36.0 and mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

## Build, replay and axioms

`lake build` returned 0 in both the source study and the isolated checkout. Each build reported 6,938 jobs and zero warnings. The second build started without any study build outputs. An external cache held the nine pinned dependency checkouts and their build outputs. The study's temporary link to the cache was removed after replay.

| Module | Declarations | Theorems | Source replay rc | Committed replay rc |
| --- | ---: | ---: | ---: | ---: |
| `TusiKashiSchurStiefel.Tusi` | 46 | 22 | 0 | 0 |
| `TusiKashiSchurStiefel.Kashi` | 31 | 26 | 0 | 0 |
| `TusiKashiSchurStiefel.Schur` | 6 | 6 | 0 | 0 |
| `TusiKashiSchurStiefel.Loewner` | 35 | 32 | 0 | 0 |
| `TusiKashiSchurStiefel.Gain` | 41 | 28 | 0 | 0 |
| `TusiKashiSchurStiefel.Stiefel` | 20 | 17 | 0 | 0 |
| `TusiKashiSchurStiefel` | 0 | 0 | 0 | 0 |
| `VerifyAxioms` | Audit driver | Audit driver | 0 | 0 |
| **Audited library total** | **179** | **131** | **8 passed** | **8 passed** |

Each replay ran in its own `leanchecker` process. The umbrella object was replayed under a temporary alias so prefix matching selected that object alone. `VerifyAxioms.lean` was elaborated separately with warnings treated as errors, and its compiled object was replayed too. The replays used the pinned imports already loaded and checked the declarations owned by each study module.

The fresh audit output matched `axiom_audit.log` in both trees after stripping the location prefix from its final informational line. The audit checks all 179 library declarations. It lists 130 written theorems individually, while the environment count of 131 includes the generated `diagGain.congr_simp` theorem. The dependency set was exactly `propext`, `Classical.choice` and `Quot.sound`. The study sources contained zero `sorry`, `admit`, `native_decide` and custom axiom declarations.

The false-theorem control declared a proof of `False` with a value of type `True`. Lean returned 1 with a kernel type mismatch. A temporary object emitted with kernel checking explicitly disabled for that control also returned 1 under normal `leanchecker` replay, with the same mismatch. The control source and object were removed.

## Oracle and certificate

| Isolated mode | Source checks | Committed archive checks | Committed checkout checks |
| --- | ---: | ---: | ---: |
| `python3 -I -B oracle.py` | 9,345 | 9,345 | 9,345 |
| `python3 -I -O -B oracle.py` | 9,345 | 9,345 | 9,345 |
| `python3 -I -B -W error oracle.py` | 9,345 | 9,345 | 9,345 |

Every run exited 0 with empty stderr and matched the versioned certificate byte for byte. Each mode ran the same 3,115 checks for each of seeds 1, 2 and 3. These are 9,345 check executions per mode, repeated across modes. The oracle tests finite examples. The general claims are in the formal proofs.

The oracle has zero assert statements and zero floating-point literals or conversions. Instrumenting true division found 23,574 divisions returning exact fractions per instrumented run and reproduced the certificate. Changing the witness numerator from 1,002,001 to 1,002,002 was rejected under optimisation with exit 1 and `FAIL: seed 1: witness: gain`. The temporary mutation scripts were removed. `oracle.py` and `certificate.json` shipped byte for byte from the source study.

## Package and publication checks

- `sha256sum -c --strict SHA256SUMS` passed all 17 entries from the committed archive and from the source study after copying back `README.md`, `PROOFS.md` and `SHA256SUMS`. The manifest fetched from the remote commit matches the local manifest byte for byte.
- The committed study contains zero `.lake/` directories, zero `__pycache__/` directories, zero compiled objects and zero weight files. Verification used CPU only. The isolated clone was clean after publication.
- The Apros gate ran with `--dupes --check-code` on both documents, the commit message, the PR title and the PR body. Each returned 0 with zero errors and zero warnings. The gate returned the same result on the fetched live title and body.
- The new clone and local evidence sit under `ship_tusi_kashi_wt/`. [Isolated study tree](ship_tusi_kashi_wt/math0/studies/tusi-kashi-schur-stiefel-geometry/) · [Verification logs](ship_tusi_kashi_wt/verification.Qiz9LD/)
