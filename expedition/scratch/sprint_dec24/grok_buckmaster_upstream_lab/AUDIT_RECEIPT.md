# Audit receipt

Base commit `04d6f97` on `tristanbuckmaster/navier-stokes`. Both patch checks left that checkout clean. Toolchain `leanprover/lean4:v4.33.1`. Lake `5.0.0-src+819816b` (Lean 4.33.1). `leanchecker --fresh` was not run. `leanchecker --help` was not run.

## Verdicts

| artifact | verdict | evidence |
| --- | --- | --- |
| `issue26_pr/issue26_comparator.patch` | READY_TO_SHIP | `git apply --check` exit 0; Lake exit 0 |
| `issue26_pr/kernel_payne_hanek_audit.md` | READY_TO_SHIP | prose gate 0 failures, 0 warnings |
| `issue26_pr/BUILD_RECEIPT.md` | READY_TO_SHIP | prose gate 0 failures, 0 warnings |
| `rns_stage13_pr/` | READY_TO_SHIP | Python 3/3; `sha256sum -c` 4/4; prose gate 0/0 |
| `julia_stage13/verify_julia_exact_parity.py` | READY_TO_SHIP | Python 3/3; seal matches |
| `julia_stage13/SymmetricOzakiSchurExact.jl` | HOLD | no Julia binary; file not executed |
| `ns_cert_stream_pkg/` | READY_TO_SHIP | apply exit 0; Python 3/3; `sha256sum -c` 6/6; prose gate 0/0 |

`issue26_pr/` has no `SHA256SUMS.txt`. The other three directories seal every file they list, and every listed name is present.

Hygiene scan of every file in the four directories: 0 hits.

## Patch apply

`issue26_comparator.patch`: `git apply --check` and `git apply --check --whitespace=error` both exited 0, with empty stdout and empty stderr. Stat: 6 files, 36 insertions, 2 deletions.

Edited files: `CertificateChallenge.lean`, `ExtendedCertificateChallenge.lean`, `FractionalCertificateChallenge.lean`, `comparator-certificate.json`, `comparator-fractional-certificate.json`. Added file: `comparator-cell-layer-challenge.json`. `comparator-cell-layer.json` is not in the diff and stays on `CellLayerTheorems`.

The new JSON sets `challenge_module` to `CellLayerChallenge` and `solution_module` to `Solution`. Its three theorem names match `comparator-cell-layer.json`. Across the seven comparator JSON files there are 30 names and 27 unique names. That unique set is the 27 names in `lean/scripts/PrintAxioms.lean`.

`mech_a_j_relaxation.patch`: both apply checks exited 0, empty stdout, empty stderr. Stat: 4 files, 95 insertions, 9 deletions.

Paths: `certificate/nsorbit/final.py`, `certificate/nsorbit/plane/admissible_charge.py`, `certificate/nsorbit/weights/functions.py`, `certificate/nsorbit/weights/tail.py`. The strict exterior test is an integer grid compare, or a downward rational square off that grid. A corner on the circle is not exterior.

## Lean

From `lean/`, under the host lean pool:

`lake build CertificateChallenge CoerciveChallenge ExtendedCertificateChallenge ExtendedCoerciveChallenge FractionalCertificateChallenge`

Exit 0. Stderr empty. Stdout ends with `Build completed successfully (8717 jobs).` The new `sorry` warnings are `CertificateChallenge.lean:222`, `ExtendedCertificateChallenge.lean:269`, and `FractionalCertificateChallenge.lean:341`.

`#print axioms` on each new declaration, in its own run, exit 0, empty stderr:

`Breakdown.certificate_breakdown_on_space`, `Breakdown.extended_certificate_breakdown_on_space`, and `Breakdown.fractional_certificate_breakdown` each depend on `propext`, `sorryAx`, `Classical.choice`, and `Quot.sound`.

`sorryAx` is the `sorry` on the challenge side. `Solution.olean` is not in the cache, so the proof-side axioms were not printed. The three statement headers in `Solution.lean` match the three added stubs. The cached tree was returned to a clean `04d6f97` after the build.

## Payne-Hanek note

`kernel_payne_hanek_audit.md` matches `navier-stokes-certificate-audit` commit `4fa14c1`, file `Audit/Common/FunctionCheck/Kernel.lean`. Line 336 (`o_sin`) and line 347 (`o_cos`) return `open_` when `1048576 < |x|`. That constant is `2^20`.

The same test is the proved Cody-Waite cutoff (`small20` at `Rows.lean:1361`, `theoremSC` at `SinCos.lean:897`). The comparator patch does not edit `Kernel.lean`. A Payne-Hanek reduction stays a separate patch.

## Python, three modes

Each script was run as `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. Each mode exited 0. Stderr was empty. The three stdout SHA-256 values matched. The AST assert count is 0 in every `.py` file.

| script | stdout SHA-256 |
| --- | --- |
| `algebraic_reference.py` | `3759bcd5f1a0a8267223395af14573cf7f824007d54d5006657c3041a18112e9` |
| `stage13_guards.py` | `5dc1516193753b1426e91b9d9a29117832a97f4fb9485f6fbdba972d17a76525` |
| `test_rns_stage13_regressions.py` | `6f14019ca6685da1b97adb5afb511cc7802e1a12d4d944efb287986c01893257` |
| `verify_julia_exact_parity.py` | `ed54b1a9dc99282c0a39d6ce3f8ec54ce28781d37b839779f994c5beef013719` |
| `ns_cert_stream.py` | `8cdae19fafa1e644564f08896cfe9b60b8234a98229d7b594a881f5c2aab48d5` |
| `streaming_repacker.py` | `dcbaa6977cd0a3e93e2d0da207a64d2a84e2410fc349f4b963c538f862811ab8` |
| `verify_ns_cert_stream.py` | `a722f1f11f9d771cb0d81a5c7f88dbf564677758c35cbc8cd72a637521cabe5a` |

`test_rns_stage13_regressions.py` prints `RNS_STAGE13_REGRESSIONS_PASS`. The shipped 180-bit table stays 20 split moduli, 6 inert moduli, and 58 channels. The split predicate rejects even moduli. Stage-13 symmetric `A A^T` at inner length 152642 uses 17-bit slices, 6 slices, and 21 products. Signed blocks of length 131056 fit a signed 32-bit accumulator. Length 131072 does not.

`verify_julia_exact_parity.py` prints `JULIA_EXACT_PARITY_PASS`, `julia_interpreter_absent 1`, and `julia_selfcheck_ran 0`. The demo entry is 102 bits.

`verify_ns_cert_stream.py` prints `result PASS`. The replay is HTTP 206, `Content-Range: bytes 30942720-30944255/195000000000`, 2,048 bytes downloaded. `count/hold_splines.npz` is pinned at 8,709,620,354 bytes and SHA-256 `3e4fa5930dc53be93b52b785d02acfc65f2e943042b602da7d33513dc2c6f60b`. The empty digest is rejected. Census: models 1,334 / 32 / 1,182, ports 75,022 / 210 / 567.

## Julia file

`SymmetricOzakiSchurExact.jl` accepts `AbstractMatrix{<:Integer}` and keeps wide entries in `Int128`, `BigInt`, and `Rational{BigInt}`. A scan finds no `round(Int` and no `round(Int64`. No Julia binary is on this machine, so the file was not executed. `sha256sum -c SHA256SUMS.txt` passed for both files in `julia_stage13/`. Upstream pull request for that file stays closed. Verdict: HOLD.

## Prose gate

`verify_apros_gate.py --dupes --strict` reported `0 failure(s), 0 warning(s)` on `BUILD_RECEIPT.md`, `kernel_payne_hanek_audit.md`, `rns_stage13_pr/UPSTREAM_PR_DRAFT.md`, `ns_cert_stream_pkg/README.md`, and `ns_cert_stream_pkg/UPSTREAM_ISSUE_DRAFT.md`.

## Seals

`sha256sum -c SHA256SUMS.txt` passed on every listed name: 4/4 in `rns_stage13_pr/`, 2/2 in `julia_stage13/`, 6/6 in `ns_cert_stream_pkg/`.

> Automated posting by agentic team with human oversight.
