# ASTRA-85B-REPAIR verification receipt

CPU repair completed on 2026-12-31. The GPU experiment was never executed. The original measurement, decision rules and GPU program are byte-identical to the three supplied digests. The original local receipt was preserved as `ASTRA85_RECEIPT.md` beside this receipt.

## Five audit items

**P1-1.** The schema 2 certificate supplies the exact witnesses, experiment settings, thresholds, seed counts and verdicts for both publications. A second renderer input substitutes different witnesses, a seed and a decision to detect frozen prose, including an otherwise correct literal. The independent module imports only standard-library code. It rederives full and spike extrema, signed errors, ratio variance, signed integer boundaries, the mixed determinant and polynomial, the state sequence, singularity, rotation errors, deletion bound and upward-scale fixed point. It recomputes the ledger and checks the rendered tables. The original witness values and decisions were preserved.

The verifier compares the original threshold strings and seeds against `DESIGN.md`, including both factors, and checks the embedded design and source hashes. The 4 GiB peak and 50 MiB idle limits are absent from that immutable document. The verifier reads those comparisons from the frozen supervisor as text and cross-checks the live byte limits. Separate digests pin all three archived files. R4 checks six CPU helper source digests before writing the receipt or manifest. The runner and helper hashes are recorded below for comparison outside the study. An editor able to replace the runner and all local trust anchors could bypass in-directory checks. Preserve this receipt independently for that threat.

**P1-2.** The exact matrix is 176 input mutations plus 36 source mutations. The latter cover 12 exact arithmetic edits, 15 verifier edits, 6 reporting edits and 3 independent checker edits. Each source trial runs assembly and an R4 write attempt in its own disposable directory. Both must return the prescribed diagnostic, with no traceback or unrelated failure. The trials include local self-check bypasses, a raw sample plus seal change, gate and seed omissions, a direction flip, and literal substitution. Both the runner and mutation program require the exact counts.

**P2-1.** Both documents carry the same precision note. The upward E2 observation arm used float64 updates to keep growth observable after single precision overflowed in a CPU pilot. The other drift arms used single precision. All three retain the single precision step reference and failed drift gates.

**P2-2.** Both documents give the standalone CPU command and explain why the archived GPU script remains unchanged. A separate device run needs a host resource guard that sets `ALETHEIA_RESOURCE_GUARD_ACTIVE=1` for the supervisor and worker.

**P2-3.** The clean-room check covers the full inventory, including scripts, JSON, prose, R4 receipt and manifest. The requested identifier and path search produced zero matches. The directory contains only the 14 listed files and the manifest itself. This workspace has no Git metadata, so inventory was verified by exact filename comparison. All seven CPU scripts have zero bare assertions and zero floating-point or complex literals. No bytecode caches remain.

## Final CPU verification

```sh
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B assemble.py
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
```

| Run | Result | Wall time |
| --- | --- | --- |
| R4 write | PASS | 27.259 s |
| R4 check | PASS | 28.144 s |
| Manifest verification | 14/14 OK | |

Each R4 run passed 8 usage probes and matched across 3 modes, namely isolated, optimized, and warnings as errors. Each mode checked 10 exact sections, 150 policy rows, 24 state checkpoints and 2 documents. The certificate and each document contain 31 named decisions, with 17 PASS and 14 FAIL. The audit's reference to 24 verdicts differs from the actual ledger size.

```text
R4 WRITE PASS modes=3 usage=8 mutants=212 killed=212 survivors=0 misattributions=0 exception_only=0 inputs=176 sources=36 asserts=0 exact_floats=0 clean=PASS PYCACHE=0
R4 CHECK PASS modes=3 usage=8 mutants=212 killed=212 survivors=0 misattributions=0 exception_only=0 inputs=176 sources=36 asserts=0 exact_floats=0 clean=PASS PYCACHE=0
```

## Frozen custody verified against supplied SHA-256 values

```text
d34da1ab578dd7ea345dac8af751bd86f9f02ba72c2c18e6ddd97ca39833fc76  gpu_results.json
0b2afe8bb8f65cbbbac9e33533f749f631056a6c572f3388d90916a076cd15c3  DESIGN.md
9bcde7b6ad20ac34ae0c05806e4713ff9c8adfb8f1ea62efe4f33c5b9f4025e1  gpu_validate_nvidia_convergence.py
```

## Manifest SHA-256

```text
e57b11b2207998896d11c83ff8ef2341371e9400b200021e1c9a16529e38f8e6  SHA256SUMS.txt
```

## Full SHA256SUMS.txt

```text
0b2afe8bb8f65cbbbac9e33533f749f631056a6c572f3388d90916a076cd15c3  DESIGN.md
8976e359528b7e39700a68429e8d00b42d57f1a2bfd1463402c6a2f576e6e1e2  MANUSCRIPT.md
a0e6e7c34bd054eeb7833339ac82349437bbee184e702dea5f5f9b0c026f83a3  R4_RECEIPT.json
c691d1763665424bc8f782f6d173036494c46dc3c1fa4ef2aabfe1b647aa3089  STUDY_REPORT.md
7ab269def02fb3ab802b521385383acb819b3b105eaf7db26d92b6e90775c5b2  assemble.py
539cc4398a0f5a171edccfbd6795e2e4d18c1e5d1b1f67c1a8bee65b04be6da6  exact.py
d34da1ab578dd7ea345dac8af751bd86f9f02ba72c2c18e6ddd97ca39833fc76  gpu_results.json
9bcde7b6ad20ac34ae0c05806e4713ff9c8adfb8f1ea62efe4f33c5b9f4025e1  gpu_validate_nvidia_convergence.py
d1d4bbac62928c757794fdcb1cde9ece5fb51a4d92ac359824300460885fe940  independent_checks.py
215f4520d718d272fd39d30bc1d8cdea1e25d90b48afc59c607bf4dd58fc9020  mutate_nvidia_convergence.py
e21cf6c4ed5395d57d4869ebd1daf8aca913aeeb136f921b3c66c7bc96da9456  nvidia_convergence_certificates.json
9e33bfb888108867d30b646614761660293b5e7cd1dd47352248bd63108963b9  report.py
990064a553f31154ff05b881b2a842c3c7ac66c2cbaf4ee966016335bb3e2e60  run_r4.py
baf41fac0523ab324813a4108c59dc490aa56671e90148dd01d65bbdfd676391  verify_nvidia_convergence.py
```
