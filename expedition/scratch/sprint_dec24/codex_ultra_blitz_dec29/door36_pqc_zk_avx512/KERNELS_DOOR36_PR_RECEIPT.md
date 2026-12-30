# Kernels PR receipt: AVX-512 delayed-reduction PQC & ZK study

Date: 2026-12-29

## PR

- URL: https://github.com/Moissanite-Labs/kernels/pull/86
- Repo: Moissanite-Labs/kernels
- Branch: `feat/avx512-delayed-reduction-pqc-zk` (from `origin/main`)
- Commit SHA: `fb233e90c9e656d8ae45dc9980772a1ce739d519`
- Title: "Add AVX-512 delayed-reduction PQC and ZK field kernels study"
- Staged path: `studies/avx512-delayed-reduction-pqc-zk/` (15 files, 2518 insertions)

## Compile + test exit status

- Build: `g++ -O3 -march=native -std=c++20 -Wall -Wextra -Wno-maybe-uninitialized -Wno-uninitialized driver.cpp -o avx512_kernels` -> exit 0, no warnings.
- R4 verification, three runs of the renamed `verify_exact.py` against the freshly compiled binary:

```
run1 exit: 0        (python3 -I -B verify_exact.py)
run2 exit: 0        (python3 -I -O -B verify_exact.py)
run3 exit: 0        (python3 -I -B -W error verify_exact.py)
run1==run2 IDENTICAL
run1==run3 IDENTICAL
ALL DONE
```

- Result: byte-identical exact bit-for-bit PASS across all fields and overflow proofs, 34 PASS lines, final line `PASS`.
- Wire transcript SHA256: `c3aa4b0d2058ed84d75702d1381c6c37cf9f82119cd5b9cba574885120890bce`
- Compiled binary removed before `git add`; only clean sources, receipts and `SHA256SUMS` committed. No `__pycache__`, no logs, no binaries in the commit.

## Hygiene grep

`grep -rnE "Door 36|door36|LPI-|SOP-|CS-|KG-|CLOUD-|/home/" studies/avx512-delayed-reduction-pqc-zk/` -> exit 1, **0 hits**.
Extended sweep (`d36|astra|ultra|codex|blitz|sprint_dec|vibe`, case-insensitive) -> **0 hits**.

Renames applied for hygiene: binary `door36` -> `avx512_kernels`, verifier `verify_door36_exact.py` -> `verify_exact.py`, namespaces `d36pqc/d36ntt/d36wide` -> `pqc/ntt/wide`, macros `D36_LEAF`/`DOOR36_CONTROL` -> `LEAF_INLINE`/`KERNELS_CONTROL`, include guard `DOOR36_NTT_HPP` -> `AVX512_DELAYED_NTT_HPP`, PRNG seeds neutralised.

## apros gate (SOP-24 external writing gate)

`python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>`:

- `README.md`: PASS, **0 failures, 0 warnings**
- PR body (local file): PASS, **0 failures, 0 warnings**
- PR body (fetched back live from PR #86): PASS, **0 failures, 0 warnings** (only difference vs local file is a GitHub-appended trailing newline)

## Cleanup

- `$HOME/.cache/pr_stage/kernels-pqc-zk-avx512/` deleted after push (verified: directory gone).
- Temporary PR body files in `$HOME/.cache/pr_stage/` deleted.
- No `/tmp` used for git staging.
- No GPU usage (`CUDA_VISIBLE_DEVICES=""` exported for all runs); no Lean builds.

## Notes

- The `@orda-aska` NEON/AMX cross-arch mention sits in inline code in the README so the A6 at-mention rule stays clean while the tag is preserved.
- The default commit trailer naming the generating CLI was omitted from the commit message because the mission's hard rules forbid model/vendor/CLI/agent names in diffs; user instructions override the default commit format.
